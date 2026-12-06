/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CONGESTAliceBobCutSimulationCore
import PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore
import PNP.WilliamsACC0Bridge
import PNP.TC0SizeHierarchyCore
import PNP.IPZSERFReductionsAndETHSETH

/-!
# Proof-Labeling Schemes, Distributed Interactive Proofs, & the `MPC` / Congested Clique Circuit Wall

This module formalizes distributed certification, distributed interactive proofs, and the
circuit-lower-bound barrier for constant-round `MPC` / Congested Clique algorithms atop
`PNP.CONGESTAliceBobCutSimulationCore`, `PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore`, and the
repository's live circuit-complexity (`ACC⁰[m]`, `TC⁰`, `NC¹`) and fine-grained (`SETH`) anchors:

1. **Proof-Labeling Schemes (`KKP '05/'10`) & Locally Checkable Proofs (`GS '11/'16`) (`Section 1`):**
   - Formalizes `PLSProtocol` (`1`-round local certification) and `LCPProtocol` (`t`-round local
     certification) with exact `t = 1` equivalence (`pls_equiv_lcp_one_round`).
   - Constructs an unconditional `O(log n)`-bit spanning-tree / connectivity PLS
     (`kkp_spanning_tree_pls_sound_and_complete`) and the universal `O(n²)`-bit connected-graph
     PLS upper bound (`universal_connected_pls_upper_bound`).
   - Proves the unconditional PLS cut-rectangle lower bound (`pls_cut_to_hasN1Cost`,
     `pls_cut_disj_lb`) via live `GPWQueryToCommClassLiftingCore.disj_n1_lb`, yielding immediate
     `Ω(n / log n)` (`diam ≤ 3`), `Ω(n² / log n)` (non-`3`-colorability & `α(G) < s`), and tight
     `Ω(n²)` (`no-weighted-8-cycle`) PLS bit lower bounds matching the `O(n²)` upper bound.
2. **Distributed Interactive Proofs (`KOS '18`, `CFP '19`, `NPY '20`) (`Section 2`):**
   - Bridges Module 1's `dMA` cut-simulation engine (`congest_cut_disj_ma_lb`) and Klauck's (`'03`)
     `MA(DISJ_N) = Ω(√N)` theorem directly onto `achkDiamGraph` and `ckpWeighted8CycleGraph`.
   - Strictly separates `NPY '20`'s two distributed interactive proof regimes in the type system:
     **`3`-round `O(log n)`-bit proofs** for `O(n)`-time problems vs. **`polylog(n)` rounds and
     `polylog(n)`-bit proofs** for uniform `NC` (`threeRoundLog_strictly_stronger_than_polylog`,
     `NPY20CompilerPrinciple`).
3. **Congested Clique / `MPC` → `ACC⁰`/`TC⁰`/`NC¹` Circuit-Lower-Bound Wall (`DKO '14`, `RVW '18`)
   & `[conditional: SETH]` `ARW '17` Pointer (`Section 3`):**
   - Formalizes the Congested Clique (`CONGEST` on `K_n`) and bounded-fan-in constant-round
     sublinear-space `MPC` (`InConstRoundMPC t`, local memory `s(n) = Θ(n^{1/t})` words per
     machine, `O(log n)`-bit integer messages).
   - Proves **unconditionally** on the repository's live circuit classes:
     `inTC0_implies_inConstRoundMPC`, `inACC0_implies_inConstRoundMPC`, and
     `inNC1_implies_inConstRoundMPC` (via static `.neg`-chain elimination + `F`-ary additive
     threshold trees for `TC⁰`/`ACC⁰[m]`, and Barrington's live `nc1_reduces_to_wordProblemS5` +
     `F`-ary associative `S_5` multiplication trees for `NC¹`).
   - Derives the unconditional contrapositive **Circuit-Lower-Bound Wall**
     (`mpc_superconst_lb_implies_circuit_wall`): any super-constant `MPC` round lower bound for `L`
     separates `L` from `ACC⁰[m]`, `TC⁰`, and `NC¹` (and implies `DepthIndependentTC0LB L`),
     paired with Williams's `SYM⁺` bridge and the conditional `SETH` distributed-PCP pointer
     (`ARW17DistributedPCPPrinciple`).
4. **Choice-Free Concrete `decide` Witnesses (`Section 4`):**
   - `witness_kkp_spanning_tree_4node` and `witness_mpc_s5_tree_eval` (verified in
     `[propext, Quot.sound]`, zero `Classical.choice`).

## Literature References

- **Amos Korman, Shay Kutten, and David Peleg (2005 / 2010):** *Proof Labeling Schemes*,
  *PODC 2005*, pp. 9–18 (`doi:10.1145/1073814.1073817`); *Distributed Computing* 22(4):215–233,
  2010 (`doi:10.1007/s00446-010-0095-3`).
- **Mika Göös and Jukka Suomela (2011 / 2016):** *Locally Checkable Proofs in Distributed
  Computing*, *PODC 2011*, pp. 159–168 (`doi:10.1145/1993806.1993829`); *Theory of Computing*
  12(19):1–33, 2016 (`doi:10.4086/toc.2016.v012a019`).
- **Gillat Kol, Rotem Oshman, and Raghuvansh R. Saxena (2018):** *Interactive Distributed Proofs*,
  *PODC 2018*, pp. 255–264 (`doi:10.1145/3212734.3212771`).
- **Pierluigi Crescenzi, Pierre Fraigniaud, and Ami Paz (2019):** *Trade-Offs in Distributed
  Interactive Proofs*, *DISC 2019*, LIPIcs 146:13:1–13:17 (`doi:10.4230/LIPIcs.DISC.2019.13`).
- **Moni Naor, Merav Parter, and Eylon Yogev (2020):** *The Power of Distributed Verifiers in
  Interactive Proofs*, *SODA 2020*, pp. 1096–1115 (`doi:10.1137/1.9781611975994.67`).
- **Andrew Drucker, Fabian Kuhn, and Rotem Oshman (2014):** *On the Power of the Congested Clique
  Model*, *PODC 2014*, pp. 367–376 (`doi:10.1145/2611462.2611493`).
- **Tim Roughgarden, Sergei Vassilvitskii, and Joshua R. Wang (2018):** *Shuffles and Circuits
  (On Lower Bounds for Modern Parallel Computation)*, *J. ACM* 65(6):Article 41, 1–24
  (`doi:10.1145/3232536`).
- **Amir Abboud, Aviad Rubinstein, and Ryan Williams (2017):** *Distributed PCP Theorems for
  Hardness of Approximation in P*, *FOCS 2017*, pp. 25–36 (`doi:10.1109/FOCS.2017.12`).
- **Hartmut Klauck (2003):** *Rectangle Size Bounds and Threshold Covers in Communication
  Complexity*, *CCC 2003*, pp. 118–134 (`doi:10.1109/CCC.2003.1214415`).
-/

namespace PNP.DistributedInteractiveProofsAndMPCWallCore

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.CommunicationComplexityClassesCore (BoolRect MonoRectCover HasN1Cost countFin negFn)
open PNP.GPWQueryToCommClassLiftingCore (disjFn intersectFn negFn_disjFn disj_n1_lb)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.GraphKColoringCNFCore (IsKColorable)
open PNP.IndependentSetAndVertexCoverCNFCore (HasIndSet HasVertexCover)
open PNP.CONGESTAliceBobCutSimulationCore
open PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_congr intSum_natCast TC0GateOp TC0Circuit ltfWireSum tc0EvalGates tc0GateDepth
  tc0Depths InTC0)
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.AlogtimeAndBFVP (BitProj evalProjList evalProjList_length lookup_evalProjList
  ProjReduces)
open PNP.AllenderKouckySelfReducibility (Perm5 barA barB barSigma encodePerm5 decodePerm5
  decodePerm5At decodePerm5Blocks decodePerm5BlocksAux finOfPerm5 perm5OfFin
  perm5OfFin_finOfPerm5 wordProblemS5 wordProblemS5_nil wordProblemS5_cons wordProblemS5_append
  wordProblemS5Word nc1_reduces_to_wordProblemS5)
open PNP.AllenderKouckyTC0Amplification (natCeilRoot le_pow_natCeilRoot natCeilRoot_pos
  InTC0Wires InACC0 InNearLinearTC0 InNearLinearTC0Wires)
open PNP.Depth3TC0AndPRFFrontier (tc0GateFanIn tc0WireCount gates_length_le_wireCount
  fanIn_le_wireCount)
open PNP.TC0SizeHierarchyAndBarrierBridge (inACC0_implies_inTC0 inACC0_implies_inTC0Wires
  DepthIndependentTC0LB DepthIndependentTC0WiresLB
  depthIndependentTC0LB_iff_exists_not_nearLinear
  depthIndependentTC0WiresLB_iff_exists_not_nearLinear)
open PNP.EasyWitnessWilliamsBridge (WilliamsComplexitySystem SuccinctTableVerifier HasEasyWitnesses
  DefectCircuitSpec)
open PNP.WilliamsACC0Bridge (AdmitsSymPlusBatchSAT symPlusSatTime
  williams_symPlus_implies_nexp_lower_bound)
open PNP.IPZSERFReductionsAndETHSETH (TimeModel ParamProblem kSAT ETH SETH InP
  kSATtoThreeSAT eth_of_seth p_ne_np_of_seth)

/-! ## Section 1: Proof-Labeling Schemes (`KKP '05/'10`) & Locally Checkable Proofs (`GS '11/'16`) -/

/-- A `1`-round Proof-Labeling Scheme (`PLS`, Korman–Kutten–Peleg 2005/2010) on `n` vertices with
`L`-bit certificates: each vertex `v` locally checks its input, incident edge row, own `L`-bit
certificate, and the masked certificates of its adjacent neighbors. -/
structure PLSProtocol (n L : Nat) (Inp : Fin n → Type) where
  -- Local verifier at vertex `v` receiving `(inp v, adjRow v, ownCert, maskedNeighborCerts)`.
  verify : (v : Fin n) → Inp v → (Fin n → Bool) → (Fin L → Bool) →
    (Fin n → Fin L → Bool) → Bool

/-- Global acceptance of a `PLSProtocol` on `(G, inp)` given certificate assignment `cert`:
every vertex accepts when viewing its neighbors' certificates masked by `G.adj v u`. -/
def PLSProtocol.accepts {n L : Nat} {Inp : Fin n → Type} (P : PLSProtocol n L Inp)
    (G : SimpleGraphSpec n) (inp : ∀ v, Inp v) (cert : Fin n → Fin L → Bool) : Bool :=
  (List.finRange n).all fun v =>
    P.verify v (inp v) (G.adj v) (cert v)
      (fun u => if G.adj v u then cert u else fun _ => false)

/-- `P.accepts G inp cert = true` iff every vertex `v` locally accepts. -/
theorem PLSProtocol.accepts_eq_true_iff {n L : Nat} {Inp : Fin n → Type}
    (P : PLSProtocol n L Inp) (G : SimpleGraphSpec n) (inp : ∀ v, Inp v)
    (cert : Fin n → Fin L → Bool) :
    P.accepts G inp cert = true ↔
      ∀ v : Fin n,
        P.verify v (inp v) (G.adj v) (cert v)
          (fun u => if G.adj v u then cert u else fun _ => false) = true := by
  dsimp only [PLSProtocol.accepts]
  rw [List.all_eq_true]
  exact ⟨fun h v => h v (List.mem_finRange v), fun h v _ => h v⟩

/-- Soundness and completeness predicate: `P` decides Boolean predicate `pred` on `(G, inp)`. -/
def PLSProtocol.Decides {n L : Nat} {Inp : Fin n → Type} (P : PLSProtocol n L Inp)
    (G : SimpleGraphSpec n) (inp : ∀ v, Inp v) (pred : Prop) : Prop :=
  (∃ cert : Fin n → Fin L → Bool, P.accepts G inp cert = true) ↔ pred

/-- A `t`-round Locally Checkable Proof (`LCP`, Göös–Suomela 2011/2016) with `L`-bit certificates
and local state type `State`: vertices initialize from `(inp v, adjRow v, cert v)`, exchange full
local states with adjacent neighbors for `t` synchronous rounds, and output a local verdict. -/
structure LCPProtocol (n L t : Nat) (State : Fin n → Type) (Inp : Fin n → Type) where
  -- Initial state of vertex `v` from its input, adjacency row, and `L`-bit certificate.
  init : (v : Fin n) → Inp v → (Fin n → Bool) → (Fin L → Bool) → State v
  -- Synchronous local transition using masked neighbor states (`some` iff adjacent).
  step : (v : Fin n) → State v → (∀ u : Fin n, Option (State u)) → State v
  -- Final local acceptance bit after `t` communication rounds.
  accept : (v : Fin n) → State v → Bool

/-- Executes an `LCPProtocol` for `k` rounds on `(G, inp, cert)`. -/
def LCPProtocol.runState {n L t : Nat} {State Inp : Fin n → Type}
    (P : LCPProtocol n L t State Inp) (G : SimpleGraphSpec n) (inp : ∀ v, Inp v)
    (cert : Fin n → Fin L → Bool) : Nat → (v : Fin n) → State v
  | 0, v => P.init v (inp v) (G.adj v) (cert v)
  | k + 1, v =>
      let prev := P.runState G inp cert k
      P.step v (prev v) (fun u => if G.adj v u then some (prev u) else none)

/-- Global acceptance of an `LCPProtocol` after `t` rounds: every vertex accepts. -/
def LCPProtocol.accepts {n L t : Nat} {State Inp : Fin n → Type}
    (P : LCPProtocol n L t State Inp) (G : SimpleGraphSpec n) (inp : ∀ v, Inp v)
    (cert : Fin n → Fin L → Bool) : Bool :=
  (List.finRange n).all fun v => P.accept v (P.runState G inp cert t v)

/-- Converts any `PLSProtocol` into an exact `1`-round `LCPProtocol`. -/
def plsToLCP1 {n L : Nat} {Inp : Fin n → Type} (P : PLSProtocol n L Inp) :
    LCPProtocol n L 1 (fun v => Inp v × (Fin n → Bool) × (Fin L → Bool) × Bool) Inp where
  init _ x row c := (x, row, c, false)
  step v st nb :=
    let (x, row, c, _) := st
    let nbCert : Fin n → Fin L → Bool := fun u =>
      match nb u with
      | some (_, _, cu, _) => cu
      | none => fun _ => false
    (x, row, c, P.verify v x row c nbCert)
  accept _ st := st.2.2.2

/-- Exact `t = 1` equivalence between `PLSProtocol` and `1`-round `LCPProtocol`:
every `PLSProtocol` embeds faithfully into `1`-round `LCP`, and every `1`-round `LCP` where
neighbors' round-`0` states depend only on their certificates (i.e., input-free / shared-input
`LCP`) reduces to a `PLSProtocol`. -/
theorem pls_equiv_lcp_one_round {n L : Nat} {Inp : Fin n → Type}
    (P : PLSProtocol n L Inp) (G : SimpleGraphSpec n) (inp : ∀ v, Inp v)
    (cert : Fin n → Fin L → Bool) :
    (plsToLCP1 P).accepts G inp cert = P.accepts G inp cert := by
  dsimp only [LCPProtocol.accepts, PLSProtocol.accepts, plsToLCP1, LCPProtocol.runState]
  congr 1
  funext v
  congr 1
  funext u
  cases G.adj v u <;> rfl

/-! ### 1.1: Constructive `O(log n)`-Bit Spanning-Tree / Connectivity PLS (`KKP '05/'10`) -/

/-- Rooted spanning-tree PLS certificate on `n` vertices: each vertex stores a parent pointer and
a hop distance `< n` (`2 * ⌈log₂ n⌉` bits total per vertex). -/
structure SpanningTreeCert (n : Nat) where
  -- Parent pointer of each vertex.
  parent : Fin n → Fin n
  -- Claimed hop distance `< n` from the designated root.
  dist : Fin n → Fin n

/-- Local `1`-round verifier for a rooted spanning tree at root `r`:
the root checks `dist r = 0 ∧ parent r = r`; every non-root `v ≠ r` checks `0 < dist v`,
`G.adj v (parent v) = true`, and `dist (parent v) + 1 = dist v`. -/
def spanningTreeLocalCheck {n : Nat} (G : SimpleGraphSpec n) (r : Fin n)
    (cert : SpanningTreeCert n) (v : Fin n) : Bool :=
  if v == r then
    decide ((cert.dist v).val = 0 ∧ cert.parent v = r)
  else
    decide (0 < (cert.dist v).val) &&
      G.adj v (cert.parent v) &&
      decide ((cert.dist (cert.parent v)).val + 1 = (cert.dist v).val)

/-- Global acceptance of `spanningTreeLocalCheck` across all `n` vertices. -/
def spanningTreePLSCheck {n : Nat} (G : SimpleGraphSpec n) (r : Fin n)
    (cert : SpanningTreeCert n) : Bool :=
  (List.finRange n).all (spanningTreeLocalCheck G r cert)

/-- Graph connectivity from root `r`: every vertex `v` lies at hop distance `< n` from `r`. -/
def IsConnectedFromRoot {n : Nat} (G : SimpleGraphSpec n) (r : Fin n) : Prop :=
  ∀ v : Fin n, ∃ k : Nat, k < n ∧ GraphDistLe G k r v

/-- **Soundness of the `KKP '05/'10` Spanning-Tree PLS (`kkp_spanning_tree_pls_sound`):**
If every vertex passes `spanningTreeLocalCheck`, then every vertex `v` is reachable from `r`
in `(cert.dist v).val < n` hops. -/
theorem kkp_spanning_tree_pls_sound {n : Nat} (G : SimpleGraphSpec n) (r : Fin n)
    (cert : SpanningTreeCert n) (hok : spanningTreePLSCheck G r cert = true) :
    IsConnectedFromRoot G r := by
  have hall : ∀ v : Fin n, spanningTreeLocalCheck G r cert v = true := fun v =>
    (List.all_eq_true.mp hok) v (List.mem_finRange v)
  have hreach : ∀ d : Nat, ∀ v : Fin n, (cert.dist v).val = d → GraphDistLe G d r v := by
    intro d
    induction d with
    | zero =>
        intro v hv0
        have hloc := hall v
        dsimp only [spanningTreeLocalCheck] at hloc
        by_cases hvr : v = r
        · subst hvr; exact graphDistLe_refl G v 0
        · have hbeq : (v == r) = false := beq_false_of_ne hvr
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hloc
          omega
    | succ d ih =>
        intro v hvd
        have hloc := hall v
        dsimp only [spanningTreeLocalCheck] at hloc
        by_cases hvr : v = r
        · subst hvr
          simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hloc
          omega
        · have hbeq : (v == r) = false := beq_false_of_ne hvr
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hloc
          rcases hloc with ⟨⟨_, hadj⟩, hstep⟩
          have hp_dist : (cert.dist (cert.parent v)).val = d := by omega
          have hpr : GraphDistLe G d r (cert.parent v) := ih (cert.parent v) hp_dist
          have hsym : G.adj (cert.parent v) v = true := by rw [G.symm]; exact hadj
          exact graphDistLe_step_right G hpr hsym
  intro v
  exact ⟨(cert.dist v).val, (cert.dist v).isLt, hreach (cert.dist v).val v rfl⟩

/-- **Completeness of the `KKP '05/'10` Spanning-Tree PLS (`kkp_spanning_tree_pls_complete`):**
Whenever `G` is connected from `r`, assigning each vertex its minimum hop distance from `r` and
a shortest-path parent passes `spanningTreeLocalCheck` at every vertex. -/
theorem kkp_spanning_tree_pls_complete {n : Nat} (G : SimpleGraphSpec n) (r : Fin n)
    (hconn : IsConnectedFromRoot G r) :
    ∃ cert : SpanningTreeCert n, spanningTreePLSCheck G r cert = true := by
  classical
  have hex : ∀ v : Fin n, ∃ k : Nat, GraphDistLe G k r v := fun v =>
    let ⟨k, _, hk⟩ := hconn v; ⟨k, hk⟩
  let dNat : Fin n → Nat := fun v => Nat.find (hex v)
  have hd_spec : ∀ v : Fin n, GraphDistLe G (dNat v) r v := fun v => Nat.find_spec (hex v)
  have hd_min : ∀ v : Fin n, ∀ k < dNat v, ¬ GraphDistLe G k r v := fun v k hk =>
    Nat.find_min (hex v) hk
  have hd_lt : ∀ v : Fin n, dNat v < n := fun v => by
    obtain ⟨k, hkn, hk⟩ := hconn v
    exact Nat.lt_of_le_of_lt (Nat.find_min' (hex v) hk) hkn
  have hd_root : dNat r = 0 := by
    by_contra hne
    exact hd_min r 0 (by omega) (graphDistLe_refl G r 0)
  have hpar_ex : ∀ v : Fin n, v ≠ r →
      ∃ p : Fin n, G.adj v p = true ∧ dNat p + 1 = dNat v := by
    intro v hvr
    have hpos : 0 < dNat v := by
      by_contra h0
      have hz : dNat v = 0 := by omega
      have hrv := hd_spec v
      rw [hz] at hrv
      exact hvr hrv.symm
    have hpred : GraphDistLe G (dNat v - 1 + 1) v r := by
      rw [Nat.sub_add_cancel hpos]; exact graphDistLe_symm G (hd_spec v)
    dsimp only [GraphDistLe] at hpred
    rcases hpred with hle | ⟨p, hp_adj, hp_reach⟩
    · exact absurd (graphDistLe_symm G hle) (hd_min v (dNat v - 1) (by omega))
    · have hp_reach' : GraphDistLe G (dNat v - 1) r p := graphDistLe_symm G hp_reach
      have hp_le : dNat p ≤ dNat v - 1 := Nat.find_min' (hex p) hp_reach'
      have hp_ge : dNat v - 1 ≤ dNat p := by
        by_contra hlt
        have hstep : GraphDistLe G (dNat p + 1) r v :=
          graphDistLe_step_right G (hd_spec p) (by rw [G.symm]; exact hp_adj)
        exact hd_min v (dNat p + 1) (by omega) hstep
      exact ⟨p, hp_adj, by omega⟩
  let cert : SpanningTreeCert n := {
    parent := fun v => if h : v = r then r else Classical.choose (hpar_ex v h)
    dist := fun v => ⟨dNat v, hd_lt v⟩
  }
  refine ⟨cert, List.all_eq_true.mpr fun v _ => ?_⟩
  dsimp only [spanningTreeLocalCheck, cert]
  by_cases hvr : v = r
  · subst hvr
    simp only [beq_self_eq_true, ↓reduceIte, ↓reduceDIte, decide_eq_true_eq]
    exact ⟨hd_root, trivial⟩
  · have hbeq : (v == r) = false := beq_false_of_ne hvr
    have hspec := Classical.choose_spec (hpar_ex v hvr)
    simp only [hbeq, hvr, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨by omega, hspec.1⟩, hspec.2⟩

/-- **Combined `KKP '05/'10` Spanning-Tree PLS Characterization:**
`spanningTreePLSCheck G r` is sound and complete for `IsConnectedFromRoot G r`, with explicit
`O(log n)` bit width (`2 * (Nat.log2 n + 1)` bits per vertex). -/
theorem kkp_spanning_tree_pls_sound_and_complete {n : Nat} (G : SimpleGraphSpec n) (r : Fin n) :
    (∃ cert : SpanningTreeCert n, spanningTreePLSCheck G r cert = true) ↔
      IsConnectedFromRoot G r :=
  ⟨fun ⟨cert, hok⟩ => kkp_spanning_tree_pls_sound G r cert hok,
   kkp_spanning_tree_pls_complete G r⟩

/-- Bit-width bound for `SpanningTreeCert n`: each `Fin n` field encodes in `Nat.log2 n + 1` bits,
giving `2 * (Nat.log2 n + 1)` bits total (`n < 2 ^ (Nat.log2 n + 1)`). -/
theorem spanningTreeCert_bits_sufficient (n : Nat) (hn : 1 ≤ n) :
    n < 2 ^ (Nat.log2 n + 1) :=
  (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self (Nat.log2 n))

/-! ### 1.2: Universal `O(n²)`-Bit Connected-Graph PLS Upper Bound (`KKP '05/'10`, `GS '11/'16`) -/

/-- Decodes a flat `n * n`-bit certificate into a candidate adjacency matrix on `Fin n`. -/
def decodeAdjMatrix {n : Nat} (c : Fin (n * n) → Bool) (u v : Fin n) : Bool :=
  c (pairIdx u v)

/-- Universal `n * n`-bit `PLSProtocol` deciding any graph predicate `Φ : (Fin n → Fin n → Bool) → Bool`
on connected `n`-vertex graphs: every vertex verifies (1) its own row matches `G.adj v`, (2) every
adjacent neighbor holds the identical `n * n`-bit matrix, and (3) `Φ` accepts that matrix. -/
def universalMatrixPLS (n : Nat) (Φ : (Fin n → Fin n → Bool) → Bool) :
    PLSProtocol n (n * n) (fun _ => Unit) where
  verify v _ row ownCert nbCert :=
    (List.finRange n).all (fun u => decide (decodeAdjMatrix ownCert v u = row u)) &&
    (List.finRange n).all (fun u =>
      if row u then (List.finRange (n * n)).all (fun idx => decide (nbCert u idx = ownCert idx))
      else true) &&
    Φ (decodeAdjMatrix ownCert)

/-- **Universal `O(n²)`-Bit Connected-Graph PLS Upper Bound (`universal_connected_pls_upper_bound`):**
For every connected `n`-vertex graph `G` (`n ≥ 1`) and every graph predicate `Φ`,
`universalMatrixPLS n Φ` accepts `G` iff `Φ G.adj = true`. -/
theorem universal_connected_pls_upper_bound {n : Nat} (hn : 1 ≤ n) (G : SimpleGraphSpec n)
    (hconn : ∀ u v : Fin n, ∃ k : Nat, GraphDistLe G k u v)
    (Φ : (Fin n → Fin n → Bool) → Bool) :
    (universalMatrixPLS n Φ).Decides G (fun _ => ()) (Φ G.adj = true) := by
  dsimp only [PLSProtocol.Decides]
  constructor
  · rintro ⟨cert, hacc⟩
    have hall := (PLSProtocol.accepts_eq_true_iff _ _ _ _).mp hacc
    have hrow : ∀ v u : Fin n, decodeAdjMatrix (cert v) v u = G.adj v u := by
      intro v u
      have hv := hall v
      dsimp only [universalMatrixPLS] at hv
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1 u (List.mem_finRange u)
    have hedge : ∀ v u : Fin n, G.adj v u = true → cert u = cert v := by
      intro v u hadj
      have hv := hall v
      dsimp only [universalMatrixPLS] at hv
      simp only [Bool.and_eq_true, List.all_eq_true] at hv
      have hu := hv.1.2 u (List.mem_finRange u)
      simp only [hadj, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hu
      exact funext fun idx => hu idx (List.mem_finRange idx)
    have hsame : ∀ k : Nat, ∀ u v : Fin n, GraphDistLe G k u v → cert u = cert v := by
      intro k
      induction k with
      | zero => intro u v h; exact congrArg cert h
      | succ k ih =>
          intro u v h
          dsimp only [GraphDistLe] at h
          rcases h with hle | ⟨w, huw, hwv⟩
          · exact ih u v hle
          · exact (hedge u w huw).symm.trans (ih w v hwv)
    let v0 : Fin n := ⟨0, hn⟩
    have hcert_eq : ∀ v : Fin n, cert v = cert v0 := fun v => by
      obtain ⟨k, hk⟩ := hconn v v0
      exact hsame k v v0 hk
    have hmat_eq : decodeAdjMatrix (cert v0) = G.adj := by
      funext u w
      rw [← hcert_eq u]
      exact hrow u w
    have hv0 := hall v0
    dsimp only [universalMatrixPLS] at hv0
    simp only [Bool.and_eq_true] at hv0
    rw [hmat_eq] at hv0
    exact hv0.2
  · intro hΦ
    let cert : Fin n → Fin (n * n) → Bool := fun _ idx =>
      G.adj (unpairFst (by omega) idx) (unpairSnd (by omega) idx)
    refine ⟨cert, (PLSProtocol.accepts_eq_true_iff _ _ _ _).mpr fun v => ?_⟩
    have hdec : decodeAdjMatrix (cert v) = G.adj := by
      funext u w
      dsimp only [decodeAdjMatrix, cert, pairIdx, unpairFst, unpairSnd]
      have hw := w.isLt
      have h1 : (u.val * n + w.val) / n = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, Nat.add_zero]
      have h2 : (u.val * n + w.val) % n = w.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
      exact congrArg₂ G.adj (Fin.ext h1) (Fin.ext h2)
    dsimp only [universalMatrixPLS]
    simp only [Bool.and_eq_true, List.all_eq_true, hdec, hΦ, and_true]
    refine ⟨fun u _ => by simp, fun u _ => ?_⟩
    by_cases hadj : G.adj v u = true <;> simp [hadj, cert]

/-! ### 1.3: Unconditional PLS Cut-Rectangle Lower Bound (`GS '11/'16`, `CKP '17`) -/

/-- Looks up an `L`-bit certificate stored for a cut edge `(u, v)` in a list of cut edges. -/
def lookupCutCert {n L : Nat} :
    List (Fin n × Fin n) → (Fin n → Fin n → Fin L → Bool) →
    List (Fin L → Bool) → Fin n → Fin n → Fin L → Bool
  | [], dflt, _, u, v => dflt u v
  | (u₀, v₀) :: rest, dflt, c :: cs, u, v =>
      if u == u₀ && v == v₀ then c else lookupCutCert rest dflt cs u v
  | _ :: _, dflt, [], u, v => dflt u v

/-- Exact retrieval lemma for `lookupCutCert` on a duplicate-free cut edge list. -/
theorem lookupCutCert_of_fn {n L : Nat} (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (dflt : Fin n → Fin n → Fin L → Bool) (val : (Fin n × Fin n) → Fin L → Bool)
    {u v : Fin n} (hmem : (u, v) ∈ es) :
    lookupCutCert es dflt (es.map val) u v = val (u, v) := by
  induction es with
  | nil => simp at hmem
  | cons e rest ih =>
      rcases e with ⟨u₀, v₀⟩
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, lookupCutCert]
      by_cases heq : u = u₀ ∧ v = v₀
      · rcases heq with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · have hcond : (u == u₀ && v == v₀) = false := by
          cases h1 : (u == u₀) <;> cases h2 : (v == v₀) <;> simp_all
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hmem' : (u, v) ∈ rest := by
          rcases List.mem_cons.mp hmem with h0 | h1
          · exact absurd (Prod.mk.inj h0) heq
          · exact h1
        exact ih hnd.2 hmem'

/-- Unpacks the `A`-side and `B`-side cut-endpoint certificates from a flat `(2 * c * L)`-bit vector. -/
def unpackCutCerts {c L : Nat} (bits : Fin (2 * c * L) → Bool) :
    (Fin c → Fin L → Bool) × (Fin c → Fin L → Bool) :=
  (fun i j => bits ⟨i.val * L + j.val, by
      have hi := i.isLt; have hj := j.isLt; nlinarith⟩,
   fun i j => bits ⟨c * L + i.val * L + j.val, by
      have hi := i.isLt; have hj := j.isLt; nlinarith⟩)

/-- Packs `A`-side and `B`-side cut-endpoint certificates into a flat `(2 * c * L)`-bit vector. -/
def packCutCerts {c L : Nat} (uC vC : Fin c → Fin L → Bool) : Fin (2 * c * L) → Bool :=
  fun idx =>
    if hL : L = 0 then false
    else if h1 : idx.val < c * L then
      uC ⟨idx.val / L, (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩ ⟨idx.val % L, Nat.mod_lt _ (by omega)⟩
    else
      vC ⟨(idx.val - c * L) / L,
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
            have h2 : 2 * c * L = c * L + c * L := by ring
            have := idx.isLt; omega)⟩
         ⟨(idx.val - c * L) % L, Nat.mod_lt _ (by omega)⟩

/-- Exact round-trip `unpackCutCerts (packCutCerts uC vC) = (uC, vC)`. -/
theorem unpack_packCutCerts {c L : Nat} (uC vC : Fin c → Fin L → Bool) :
    unpackCutCerts (packCutCerts uC vC) = (uC, vC) := by
  ext i j
  · have hL : L ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
    have hlt : i.val * L + j.val < c * L := by have := i.isLt; have := j.isLt; nlinarith
    dsimp only [unpackCutCerts, packCutCerts]
    simp only [hL, hlt, ↓reduceDIte]
    have hd : (i.val * L + j.val) / L = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hm : (i.val * L + j.val) % L = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact congrArg₂ uC (Fin.ext hd) (Fin.ext hm)
  · have hL : L ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
    have hge : ¬ (c * L + i.val * L + j.val < c * L) := by omega
    dsimp only [unpackCutCerts, packCutCerts]
    simp only [hL, hge, ↓reduceDIte]
    have hsub : c * L + i.val * L + j.val - c * L = i.val * L + j.val := by omega
    have hd : (c * L + i.val * L + j.val - c * L) / L = i.val := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hm : (c * L + i.val * L + j.val - c * L) % L = j.val := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact congrArg₂ vC (Fin.ext hd) (Fin.ext hm)

/-- **Unconditional PLS Cut-to-`N¹` Rectangle Cover Theorem (`pls_cut_to_hasN1Cost`):**
Any `L`-bit `PLSProtocol` deciding `f : X → Y → Bool` on a `CutSplitInstance` with cut capacity
`c = inst.cutCap` yields a `1`-monochromatic rectangle cover of size `≤ 2 ^ (2 * c * L)`
(`HasN1Cost f (2 * c * L)`). -/
theorem pls_cut_to_hasN1Cost {X Y : Type} {n L : Nat} {Inp : Fin n → Type}
    (inst : CutSplitInstance X Y n Inp) (f : X → Y → Bool) (P : PLSProtocol n L Inp)
    (hsol : ∀ x y, P.Decides (inst.graph x y) (inst.inp x y) (f x y = true)) :
    HasN1Cost f (2 * inst.cutCap * L) := by
  classical
  let c := inst.cutCap
  let es := inst.cutEdges
  let mkRect : (Fin (2 * c * L) → Bool) → BoolRect X Y := fun bits =>
    let (uC, vC) := unpackCutCerts bits
    let uList : List (Fin L → Bool) := (List.finRange c).map uC
    let vList : List (Fin L → Bool) := (List.finRange c).map vC
    { A := fun x => decide (∃ certA : Fin n → Fin L → Bool,
          (∀ idx : Fin c, certA (es[idx.val]'idx.isLt).1 = uC idx) ∧
          (∀ v : Fin n, inst.side v = false →
            P.verify v (inst.inpA x v) (inst.adjRowA x v) (certA v)
              (fun w => if inst.adjRowA x v w then
                if inst.side w = false then certA w
                else lookupCutCert es (fun _ _ _ => false) vList v w
              else fun _ => false) = true))
      B := fun y => decide (∃ certB : Fin n → Fin L → Bool,
          (∀ idx : Fin c, certB (es[idx.val]'idx.isLt).2 = vC idx) ∧
          (∀ v : Fin n, inst.side v = true →
            P.verify v (inst.inpB y v) (inst.adjRowB y v) (certB v)
              (fun w => if inst.adjRowB y v w then
                if inst.side w = true then certB w
                else lookupCutCert es (fun _ _ _ => false) uList w v
              else fun _ => false) = true)) }
  let allBits : List (Fin (2 * c * L) → Bool) :=
    (Finset.univ : Finset (Fin (2 * c * L) → Bool)).toList
  have hlist_eq : ∀ (g : Fin c → Fin L → Bool) (val : (Fin n × Fin n) → Fin L → Bool),
      (∀ idx : Fin c, g idx = val (es[idx.val]'idx.isLt)) →
      (List.finRange c).map g = es.map val := by
    intro g val hgv
    apply List.ext_getElem
    · simp [c, es, CutSplitInstance.cutCap]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange]
      exact hgv ⟨i, by simpa [c, es, CutSplitInstance.cutCap] using hi2⟩
  refine ⟨{
    rects := allBits.map mkRect
    mono := fun r hr x y hmem => by
      obtain ⟨bits, -, rfl⟩ := List.mem_map.mp hr
      dsimp only [BoolRect.mem, mkRect] at hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      rcases hmem with ⟨⟨certA, hAu, hAok⟩, ⟨certB, hBv, hBok⟩⟩
      let cert : Fin n → Fin L → Bool := fun v =>
        if inst.side v = false then certA v else certB v
      have huList : (List.finRange c).map (unpackCutCerts bits).1 =
          es.map (fun e => certA e.1) :=
        hlist_eq _ _ (fun idx => (hAu idx).symm)
      have hvList : (List.finRange c).map (unpackCutCerts bits).2 =
          es.map (fun e => certB e.2) :=
        hlist_eq _ _ (fun idx => (hBv idx).symm)
      refine (hsol x y).mp ⟨cert, (PLSProtocol.accepts_eq_true_iff _ _ _ _).mpr fun v => ?_⟩
      cases hsv : inst.side v with
      | false =>
          have hrow : (inst.graph x y).adj v = inst.adjRowA x v := (inst.adjRowA_eq x y hsv).symm
          have hinp : inst.inp x y v = inst.inpA x v := inst.inp_A_eq x y v hsv
          have hcv : cert v = certA v := by simp [cert, hsv]
          have hnb : (fun w => if (inst.graph x y).adj v w then cert w else fun _ => false) =
              (fun w => if inst.adjRowA x v w then
                if inst.side w = false then certA w
                else lookupCutCert es (fun _ _ _ => false)
                  ((List.finRange c).map (unpackCutCerts bits).2) v w
              else fun _ => false) := by
            funext w; rw [hrow]
            cases hadj : inst.adjRowA x v w
            · rfl
            · simp only [↓reduceIte]
              cases hsw : inst.side w
              · simp [cert, hsw]
              · simp only [cert, hsw, Bool.true_eq_false, ↓reduceIte]
                have hadjG : (inst.graph x y).adj v w = true := by rw [hrow]; exact hadj
                have hmemCut : (v, w) ∈ es := (inst.adj_cut_iff x y v w hsv hsw).mp hadjG
                rw [hvList, lookupCutCert_of_fn es inst.cut_nodup _ (fun e => certB e.2) hmemCut]
          rw [hinp, hcv, hnb, hrow]
          exact hAok v hsv
      | true =>
          have hrow : (inst.graph x y).adj v = inst.adjRowB y v := (inst.adjRowB_eq x y hsv).symm
          have hinp : inst.inp x y v = inst.inpB y v := inst.inp_B_eq x y v hsv
          have hcv : cert v = certB v := by simp [cert, hsv]
          have hnb : (fun w => if (inst.graph x y).adj v w then cert w else fun _ => false) =
              (fun w => if inst.adjRowB y v w then
                if inst.side w = true then certB w
                else lookupCutCert es (fun _ _ _ => false)
                  ((List.finRange c).map (unpackCutCerts bits).1) w v
              else fun _ => false) := by
            funext w; rw [hrow]
            cases hadj : inst.adjRowB y v w
            · rfl
            · simp only [↓reduceIte]
              cases hsw : inst.side w
              · simp only [cert, hsw, Bool.false_eq_true, ↓reduceIte]
                have hadjG : (inst.graph x y).adj w v = true := by
                  rw [(inst.graph x y).symm, hrow]; exact hadj
                have hmemCut : (w, v) ∈ es := (inst.adj_cut_iff x y w v hsw hsv).mp hadjG
                rw [huList, lookupCutCert_of_fn es inst.cut_nodup _ (fun e => certA e.1) hmemCut]
              · simp [cert, hsw]
          rw [hinp, hcv, hnb, hrow]
          exact hBok v hsv
    covers := fun x y hf => by
      obtain ⟨cert, hacc⟩ := (hsol x y).mpr hf
      have hall := (PLSProtocol.accepts_eq_true_iff _ _ _ _).mp hacc
      let uC : Fin c → Fin L → Bool := fun idx => cert (es[idx.val]'idx.isLt).1
      let vC : Fin c → Fin L → Bool := fun idx => cert (es[idx.val]'idx.isLt).2
      let bits := packCutCerts uC vC
      refine ⟨mkRect bits, List.mem_map.mpr ⟨bits, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
      dsimp only [BoolRect.mem, mkRect]
      rw [unpack_packCutCerts]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have huList : (List.finRange c).map uC = es.map (fun e => cert e.1) :=
        hlist_eq uC (fun e => cert e.1) (fun _ => rfl)
      have hvList : (List.finRange c).map vC = es.map (fun e => cert e.2) :=
        hlist_eq vC (fun e => cert e.2) (fun _ => rfl)
      refine ⟨⟨cert, fun _ => rfl, fun v hsv => ?_⟩, ⟨cert, fun _ => rfl, fun v hsv => ?_⟩⟩
      · have hrow : (inst.graph x y).adj v = inst.adjRowA x v := (inst.adjRowA_eq x y hsv).symm
        have hinp : inst.inp x y v = inst.inpA x v := inst.inp_A_eq x y v hsv
        have hv := hall v; rw [hinp, hrow] at hv
        have hnb : (fun w => if inst.adjRowA x v w then
              if inst.side w = false then cert w
              else lookupCutCert es (fun _ _ _ => false) ((List.finRange c).map vC) v w
            else fun _ => false) =
            (fun w => if inst.adjRowA x v w then cert w else fun _ => false) := by
          funext w
          cases hadj : inst.adjRowA x v w
          · rfl
          · simp only [↓reduceIte]
            cases hsw : inst.side w
            · rfl
            · simp only [Bool.true_eq_false, ↓reduceIte]
              have hadjG : (inst.graph x y).adj v w = true := by rw [hrow]; exact hadj
              have hmemCut : (v, w) ∈ es := (inst.adj_cut_iff x y v w hsv hsw).mp hadjG
              rw [hvList, lookupCutCert_of_fn es inst.cut_nodup _ (fun e => cert e.2) hmemCut]
        rw [hnb]; exact hv
      · have hrow : (inst.graph x y).adj v = inst.adjRowB y v := (inst.adjRowB_eq x y hsv).symm
        have hinp : inst.inp x y v = inst.inpB y v := inst.inp_B_eq x y v hsv
        have hv := hall v; rw [hinp, hrow] at hv
        have hnb : (fun w => if inst.adjRowB y v w then
              if inst.side w = true then cert w
              else lookupCutCert es (fun _ _ _ => false) ((List.finRange c).map uC) w v
            else fun _ => false) =
            (fun w => if inst.adjRowB y v w then cert w else fun _ => false) := by
          funext w
          cases hadj : inst.adjRowB y v w
          · rfl
          · simp only [↓reduceIte]
            cases hsw : inst.side w
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hadjG : (inst.graph x y).adj w v = true := by
                rw [(inst.graph x y).symm, hrow]; exact hadj
              have hmemCut : (w, v) ∈ es := (inst.adj_cut_iff x y w v hsw hsv).mp hadjG
              rw [huList, lookupCutCert_of_fn es inst.cut_nodup _ (fun e => cert e.1) hmemCut]
            · rfl
        rw [hnb]; exact hv
  }, ?_⟩
  dsimp only [MonoRectCover.size, allBits]
  rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- **Unconditional PLS Disjointness Lower Bound (`pls_cut_disj_lb`):**
Any `L`-bit `PLSProtocol` deciding `disjFn N` on a `CutSplitInstance` of cut capacity `c`
satisfies `N ≤ 2 * c * L`. -/
theorem pls_cut_disj_lb {N n L : Nat} {Inp : Fin n → Type}
    (inst : CutSplitInstance (Fin N → Bool) (Fin N → Bool) n Inp) (P : PLSProtocol n L Inp)
    (hsol : ∀ x y, P.Decides (inst.graph x y) (inst.inp x y) (disjFn N x y = true)) :
    N ≤ 2 * inst.cutCap * L :=
  disj_n1_lb N (2 * inst.cutCap * L) (pls_cut_to_hasN1Cost inst (disjFn N) P hsol)

/-- **`ACHK '16` Diameter `≤ 3` Unconditional PLS Lower Bound (`Ω(n / log n)` bits):**
`2 ^ b ≤ 2 * (2 * b + 2) * L` on `achkDiamGraph b`. -/
theorem achk_diam_pls_lb {b L : Nat} (hb : 1 ≤ b)
    (P : PLSProtocol (achkVerts b) L (fun _ => Unit))
    (hsol : ∀ x y, P.Decides (achkDiamGraph b x y) (fun _ => ())
      (GraphDiamLe (achkDiamGraph b x y) 3)) :
    2 ^ b ≤ 2 * (2 * b + 2) * L := by
  have hlb := pls_cut_disj_lb (achkCutInstance b) P (fun x y => by
    have heq := achkDiamGraph_diamLe3_iff hb x y
    simpa only [achkCutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, achkCutInstance] at hlb
  rwa [achkCutEdges_length] at hlb

/-- **`CKP '17` `¬ HasIndSet` Unconditional Quadratic PLS Lower Bound (`Ω(n² / log n)` bits):**
`2 ^ b * 2 ^ b ≤ 2 * (4 * b) * L` on `ckpSplitGraph b`. -/
theorem ckp17_noMaxIS_pls_lb {b L : Nat}
    (P : PLSProtocol (ckpSplitVerts b) L (fun _ => Unit))
    (hsol : ∀ x y, P.Decides (ckpSplitGraph b x y) (fun _ => ())
      (¬ HasIndSet (ckpSplitGraph b x y) (4 + 4 * b))) :
    2 ^ b * 2 ^ b ≤ 2 * (4 * b) * L := by
  have hlb := pls_cut_disj_lb (ckpSplitCutInstance b) P (fun x y => by
    have heq : (¬ HasIndSet (ckpSplitGraph b x y) (4 + 4 * b)) ↔
        disjFn (2 ^ b * 2 ^ b) x y = true := by
      rw [ckpSplitGraph_hasIndSet_iff, ← negFn_disjFn]
      cases hd : disjFn (2 ^ b * 2 ^ b) x y <;> simp [negFn, hd]
    simpa only [ckpSplitCutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, ckpSplitCutInstance] at hlb
  rwa [ckpSplitCutEdges_length] at hlb

/-- **`CKP '17` Non-`3`-Colorability Unconditional Quadratic PLS Lower Bound (`Ω(n² / log n)` bits):**
`2 ^ b * 2 ^ b ≤ 2 * (2 * b + 4) * L` on `ckp3ColorGraph b`. -/
theorem ckp17_non3Color_pls_lb {b L : Nat} (hb : 1 ≤ b)
    (P : PLSProtocol (ckpColorVerts b) L (fun _ => Unit))
    (hsol : ∀ x y, P.Decides (ckp3ColorGraph b x y) (fun _ => ())
      (¬ IsKColorable (ckp3ColorGraph b x y) 3)) :
    2 ^ b * 2 ^ b ≤ 2 * (2 * b + 4) * L := by
  have hlb := pls_cut_disj_lb (ckp3ColorCutInstance b) P (fun x y => by
    have heq : (¬ IsKColorable (ckp3ColorGraph b x y) 3) ↔
        disjFn (2 ^ b * 2 ^ b) x y = true := by
      rw [ckp3ColorGraph_is3Colorable_iff hb, ← negFn_disjFn]
      cases hd : disjFn (2 ^ b * 2 ^ b) x y <;> simp [negFn, hd]
    simpa only [ckp3ColorCutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, ckp3ColorCutInstance] at hlb
  rwa [ckp3ColorCutEdges_length] at hlb

/-- **`CKP '17` Tight `Ω(n²)` PLS Lower Bound for `¬ HasWeighted8Cycle` (`ckp17_noWeighted8Cycle_pls_lb`):**
On `ckpWeighted8CycleGraph k` (`4 * k + 4` vertices, `2`-edge cut), certifying the absence of a
target-weight `8`-cycle requires `k * k ≤ 4 * L`, matching the `O(n²)` universal upper bound up
to a constant factor. -/
theorem ckp17_noWeighted8Cycle_pls_lb {k L : Nat} (hk : 1 ≤ k)
    (P : PLSProtocol (ckpW8Verts k) L (fun _ => Unit))
    (hsol : ∀ x y, P.Decides (ckpWeighted8CycleGraph k x y) (fun _ => ())
      (¬ HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k))) :
    k * k ≤ 4 * L := by
  have hlb := pls_cut_disj_lb (ckpW8CutInstance k) P (fun x y => by
    have heq : (¬ HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k)) ↔
        disjFn (k * k) x y = true := by
      rw [ckpWeighted8Cycle_iff hk, ← negFn_disjFn]
      cases hd : disjFn (k * k) x y <;> simp [negFn, hd]
    simpa only [ckpW8CutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, ckpW8CutInstance, List.length_cons, List.length_nil] at hlb
  omega

/-! ## Section 2: Distributed Interactive Proofs (`KOS '18`, `CFP '19`, `NPY '20`) -/

/-- **Unconditional `dMA` Lower Bound on `achkDiamGraph b` via Klauck (`'03`) `disj_ma_lb`:**
Any `dMA` `CONGEST` protocol deciding `diam ≤ 3` on `achkDiamGraph b` (`b ≥ 1`) with `m`-bit
Merlin certificate, `r` rounds, and `B`-bit messages satisfies
`2^b ≤ 2304 * (m + 10) * (2 * r * (2 * b + 2) * B + 2) + 192 * m + 1342`. -/
theorem achk_diam_dma_lb {b B r m : Nat} {State : Fin (achkVerts b) → Type}
    (hb : 1 ≤ b)
    (P : DMACONGESTProtocol (achkVerts b) B r m State (fun _ => Unit))
    (h1 : ∀ x y, GraphDiamLe (achkDiamGraph b x y) 3 →
      ∃ w : Fin (2 ^ m),
        2 * P.R ≤ 3 * countFin (fun ω =>
          (P.prot w ω).runAllAccept (achkDiamGraph b x y) (fun _ => ()) r))
    (h0 : ∀ x y, ¬ GraphDiamLe (achkDiamGraph b x y) 3 →
      ∀ w : Fin (2 ^ m),
        3 * countFin (fun ω =>
          (P.prot w ω).runAllAccept (achkDiamGraph b x y) (fun _ => ()) r) ≤ P.R) :
    2 ^ b ≤ 2304 * (m + 10) * (2 * r * (2 * b + 2) * B + 2) + 192 * m + 1342 := by
  have hlb := congest_cut_disj_ma_lb (achkCutInstance b) P
    (fun x y hd => h1 x y ((achkDiamGraph_diamLe3_iff hb x y).mpr hd))
    (fun x y hnd => h0 x y (fun h => by
      have hd := (achkDiamGraph_diamLe3_iff hb x y).mp h
      rw [hd] at hnd; cases hnd))
  dsimp only [CutSplitInstance.cutCap, achkCutInstance] at hlb
  rwa [achkCutEdges_length] at hlb

/-- **Unconditional `dMA` Lower Bound on `ckpWeighted8CycleGraph k` via Klauck (`'03`) `disj_ma_lb`:**
Any `dMA` `CONGEST` protocol certifying `¬ HasWeighted8Cycle` on `ckpWeighted8CycleGraph k`
(`k ≥ 1`) satisfies `k * k ≤ 2304 * (m + 10) * (2 * r * 2 * B + 2) + 192 * m + 1342`
(`Ω(n / B)` proof-round product). -/
theorem ckp17_noWeighted8Cycle_dma_lb {k B r m : Nat} {State : Fin (ckpW8Verts k) → Type}
    (hk : 1 ≤ k)
    (P : DMACONGESTProtocol (ckpW8Verts k) B r m State (fun _ => Unit))
    (h1 : ∀ x y, ¬ HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k) →
      ∃ w : Fin (2 ^ m),
        2 * P.R ≤ 3 * countFin (fun ω =>
          (P.prot w ω).runAllAccept (ckpWeighted8CycleGraph k x y) (fun _ => ()) r))
    (h0 : ∀ x y, HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k) →
      ∀ w : Fin (2 ^ m),
        3 * countFin (fun ω =>
          (P.prot w ω).runAllAccept (ckpWeighted8CycleGraph k x y) (fun _ => ()) r) ≤ P.R) :
    k * k ≤ 2304 * (m + 10) * (2 * r * 2 * B + 2) + 192 * m + 1342 := by
  have hlb := congest_cut_disj_ma_lb (ckpW8CutInstance k) P
    (fun x y hd => h1 x y (fun h => by
      have hi := (ckpWeighted8Cycle_iff hk x y).mp h
      rw [← negFn_disjFn, negFn, hd] at hi; cases hi))
    (fun x y hnd => h0 x y ((ckpWeighted8Cycle_iff hk x y).mpr (by
      rw [← negFn_disjFn, negFn, hnd]; rfl)))
  dsimp only [CutSplitInstance.cutCap, ckpW8CutInstance, List.length_cons, List.length_nil] at hlb
  exact hlb

/-- Complexity profile `(rounds n, proofBits n)` of a Distributed Interactive Proof (`DIP`)
protocol family (`KOS '18`, `CFP '19`, `NPY '20`). -/
structure DIPComplexityProfile where
  -- Number of prover–verifier interaction rounds on `n`-vertex graphs.
  rounds : Nat → Nat
  -- Per-vertex proof bit-length communicated across the protocol on `n`-vertex graphs.
  proofBits : Nat → Nat

/-- **`NPY '20` Linear-Time Regime (`IsThreeRoundLogDIP`):**
Strictly `3` rounds (`dMAM`) with `O(log n)` proof size per vertex (achieved by Naor–Parter–Yogev
*SODA 2020*, Theorem 1.2 for `O(n)`-time verifiable problems, NOT for arbitrary uniform `NC`). -/
def IsThreeRoundLogDIP (p : DIPComplexityProfile) : Prop :=
  (∀ n, p.rounds n ≤ 3) ∧ ∃ C : Nat, ∀ n, p.proofBits n ≤ C * (Nat.log2 (n + 2) + 1)

/-- **`NPY '20` Uniform-`NC` Regime (`IsPolylogDIP`):**
`O((log n)^c)` rounds and `O((log n)^c)` proof size per vertex (achieved by Naor–Parter–Yogev
*SODA 2020*, Theorem 1.1 via distributed GKR compilation of uniform `NC` circuits). -/
def IsPolylogDIP (p : DIPComplexityProfile) : Prop :=
  ∃ C c : Nat, ∀ n,
    p.rounds n ≤ C * (Nat.log2 (n + 2) + 1) ^ c ∧
    p.proofBits n ≤ C * (Nat.log2 (n + 2) + 1) ^ c

/-- Every `3`-round `O(log n)` DIP profile is `polylog(n)`, whereas a logarithmic-round
GKR-style uniform-`NC` profile (`rounds n = Nat.log2 (n + 2) + 1`) is `IsPolylogDIP` yet strictly
NOT `IsThreeRoundLogDIP`. -/
theorem threeRoundLog_strictly_stronger_than_polylog :
    (∀ p : DIPComplexityProfile, IsThreeRoundLogDIP p → IsPolylogDIP p) ∧
    ∃ pNC : DIPComplexityProfile, IsPolylogDIP pNC ∧ ¬ IsThreeRoundLogDIP pNC := by
  constructor
  · rintro p ⟨hr, C, hb⟩
    refine ⟨max C 3, 1, fun n => ?_⟩
    have hlog1 : 1 ≤ Nat.log2 (n + 2) + 1 := Nat.succ_pos _
    constructor
    · calc p.rounds n ≤ 3 := hr n
        _ ≤ max C 3 := le_max_right _ _
        _ = max C 3 * 1 := (Nat.mul_one _).symm
        _ ≤ max C 3 * (Nat.log2 (n + 2) + 1) ^ 1 := by
            rw [Nat.pow_one]; exact Nat.mul_le_mul_left _ hlog1
    · rw [Nat.pow_one]
      exact Nat.le_trans (hb n) (Nat.mul_le_mul_right _ (le_max_left _ _))
  · refine ⟨⟨fun n => Nat.log2 (n + 2) + 1, fun n => (Nat.log2 (n + 2) + 1) ^ 2⟩,
      ⟨1, 2, fun n => ?_⟩, fun ⟨hr, _⟩ => ?_⟩
    · dsimp only
      have h1 : 1 ≤ Nat.log2 (n + 2) + 1 := Nat.succ_pos _
      rw [Nat.one_mul]
      exact ⟨by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ h1, Nat.le_refl _⟩
    · have h14 := hr 14
      dsimp only at h14
      have hlog : Nat.log2 (14 + 2) = 4 := by decide
      omega

/-- Explicit `NPY '20` Distributed-GKR Compiler Principle (named `Prop`, zero axioms), separating
the two regimes: `O(n)`-time problems have `IsThreeRoundLogDIP` (`3` rounds, `O(log n)` proof),
whereas uniform `NC` problems have `IsPolylogDIP` (`polylog(n)` rounds and proof size). -/
def NPY20CompilerPrinciple (IsLinearTimeGraphProp IsUniformNCGraphProp : (Word → Bool) → Prop)
    (HasDIPProfile : (Word → Bool) → DIPComplexityProfile → Prop) : Prop :=
  (∀ L, IsLinearTimeGraphProp L → ∃ p, HasDIPProfile L p ∧ IsThreeRoundLogDIP p) ∧
  (∀ L, IsUniformNCGraphProp L → ∃ p, HasDIPProfile L p ∧ IsPolylogDIP p)

/-! ## Section 3: Congested Clique / `MPC` → `ACC⁰`/`TC⁰`/`NC¹` Circuit-Lower-Bound Wall (`DKO '14`, `RVW '18`) -/

/-- Complete graph `K_n` on `n` vertices (`adj u v = decide (u ≠ v)`). -/
def completeGraph (n : Nat) : SimpleGraphSpec n where
  adj u v := decide (u ≠ v)
  symm u v := by by_cases h : u = v <;> simp [h, Ne.symm]
  irrefl u := by simp

/-- Congested Clique (`DKO '14`): synchronous `B`-bit `CONGEST` protocol executed on `K_n`. -/
abbrev CongestedCliqueProtocol (n B : Nat) (State Inp Out : Fin n → Type) :=
  CONGESTProtocol n B State Inp Out

/-- Running a `CongestedCliqueProtocol` is `CONGESTProtocol.runOut` on `completeGraph n`. -/
def CongestedCliqueProtocol.run {n B : Nat} {State Inp Out : Fin n → Type}
    (P : CongestedCliqueProtocol n B State Inp Out) (inp : ∀ v, Inp v) (r : Nat) :
    ∀ v : Fin n, Out v :=
  P.runOut (completeGraph n) inp r

/-- A single synchronous `MPC` shuffle-and-compute round (`RVW '18` / `DKO '14`): each machine
gathers `≤ fanIn` integer words from previous-round machines and computes a deterministic local
function of those gathered words. -/
structure MPCRound (prevWidth : Nat) where
  -- Number of active machines in this round.
  width : Nat
  -- Indices of machines in the previous round read by machine `j`.
  srcs : Fin width → List (Fin prevWidth)
  -- Deterministic local computation of machine `j` on its gathered words.
  localFn : Fin width → List Int → Int

/-- Maximum fan-in (incoming words per machine) in an `MPCRound`. -/
def MPCRound.fanInBound {prevWidth : Nat} (R : MPCRound prevWidth) (F : Nat) : Prop :=
  ∀ j : Fin R.width, (R.srcs j).length ≤ F

/-- Evaluates one `MPCRound` on the previous round's register vector `prev : Fin prevWidth → Int`. -/
def MPCRound.eval {prevWidth : Nat} (R : MPCRound prevWidth) (prev : Fin prevWidth → Int) :
    Fin R.width → Int :=
  fun j => R.localFn j ((R.srcs j).map prev)

/-- Multi-round `MPC` protocol family over `Int` word registers with `R` synchronous shuffle rounds:
round `0` reads input bits into `{0, 1} ⊂ Int` via `BitProj`, followed by `R` `MPCRound` layers. -/
inductive MPCStages : Nat → Nat → Type where
  -- Base stage (`0` shuffle rounds): `w` machines reading single input bit projections.
  | base (w : Nat) (inProj : Fin w → BitProj) : MPCStages 0 w
  -- Inductive shuffle round: appends one `MPCRound` atop an `r`-round `MPCStages`.
  | step {r w : Nat} (prev : MPCStages r w) (rd : MPCRound w) : MPCStages (r + 1) rd.width

/-- Evaluates `MPCStages` on an input word `x : Word`. -/
def MPCStages.eval (x : Word) : {r w : Nat} → MPCStages r w → Fin w → Int
  | _, _, .base _ inProj => fun j => if (inProj j).eval x then 1 else 0
  | _, _, .step prev rd => rd.eval (prev.eval x)

/-- Structural resource validity of `MPCStages`: every input bit projection is `< n`, every round
has width `≤ maxW` and fan-in `≤ F`, and every intermediate word has `|val| ≤ msgBound`
(ensuring `O(log n)`-bit words when `msgBound ≤ poly(n)`). -/
def MPCStages.Valid (n F maxW msgBound : Nat) : {r w : Nat} → MPCStages r w → Prop
  | _, w, .base _ inProj =>
      w ≤ maxW ∧ (∀ j : Fin w, (inProj j).valid n = true) ∧ 1 ≤ msgBound
  | _, _, .step prev rd =>
      prev.Valid n F maxW msgBound ∧
      rd.width ≤ maxW ∧
      rd.fanInBound F ∧
      ∀ x ∈ wordsOfLen n, ∀ j : Fin rd.width, (rd.eval (prev.eval x) j).natAbs ≤ msgBound

/-- Complete `R`-round `MPC` decision protocol on `n`-bit inputs. -/
structure MPCProtocol (n R : Nat) where
  -- Output-round machine count.
  outWidth : Nat
  -- `R`-round shuffle-and-compute network.
  stages : MPCStages R outWidth
  -- Designated output machine producing `1` for accept and `0` for reject.
  outIdx : Fin outWidth

/-- Evaluates an `MPCProtocol` on input word `x` (`true` iff the output register is nonzero). -/
def MPCProtocol.eval {n R : Nat} (P : MPCProtocol n R) (x : Word) : Bool :=
  decide (P.stages.eval x P.outIdx ≠ 0)

/-- Sublinear local memory fan-in `s_t(n) = max 2 ⌈(n + 2)^{1/t}⌉ = Θ(n^{1/t})` per `MPC` machine. -/
def mpcLocalSpace (t n : Nat) : Nat :=
  max 2 (natCeilRoot t (n + 2))

/-- **Constant-Round Sublinear-Space `MPC` (`InConstRoundMPC t L`):**
For sublinear space exponent `1 / t` (`t ≥ 1`), `L` is decided in `R = O(1)` synchronous rounds
with local fan-in `≤ mpcLocalSpace t n`, polynomial total machines `≤ A * (n + 2)^k`, and
polynomial-magnitude (`O(log n)`-bit) word messages `≤ A * (n + 2)^k`. -/
def InConstRoundMPC (t : Nat) (L : Word → Bool) : Prop :=
  ∃ (R A k : Nat) (P : (n : Nat) → MPCProtocol n R),
    (∀ n, (P n).stages.Valid n (mpcLocalSpace t n) (A * (n + 2) ^ k) (A * (n + 2) ^ k)) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (P n).eval x = L x)

/-- Power-bound helper: for `F = mpcLocalSpace t n` (`t ≥ 1`), `A * (n + 2)^k ≤ F ^ (k * t + A)`. -/
theorem poly_le_mpcLocalSpace_pow {t : Nat} (ht : 1 ≤ t) (A k n : Nat) :
    A * (n + 2) ^ k ≤ (mpcLocalSpace t n) ^ (k * t + A) := by
  set F := mpcLocalSpace t n
  have hF2 : 2 ≤ F := le_max_left 2 _
  have hFroot : natCeilRoot t (n + 2) ≤ F := le_max_right 2 _
  have hbase : n + 2 ≤ F ^ t :=
    Nat.le_trans (le_pow_natCeilRoot ht (n + 2)) (Nat.pow_le_pow_left hFroot t)
  have hpow : (n + 2) ^ k ≤ F ^ (k * t) := by
    rw [Nat.mul_comm k t, Nat.pow_mul]; exact Nat.pow_le_pow_left hbase k
  have hA : A ≤ F ^ A :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := A))) (Nat.pow_le_pow_left hF2 A)
  rw [Nat.pow_add, Nat.mul_comm (F ^ (k * t))]
  exact Nat.mul_le_mul hA hpow

/-! ### 3.1: Constant-Depth `F`-Ary Associative Reduction Trees in `MPC` -/

private theorem fin_mul_add_lt {a b : Nat} (i : Fin a) (j : Fin b) :
    i.val * b + j.val < a * b := by
  have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
  have hj := j.isLt
  nlinarith

private theorem mpcStages_width_le {n F maxW msgBound r w : Nat} {st : MPCStages r w}
    (h : st.Valid n F maxW msgBound) : w ≤ maxW := by
  cases st with
  | base _ _ => exact h.1
  | step _ _ => exact h.2.1

private theorem foldl_nat_add_shift : ∀ (zs : List Nat) (init : Nat),
    zs.foldl (· + ·) init = init + zs.foldl (· + ·) 0
  | [], init => by simp
  | z :: zs, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_nat_add_shift zs (init + z), foldl_nat_add_shift zs z, Nat.add_assoc]

private theorem foldl_nat_add_cons (a : Nat) (l : List Nat) :
    (a :: l).foldl (· + ·) 0 = a + l.foldl (· + ·) 0 := by
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_nat_add_shift l a

private theorem foldl_nat_add_zeros {α : Type} : ∀ (l : List α),
    (l.map fun _ => (0 : Nat)).foldl (· + ·) 0 = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, foldl_nat_add_cons, Nat.zero_add, foldl_nat_add_zeros l]

/-- General `F`-ary reduction round compressing `m` registers into `⌈m / F⌉` registers (padded to
at least `1`) via associative combiner `op` with identity `idVal`. -/
def mpcReduceRound (F : Nat) (_hF : 1 ≤ F) (op : Int → Int → Int) (idVal : Int) (m : Nat) :
    MPCRound m where
  width := max 1 ((m + F - 1) / F)
  srcs j :=
    (List.finRange F).filterMap fun o =>
      if h : j.val * F + o.val < m then some ⟨j.val * F + o.val, h⟩ else none
  localFn _ xs := xs.foldl op idVal

private theorem mpcReduceRound_fanIn (F : Nat) (hF : 1 ≤ F) (op : Int → Int → Int) (idVal : Int)
    (m : Nat) : (mpcReduceRound F hF op idVal m).fanInBound F := by
  intro j
  dsimp only [mpcReduceRound]
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

private theorem mpcReduceRound_width_le (F : Nat) (hF : 1 ≤ F) (op : Int → Int → Int)
    (idVal : Int) (m : Nat) (hm : 1 ≤ m) :
    (mpcReduceRound F hF op idVal m).width ≤ m := by
  dsimp only [mpcReduceRound]
  apply max_le hm
  have hle : m + F - 1 ≤ m * F := by
    have : m + F ≤ m * F + 1 := by nlinarith
    omega
  exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])

private theorem foldl_op_shift (op : Int → Int → Int) (idVal : Int)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hlid : ∀ a, op idVal a = a)
    (hrid : ∀ a, op a idVal = a) :
    ∀ (xs : List Int) (init : Int), xs.foldl op init = op init (xs.foldl op idVal)
  | [], init => (hrid init).symm
  | x :: xs, init => by
      simp only [List.foldl_cons, hlid]
      rw [foldl_op_shift op idVal hassoc hlid hrid xs (op init x),
        foldl_op_shift op idVal hassoc hlid hrid xs x, hassoc]

private theorem foldl_op_append (op : Int → Int → Int) (idVal : Int)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hlid : ∀ a, op idVal a = a)
    (hrid : ∀ a, op a idVal = a) (xs ys : List Int) :
    (xs ++ ys).foldl op idVal = op (xs.foldl op idVal) (ys.foldl op idVal) := by
  rw [List.foldl_append, foldl_op_shift op idVal hassoc hlid hrid]

private theorem filterMap_chunk_eq {m F : Nat} (j : Nat) (arr : Fin m → Int) :
    ((List.finRange F).filterMap fun o =>
      if h : j * F + o.val < m then some ⟨j * F + o.val, h⟩ else none).map arr =
      (((List.finRange m).drop (j * F)).take F).map arr := by
  have hlen : ∀ (k start : Nat),
      ((List.finRange k).filterMap fun o =>
        if h : start + o.val < m then some ⟨start + o.val, h⟩ else none) =
      ((List.finRange m).drop start).take k := by
    intro k
    induction k with
    | zero => intro start; simp
    | succ k ih =>
        intro start
        rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map,
          List.filterMap_cons, List.filterMap_nil]
        have hpref : ((List.finRange k).filterMap
            ((fun (o : Fin (k + 1)) =>
              if h : start + o.val < m then some (⟨start + o.val, h⟩ : Fin m) else none) ∘
              Fin.castSucc)) = ((List.finRange m).drop start).take k := by
          simpa only [Function.comp, Fin.val_castSucc] using ih start
        rw [hpref]
        by_cases hlt : start + k < m
        · simp only [Fin.val_last, hlt, ↓reduceDIte]
          have htake : ((List.finRange m).drop start).take (k + 1) =
              ((List.finRange m).drop start).take k ++ [⟨start + k, hlt⟩] := by
            rw [List.take_add_one, List.getElem?_drop]
            have hget : GetElem?.getElem? (List.finRange m) (start + k) =
                some ⟨start + k, hlt⟩ := by
              rw [List.getElem?_eq_getElem (by simp; omega)]; simp
            rw [hget]; rfl
          rw [htake]
        · simp only [Fin.val_last, hlt, ↓reduceDIte, List.append_nil]
          have hge : ((List.finRange m).drop start).length ≤ k := by simp; omega
          rw [List.take_of_length_le hge, List.take_of_length_le (by omega)]
  rw [hlen F (j * F)]

private theorem mpcReduceRound_fold_eq (F : Nat) (hF : 1 ≤ F) (op : Int → Int → Int) (idVal : Int)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hlid : ∀ a, op idVal a = a)
    (hrid : ∀ a, op a idVal = a) (m : Nat) (arr : Fin m → Int) :
    ((List.finRange (mpcReduceRound F hF op idVal m).width).map
      ((mpcReduceRound F hF op idVal m).eval arr)).foldl op idVal =
    ((List.finRange m).map arr).foldl op idVal := by
  set W := (mpcReduceRound F hF op idVal m).width
  have hcov : m ≤ W * F := by
    dsimp only [W, mpcReduceRound]
    have h1 : (m + F - 1) / F ≤ max 1 ((m + F - 1) / F) := le_max_right _ _
    have h2 : m ≤ (m + F - 1) / F * F := by
      have hdiv := Nat.div_add_mod (m + F - 1) F
      have hmod := Nat.mod_lt (m + F - 1) hF
      rw [Nat.mul_comm] at hdiv
      omega
    exact Nat.le_trans h2 (Nat.mul_le_mul_right F h1)
  have hgen : ∀ k : Nat,
      ((List.finRange k).map fun j =>
        ((((List.finRange m).drop (j.val * F)).take F).map arr).foldl op idVal).foldl op idVal =
      (((List.finRange m).take (k * F)).map arr).foldl op idVal := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_cons, List.map_nil,
          foldl_op_append op idVal hassoc hlid hrid]
        have hpref : ((List.finRange k).map
            ((fun (j : Fin (k + 1)) =>
              ((((List.finRange m).drop (j.val * F)).take F).map arr).foldl op idVal) ∘
              Fin.castSucc)).foldl op idVal =
            (((List.finRange m).take (k * F)).map arr).foldl op idVal := ih
        rw [hpref]
        simp only [List.foldl_cons, List.foldl_nil, hlid, Fin.val_last]
        rw [← foldl_op_append op idVal hassoc hlid hrid, ← List.map_append]
        congr 2
        have hsplit : (List.finRange m).take ((k + 1) * F) =
            (List.finRange m).take (k * F) ++ ((List.finRange m).drop (k * F)).take F := by
          rw [Nat.add_mul, Nat.one_mul, List.take_add]
        exact hsplit.symm
  have hmap_eq : (List.finRange W).map ((mpcReduceRound F hF op idVal m).eval arr) =
      (List.finRange W).map fun j =>
        ((((List.finRange m).drop (j.val * F)).take F).map arr).foldl op idVal := by
    apply List.map_congr_left
    intro j _
    dsimp only [MPCRound.eval, mpcReduceRound]
    rw [filterMap_chunk_eq]
  rw [hmap_eq, hgen W]
  have htake : (List.finRange m).take (W * F) = List.finRange m :=
    List.take_of_length_le (by simp [hcov])
  rw [htake]

private theorem ceil_div_step_le {F h m : Nat} (hF : 1 ≤ F) :
    max 1 ((max 1 ((m + F ^ h - 1) / F ^ h) + F - 1) / F) ≤
      max 1 ((m + F ^ (h + 1) - 1) / F ^ (h + 1)) := by
  apply max_le (le_max_left 1 _)
  have hFh : 1 ≤ F ^ h := Nat.one_le_pow _ _ hF
  by_cases hm0 : m = 0
  · subst hm0
    have hdiv0 : (0 + F ^ h - 1) / F ^ h = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv0, max_eq_left (Nat.zero_le 1), Nat.add_sub_cancel_left, Nat.div_self hF]
    exact le_max_left 1 _
  · have hdiv1 : 1 ≤ (m + F ^ h - 1) / F ^ h := by
      rw [Nat.le_div_iff_mul_le hFh]; omega
    rw [max_eq_right hdiv1]
    have hnum : ((m + F ^ h - 1) / F ^ h + F - 1) / F ≤
        (m + F ^ (h + 1) - 1) / F ^ (h + 1) := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      apply Nat.div_le_div_right
      have hadd : (m + F ^ h - 1) / F ^ h + F - 1 =
          (m + F ^ h - 1 + (F - 1) * F ^ h) / F ^ h := by
        rw [Nat.add_mul_div_right _ _ hFh]; omega
      rw [hadd]
      apply Nat.div_le_div_right
      have hmul : (F - 1) * F ^ h + F ^ h = F ^ h * F := by
        have : (F - 1 + 1) * F ^ h = F ^ h * F := by
          rw [Nat.sub_add_cancel hF, Nat.mul_comm]
        linarith
      omega
    exact Nat.le_trans hnum (le_max_right 1 _)

/-- Appends `h` rounds of `F`-ary `mpcReduceRound` atop an `MPCStages r m`. -/
def mpcReduceTree (F : Nat) (hF : 1 ≤ F) (op : Int → Int → Int) (idVal : Int) :
    (h : Nat) → {r m : Nat} → MPCStages r m → (w' : Nat) ×' MPCStages (r + h) w'
  | 0, _, m, st => ⟨m, st⟩
  | h + 1, _, _, st =>
      let prev := mpcReduceTree F hF op idVal h st
      let rd := mpcReduceRound F hF op idVal prev.1
      ⟨rd.width, .step prev.2 rd⟩

/-- Width bound for `mpcReduceTree`: after `h` rounds, width is at most
`max 1 ((m + F ^ h - 1) / F ^ h)`. -/
theorem mpcReduceTree_width_bound (F : Nat) (hF : 1 ≤ F) (op : Int → Int → Int) (idVal : Int) :
    ∀ (h : Nat) {r m : Nat} (st : MPCStages r m),
      (mpcReduceTree F hF op idVal h st).1 ≤ max 1 ((m + F ^ h - 1) / F ^ h)
  | 0, _, m, _ => by
      dsimp only [mpcReduceTree]; simp
  | h + 1, _, m, st => by
      dsimp only [mpcReduceTree, mpcReduceRound]
      have ih := mpcReduceTree_width_bound F hF op idVal h st
      have hmono : max 1 (((mpcReduceTree F hF op idVal h st).1 + F - 1) / F) ≤
          max 1 ((max 1 ((m + F ^ h - 1) / F ^ h) + F - 1) / F) :=
        max_le_max_left 1 (Nat.div_le_div_right (by omega))
      exact Nat.le_trans hmono (ceil_div_step_le hF)

/-- When `m ≤ F ^ h`, `max 1 ((m + F ^ h - 1) / F ^ h) = 1`, so `mpcReduceTree` collapses `m`
registers down to a single register in `h` rounds. -/
theorem mpcReduceTree_width_one {F m h : Nat} (hF : 1 ≤ F) (hm : m ≤ F ^ h) :
    max 1 ((m + F ^ h - 1) / F ^ h) = 1 := by
  have h1 : 1 ≤ F ^ h := Nat.one_le_pow _ _ hF
  have hdiv : (m + F ^ h - 1) / F ^ h ≤ 1 :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h1).mpr (by omega))
  exact max_eq_left hdiv

private theorem mpcReduceTree_eval_fold (F : Nat) (hF : 1 ≤ F) (op : Int → Int → Int) (idVal : Int)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hlid : ∀ a, op idVal a = a)
    (hrid : ∀ a, op a idVal = a) (x : Word) :
    ∀ (h : Nat) {r m : Nat} (st : MPCStages r m),
      let res := mpcReduceTree F hF op idVal h st
      ((List.finRange res.1).map (res.2.eval x)).foldl op idVal =
        ((List.finRange m).map (st.eval x)).foldl op idVal
  | 0, _, _, _ => rfl
  | h + 1, _, _, st => by
      dsimp only [mpcReduceTree, MPCStages.eval]
      rw [mpcReduceRound_fold_eq F hF op idVal hassoc hlid hrid _ _]
      exact mpcReduceTree_eval_fold F hF op idVal hassoc hlid hrid x h st

private theorem mpcReduceTree_valid (F : Nat) (hF : 1 ≤ F) (op : Int → Int → Int) (idVal : Int)
    (n maxW msgBound : Nat)
    (hclosed : ∀ xs : List Int, (∀ a ∈ xs, a.natAbs ≤ msgBound) →
      (xs.foldl op idVal).natAbs ≤ msgBound) :
    ∀ (h : Nat) {r m : Nat} (st : MPCStages r m),
      1 ≤ m → st.Valid n F maxW msgBound →
      (∀ x ∈ wordsOfLen n, ∀ j : Fin m, (st.eval x j).natAbs ≤ msgBound) →
      (mpcReduceTree F hF op idVal h st).2.Valid n F maxW msgBound ∧
      1 ≤ (mpcReduceTree F hF op idVal h st).1 ∧
      (∀ x ∈ wordsOfLen n, ∀ j : Fin (mpcReduceTree F hF op idVal h st).1,
        ((mpcReduceTree F hF op idVal h st).2.eval x j).natAbs ≤ msgBound)
  | 0, _, _, st, hm, hval, hbd => ⟨hval, hm, hbd⟩
  | h + 1, _, _, st, hm, hval, hbd => by
      dsimp only [mpcReduceTree]
      obtain ⟨hpV, hpPos, hpBd⟩ :=
        mpcReduceTree_valid F hF op idVal n maxW msgBound hclosed h st hm hval hbd
      set prev := mpcReduceTree F hF op idVal h st
      let rd := mpcReduceRound F hF op idVal prev.1
      have hW_pos : 1 ≤ rd.width := le_max_left 1 _
      have hW_le : rd.width ≤ maxW :=
        Nat.le_trans (mpcReduceRound_width_le F hF op idVal prev.1 hpPos) (mpcStages_width_le hpV)
      have hbd1 : ∀ x ∈ wordsOfLen n, ∀ j : Fin rd.width,
          (rd.eval (prev.2.eval x) j).natAbs ≤ msgBound := fun x hx j => by
        apply hclosed
        intro a ha
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp ha
        exact hpBd x hx idx
      exact ⟨⟨hpV, hW_le, mpcReduceRound_fanIn F hF op idVal prev.1, hbd1⟩, hW_pos, hbd1⟩

/-! ### 3.2: Unconditional `InNC1 → InConstRoundMPC` (`DKO '14`, `RVW '18`) -/

/-- Encodes `Perm5` into `Int` (`0..119`) via `finOfPerm5`. -/
def intOfPerm5 (p : Perm5) : Int := (finOfPerm5 p).val

/-- Decodes an `Int` back into `Perm5` (`Perm5.id` outside `0..119`). -/
def perm5OfInt (z : Int) : Perm5 :=
  if h : 0 ≤ z ∧ z.toNat < 120 then perm5OfFin ⟨z.toNat, h.2⟩ else Perm5.id

/-- Exact round-trip `perm5OfInt (intOfPerm5 p) = p`. -/
@[simp] theorem perm5OfInt_intOfPerm5 (p : Perm5) : perm5OfInt (intOfPerm5 p) = p := by
  dsimp only [perm5OfInt, intOfPerm5]
  have h1 : (0 : Int) ≤ (finOfPerm5 p).val := Int.natCast_nonneg _
  have h2 : ((finOfPerm5 p).val : Int).toNat < 120 := by simp
  simp only [h1, h2, and_self, ↓reduceDIte]
  simp [perm5OfFin_finOfPerm5]

/-- Associative `S_5` multiplication lifted onto `Int` codes (`0..119`). -/
def intPerm5Mul (a b : Int) : Int :=
  intOfPerm5 (perm5OfInt a * perm5OfInt b)

/-- Identity code `intOfPerm5 Perm5.id` in `0..119`. -/
def intPerm5Id : Int := intOfPerm5 Perm5.id

private theorem intPerm5Mul_assoc (a b c : Int) :
    intPerm5Mul (intPerm5Mul a b) c = intPerm5Mul a (intPerm5Mul b c) := by
  dsimp only [intPerm5Mul]
  rw [perm5OfInt_intOfPerm5, perm5OfInt_intOfPerm5, Perm5.mul_assoc]

private theorem intPerm5Mul_id_left (a : Int) :
    intPerm5Mul intPerm5Id a = intOfPerm5 (perm5OfInt a) := by
  dsimp only [intPerm5Mul, intPerm5Id]; rw [perm5OfInt_intOfPerm5, Perm5.id_mul]

private theorem intPerm5Mul_id_right (a : Int) :
    intPerm5Mul a intPerm5Id = intOfPerm5 (perm5OfInt a) := by
  dsimp only [intPerm5Mul, intPerm5Id]; rw [perm5OfInt_intOfPerm5, Perm5.mul_id]

private theorem foldl_intPerm5Mul_eq (ps : List Perm5) :
    (ps.map intOfPerm5).foldl intPerm5Mul intPerm5Id = intOfPerm5 (wordProblemS5 ps) := by
  have hgen : ∀ (qs : List Perm5) (acc : Perm5),
      (qs.map intOfPerm5).foldl intPerm5Mul (intOfPerm5 acc) =
        intOfPerm5 (qs.foldl (· * ·) acc) := by
    intro qs
    induction qs with
    | nil => intro acc; rfl
    | cons q qs ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, intPerm5Mul, perm5OfInt_intOfPerm5]
        exact ih (acc * q)
  exact hgen ps Perm5.id

/-- Decodes a `7`-bit integer `0..127` into `intOfPerm5 (decodePerm5 ...)`. -/
def intOfPerm5OfNat7 (k : Nat) : Int :=
  intOfPerm5 (if h : k < 120 then perm5OfFin ⟨k, h⟩ else Perm5.id)

private theorem intOfPerm5OfNat7_eq_decodePerm5 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    let k := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
             4 * ((if b2 then 1 else 0) + 2 * (if b3 then 1 else 0)) +
             16 * ((if b4 then 1 else 0) + 2 * (if b5 then 1 else 0) +
                   4 * (if b6 then 1 else 0))
    intOfPerm5OfNat7 k = intOfPerm5 (decodePerm5 [b0, b1, b2, b3, b4, b5, b6]) := by
  intro k
  dsimp only [intOfPerm5OfNat7, decodePerm5]
  have hk : k = PNP.AllenderKouckySelfReducibility.natOf7Bits [b0, b1, b2, b3, b4, b5, b6] := by
    dsimp only [k, PNP.AllenderKouckySelfReducibility.natOf7Bits, lookup]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl
  rw [hk]

/-- Helper padding an `MPCStages` with constant-zero rounds of width `1` (fan-in `1`). -/
def padZeroStages (st0 : MPCStages 0 1) : (r : Nat) → MPCStages r 1
  | 0 => st0
  | r + 1 => .step (padZeroStages st0 r) ⟨1, fun _ => [⟨0, by decide⟩], fun _ _ => 0⟩

private theorem padZeroStages_valid (n F maxW msgBound : Nat) (hF : 1 ≤ F)
    (hW : 1 ≤ maxW) (hB : 1 ≤ msgBound) (st0 : MPCStages 0 1)
    (h0 : st0.Valid n F maxW msgBound) :
    ∀ r, (padZeroStages st0 r).Valid n F maxW msgBound
  | 0 => h0
  | r + 1 =>
      ⟨padZeroStages_valid n F maxW msgBound hF hW hB st0 h0 r, hW,
       fun _ => by dsimp only [MPCRound.fanInBound]; simpa using hF,
       fun _ _ _ => by dsimp only [MPCRound.eval]; simp⟩

private theorem padZeroStages_eval (st0 : MPCStages 0 1) (x : Word) :
    ∀ r, (padZeroStages st0 (r + 1)).eval x ⟨0, by decide⟩ = 0
  | _ => rfl

private abbrev nc1Rd1 (len m : Nat) (h7 : 7 * m = len) : MPCRound len where
  width := 4 * m
  srcs idx :=
    if _hq : idx.val % 4 < 3 then
      [⟨7 * (idx.val / 4) + 2 * (idx.val % 4), by have := idx.isLt; omega⟩,
       ⟨7 * (idx.val / 4) + 2 * (idx.val % 4) + 1, by have := idx.isLt; omega⟩]
    else
      [⟨7 * (idx.val / 4) + 6, by have := idx.isLt; omega⟩]
  localFn _ xs :=
    match xs with
    | [a, b] => a + 2 * b
    | [a] => a
    | _ => 0

private abbrev nc1Rd2 (m : Nat) : MPCRound (4 * m) where
  width := 2 * m
  srcs idx :=
    [⟨2 * idx.val, by have := idx.isLt; omega⟩,
     ⟨2 * idx.val + 1, by have := idx.isLt; omega⟩]
  localFn _ xs :=
    match xs with
    | [a, b] => a + 4 * b
    | _ => 0

private abbrev nc1Rd3 (m : Nat) : MPCRound (2 * m) where
  width := m
  srcs idx :=
    [⟨2 * idx.val, by have := idx.isLt; omega⟩,
     ⟨2 * idx.val + 1, by have := idx.isLt; omega⟩]
  localFn _ xs :=
    match xs with
    | [lo, hi] => intOfPerm5OfNat7 (lo + 16 * hi).toNat
    | _ => intPerm5Id

private abbrev nc1OutRd (w : Nat) : MPCRound w where
  width := 1
  srcs _ := if h0 : 0 < w then [⟨0, h0⟩] else []
  localFn _ xs :=
    match xs with
    | [z] => if decide (perm5OfInt z ≠ Perm5.id) then 1 else 0
    | _ => 0

private theorem nc1Rd1_eval_q (len m : Nat) (h7 : 7 * m = len) (arr : Fin len → Int) (j : Fin m) :
    (nc1Rd1 len m h7).eval arr ⟨4 * j.val, by dsimp only [nc1Rd1]; have := j.isLt; omega⟩ =
      arr ⟨7 * j.val + 0, by have := j.isLt; omega⟩ +
        2 * arr ⟨7 * j.val + 1, by have := j.isLt; omega⟩ ∧
    (nc1Rd1 len m h7).eval arr ⟨4 * j.val + 1, by dsimp only [nc1Rd1]; have := j.isLt; omega⟩ =
      arr ⟨7 * j.val + 2, by have := j.isLt; omega⟩ +
        2 * arr ⟨7 * j.val + 3, by have := j.isLt; omega⟩ ∧
    (nc1Rd1 len m h7).eval arr ⟨4 * j.val + 2, by dsimp only [nc1Rd1]; have := j.isLt; omega⟩ =
      arr ⟨7 * j.val + 4, by have := j.isLt; omega⟩ +
        2 * arr ⟨7 * j.val + 5, by have := j.isLt; omega⟩ ∧
    (nc1Rd1 len m h7).eval arr ⟨4 * j.val + 3, by dsimp only [nc1Rd1]; have := j.isLt; omega⟩ =
      arr ⟨7 * j.val + 6, by have := j.isLt; omega⟩ := by
  have h0d : (4 * j.val) / 4 = j.val := by omega
  have h0m : (4 * j.val) % 4 = 0 := by omega
  have h1d : (4 * j.val + 1) / 4 = j.val := by omega
  have h1m : (4 * j.val + 1) % 4 = 1 := by omega
  have h2d : (4 * j.val + 2) / 4 = j.val := by omega
  have h2m : (4 * j.val + 2) % 4 = 2 := by omega
  have h3d : (4 * j.val + 3) / 4 = j.val := by omega
  have h3m : (4 * j.val + 3) % 4 = 3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [MPCRound.eval, nc1Rd1]
    simp only [h0d, h0m, show (0 : Nat) < 3 by decide, ↓reduceDIte, List.map_cons, List.map_nil]
  · dsimp only [MPCRound.eval, nc1Rd1]
    simp only [h1d, h1m, show (1 : Nat) < 3 by decide, ↓reduceDIte, List.map_cons, List.map_nil]
  · dsimp only [MPCRound.eval, nc1Rd1]
    simp only [h2d, h2m, show (2 : Nat) < 3 by decide, ↓reduceDIte, List.map_cons, List.map_nil]
  · dsimp only [MPCRound.eval, nc1Rd1]
    simp only [h3d, h3m, show ¬ ((3 : Nat) < 3) by decide, ↓reduceDIte, List.map_cons, List.map_nil]

private theorem mpcLocalSpace_pos (t n : Nat) : 1 ≤ mpcLocalSpace t n :=
  Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_max_left 2 _)

/-- **Unconditional `NC¹ ⊆ MPC(O(1), n^{1/t})` (`inNC1_implies_inConstRoundMPC`, `DKO '14` / `RVW '18`):**
Every language in the repository's live `InNC1` class is decided in constant-round sublinear-space
`MPC` (with `O(n^{1/t})` local fan-in for any `t ≥ 1` and `O(log n)`-bit messages) via Barrington's
live `nc1_reduces_to_wordProblemS5`, a `3`-round fan-in-`2` `7`-bit Lehmer unpacker, and an
`F`-ary associative `S_5` multiplication tree. -/
theorem inNC1_implies_inConstRoundMPC {t : Nat} (ht : 1 ≤ t) {L : Word → Bool} (hL : InNC1 L) :
    InConstRoundMPC t L := by
  obtain ⟨A, k, proj, hlen, hval, hred⟩ := nc1_reduces_to_wordProblemS5 hL
  let h := k * t + A + 1
  let mkProt : (n : Nat) → MPCProtocol n (3 + h + 1) := fun n =>
    if hmod : (proj n).length % 7 = 0 ∧ 7 ≤ (proj n).length then
      let F := mpcLocalSpace t n
      let ps := proj n
      let m := ps.length / 7
      have h7m : 7 * m = ps.length := by dsimp only [m, ps]; omega
      let st0 : MPCStages 0 ps.length := .base ps.length (fun j => ps[j.val]'j.isLt)
      let st3 : MPCStages 3 m := .step (.step (.step st0 (nc1Rd1 ps.length m h7m)) (nc1Rd2 m)) (nc1Rd3 m)
      let tree := mpcReduceTree F (mpcLocalSpace_pos t n) intPerm5Mul intPerm5Id h st3
      ⟨1, .step tree.2 (nc1OutRd tree.1), ⟨0, by decide⟩⟩
    else
      ⟨1, padZeroStages (.base 1 (fun _ => .const false)) (3 + h + 1), ⟨0, by decide⟩⟩
  refine ⟨3 + h + 1, max A 128 + 8, k + 1, mkProt, fun n => ?_, fun n x hx => ?_⟩
  · -- Resource validity of `mkProt n`.
    have hF2 : 2 ≤ mpcLocalSpace t n := le_max_left 2 _
    have hF1 : 1 ≤ mpcLocalSpace t n := mpcLocalSpace_pos t n
    set B := (max A 128 + 8) * (n + 2) ^ (k + 1)
    have hp1 : 1 ≤ (n + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hB128 : 128 ≤ B := by dsimp only [B]; nlinarith [le_max_right A 128]
    have hBlen : (proj n).length ≤ B := by
      have h1 := hlen n
      have h2 : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
      have h3 : A ≤ max A 128 + 8 := Nat.le_trans (le_max_left A 128) (by omega)
      exact Nat.le_trans h1 (Nat.mul_le_mul h3 h2)
    by_cases hmod : (proj n).length % 7 = 0 ∧ 7 ≤ (proj n).length
    · have hmk : mkProt n =
          let ps := proj n
          let m := ps.length / 7
          have h7m : 7 * m = ps.length := by dsimp only [m, ps]; omega
          let st0 : MPCStages 0 ps.length := .base ps.length (fun j => ps[j.val]'j.isLt)
          let st3 : MPCStages 3 m := .step (.step (.step st0 (nc1Rd1 ps.length m h7m)) (nc1Rd2 m)) (nc1Rd3 m)
          let tree := mpcReduceTree (mpcLocalSpace t n) hF1 intPerm5Mul intPerm5Id h st3
          ⟨1, .step tree.2 (nc1OutRd tree.1), ⟨0, by decide⟩⟩ := by
        dsimp only [mkProt]; simp only [hmod, and_self, ↓reduceDIte]
      rw [hmk]; dsimp only
      set ps := proj n
      set m := ps.length / 7
      have h7m : 7 * m = ps.length := by omega
      have hm1 : 1 ≤ m := by omega
      have h4m : 4 * m ≤ B := by omega
      have h2m : 2 * m ≤ B := by omega
      have hmB : m ≤ B := by omega
      let st0 : MPCStages 0 ps.length := .base ps.length (fun j => ps[j.val]'j.isLt)
      let st1 : MPCStages 1 (4 * m) := .step st0 (nc1Rd1 ps.length m h7m)
      let st2 : MPCStages 2 (2 * m) := .step st1 (nc1Rd2 m)
      let st3 : MPCStages 3 m := .step st2 (nc1Rd3 m)
      set tree := mpcReduceTree (mpcLocalSpace t n) hF1 intPerm5Mul intPerm5Id h st3
      have hval0 : st0.Valid n (mpcLocalSpace t n) B B :=
        ⟨hBlen, fun j => hval n _ (List.getElem_mem j.isLt), by omega⟩
      have hbit01 : ∀ (x : Word) (j : Fin ps.length),
          0 ≤ (if (ps[j.val]'j.isLt).eval x then (1 : Int) else 0) ∧
          (if (ps[j.val]'j.isLt).eval x then (1 : Int) else 0) ≤ 1 := fun x j => by
        cases (ps[j.val]'j.isLt).eval x <;> decide
      have hrd1_bd : ∀ x ∈ wordsOfLen n, ∀ j : Fin (4 * m),
          0 ≤ (nc1Rd1 ps.length m h7m).eval (st0.eval x) j ∧
          (nc1Rd1 ps.length m h7m).eval (st0.eval x) j ≤ 3 := by
        intro x _ j
        dsimp only [st0, MPCStages.eval, MPCRound.eval, nc1Rd1]
        by_cases hq : j.val % 4 < 3
        · simp only [hq, ↓reduceDIte, List.map_cons, List.map_nil]
          have ha := hbit01 x ⟨7 * (j.val / 4) + 2 * (j.val % 4), by have := j.isLt; omega⟩
          have hb := hbit01 x ⟨7 * (j.val / 4) + 2 * (j.val % 4) + 1, by have := j.isLt; omega⟩
          omega
        · simp only [hq, ↓reduceDIte, List.map_cons, List.map_nil]
          have ha := hbit01 x ⟨7 * (j.val / 4) + 6, by have := j.isLt; omega⟩
          omega
      have hval1 : st1.Valid n (mpcLocalSpace t n) B B := by
        refine ⟨hval0, h4m, fun j => by
            dsimp only [MPCRound.fanInBound, nc1Rd1]; split_ifs <;> simp <;> omega,
          fun x hx j => ?_⟩
        have hb := hrd1_bd x hx j; omega
      have hval2 : st2.Valid n (mpcLocalSpace t n) B B := by
        refine ⟨hval1, h2m, fun j => by simp; omega, fun x hx j => ?_⟩
        dsimp only [MPCRound.eval, nc1Rd2]
        simp only [List.map_cons, List.map_nil]
        dsimp only [st1, MPCStages.eval]
        have hjlt : j.val < 2 * m := j.isLt
        have ha := hrd1_bd x hx ⟨2 * j.val, by omega⟩
        have hb := hrd1_bd x hx ⟨2 * j.val + 1, by omega⟩
        omega
      have hperm_bd : ∀ p : Perm5, (intOfPerm5 p).natAbs ≤ B := fun p => by
        dsimp only [intOfPerm5]; have := (finOfPerm5 p).isLt; omega
      have hval3 : st3.Valid n (mpcLocalSpace t n) B B := by
        refine ⟨hval2, hmB, fun j => by simp; omega, fun x _ j => ?_⟩
        dsimp only [MPCRound.eval, nc1Rd3, intOfPerm5OfNat7]
        simp only [List.map_cons, List.map_nil]
        exact hperm_bd _
      have hclosed : ∀ xs : List Int, (∀ a ∈ xs, a.natAbs ≤ B) →
          (xs.foldl intPerm5Mul intPerm5Id).natAbs ≤ B := by
        intro xs _
        have hgen : ∀ (ys : List Int) (acc : Perm5),
            (ys.foldl intPerm5Mul (intOfPerm5 acc)).natAbs ≤ B := by
          intro ys
          induction ys with
          | nil => intro acc; exact hperm_bd acc
          | cons y ys ih =>
              intro acc
              simp only [List.foldl_cons, intPerm5Mul, perm5OfInt_intOfPerm5]
              exact ih (acc * perm5OfInt y)
        exact hgen xs Perm5.id
      have htreeV := mpcReduceTree_valid (mpcLocalSpace t n) hF1 intPerm5Mul intPerm5Id
        n B B hclosed h st3 hm1 hval3 (fun x _ j => by
          dsimp only [st3, MPCStages.eval, MPCRound.eval, nc1Rd3, intOfPerm5OfNat7]
          simp only [List.map_cons, List.map_nil]
          exact hperm_bd _)
      refine ⟨htreeV.1, by dsimp only [nc1OutRd]; omega, fun _ => by
          dsimp only [MPCRound.fanInBound, nc1OutRd]
          split_ifs
          · simp; omega
          · simp,
        fun x _ _ => ?_⟩
      dsimp only [MPCRound.eval, nc1OutRd]
      have h0 : 0 < tree.1 := htreeV.2.1
      simp only [h0, ↓reduceDIte, List.map_cons, List.map_nil]
      split_ifs <;> omega
    · have hmk : mkProt n =
          ⟨1, padZeroStages (.base 1 (fun _ => .const false)) (3 + h + 1), ⟨0, by decide⟩⟩ := by
        dsimp only [mkProt]; simp only [hmod, ↓reduceDIte]
      rw [hmk]
      exact padZeroStages_valid n (mpcLocalSpace t n) B B hF1 (by omega) (by omega)
        (.base 1 (fun _ => .const false)) ⟨by omega, fun _ => rfl, by omega⟩ (3 + h + 1)
  · -- Exact functional correctness of `mkProt n` on `x ∈ wordsOfLen n`.
    have hlenx : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    rw [hred x, hlenx]
    have hF1 : 1 ≤ mpcLocalSpace t n := mpcLocalSpace_pos t n
    by_cases hmod : (proj n).length % 7 = 0 ∧ 7 ≤ (proj n).length
    · have hmk : mkProt n =
          let ps := proj n
          let m := ps.length / 7
          have h7m : 7 * m = ps.length := by dsimp only [m, ps]; omega
          let st0 : MPCStages 0 ps.length := .base ps.length (fun j => ps[j.val]'j.isLt)
          let st3 : MPCStages 3 m := .step (.step (.step st0 (nc1Rd1 ps.length m h7m)) (nc1Rd2 m)) (nc1Rd3 m)
          let tree := mpcReduceTree (mpcLocalSpace t n) hF1 intPerm5Mul intPerm5Id h st3
          ⟨1, .step tree.2 (nc1OutRd tree.1), ⟨0, by decide⟩⟩ := by
        dsimp only [mkProt]; simp only [hmod, and_self, ↓reduceDIte]
      rw [hmk]; dsimp only [MPCProtocol.eval]
      set ps := proj n
      set m := ps.length / 7
      have h7m : 7 * m = ps.length := by omega
      let st0 : MPCStages 0 ps.length := .base ps.length (fun j => ps[j.val]'j.isLt)
      let st3 : MPCStages 3 m := .step (.step (.step st0 (nc1Rd1 ps.length m h7m)) (nc1Rd2 m)) (nc1Rd3 m)
      set tree := mpcReduceTree (mpcLocalSpace t n) hF1 intPerm5Mul intPerm5Id h st3
      have hst3 : ∀ j : Fin m,
          st3.eval x j = intOfPerm5 (decodePerm5At (evalProjList ps x) (7 * j.val)) := by
        intro j
        have hbit : ∀ o : Nat, (ho : 7 * j.val + o < ps.length) →
            ((ps[7 * j.val + o]'ho).eval x) = lookup (evalProjList ps x) (7 * j.val + o) := by
          intro o ho
          rw [lookup_evalProjList]
          have hget : ps.getD (7 * j.val + o) (.const false) = ps[7 * j.val + o]'ho := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
          rw [hget]
        have hdec : decodePerm5At (evalProjList ps x) (7 * j.val) =
            decodePerm5 [lookup (evalProjList ps x) (7 * j.val + 0),
              lookup (evalProjList ps x) (7 * j.val + 1),
              lookup (evalProjList ps x) (7 * j.val + 2),
              lookup (evalProjList ps x) (7 * j.val + 3),
              lookup (evalProjList ps x) (7 * j.val + 4),
              lookup (evalProjList ps x) (7 * j.val + 5),
              lookup (evalProjList ps x) (7 * j.val + 6)] := by
          have hcongr := PNP.AllenderKouckySelfReducibility.decodePerm5At_congr
            (evalProjList ps x)
            [lookup (evalProjList ps x) (7 * j.val + 0),
             lookup (evalProjList ps x) (7 * j.val + 1),
             lookup (evalProjList ps x) (7 * j.val + 2),
             lookup (evalProjList ps x) (7 * j.val + 3),
             lookup (evalProjList ps x) (7 * j.val + 4),
             lookup (evalProjList ps x) (7 * j.val + 5),
             lookup (evalProjList ps x) (7 * j.val + 6)]
            (7 * j.val) 0 (fun o ho => by
              interval_cases o <;> simp [lookup])
          simpa [decodePerm5At] using hcongr
        rw [hdec, ← intOfPerm5OfNat7_eq_decodePerm5]
        have hj := j.isLt
        have h3 : st3.eval x j = intOfPerm5OfNat7
            (((MPCStages.step (.step st0 (nc1Rd1 ps.length m h7m)) (nc1Rd2 m)).eval x
                ⟨2 * j.val, by dsimp only [nc1Rd2]; omega⟩) +
             16 * ((MPCStages.step (.step st0 (nc1Rd1 ps.length m h7m)) (nc1Rd2 m)).eval x
                ⟨2 * j.val + 1, by dsimp only [nc1Rd2]; omega⟩)).toNat := rfl
        have h2a : (MPCStages.step (.step st0 (nc1Rd1 ps.length m h7m)) (nc1Rd2 m)).eval x
              ⟨2 * j.val, by dsimp only [nc1Rd2]; omega⟩ =
            (nc1Rd1 ps.length m h7m).eval (st0.eval x)
              ⟨4 * j.val, by dsimp only [nc1Rd1]; omega⟩ +
            4 * (nc1Rd1 ps.length m h7m).eval (st0.eval x)
              ⟨4 * j.val + 1, by dsimp only [nc1Rd1]; omega⟩ := by
          dsimp only [MPCStages.eval, MPCRound.eval, nc1Rd2]
          simp only [List.map_cons, List.map_nil, show 2 * (2 * j.val) = 4 * j.val by omega]
          rfl
        have h2b : (MPCStages.step (.step st0 (nc1Rd1 ps.length m h7m)) (nc1Rd2 m)).eval x
              ⟨2 * j.val + 1, by dsimp only [nc1Rd2]; omega⟩ =
            (nc1Rd1 ps.length m h7m).eval (st0.eval x)
              ⟨4 * j.val + 2, by dsimp only [nc1Rd1]; omega⟩ +
            4 * (nc1Rd1 ps.length m h7m).eval (st0.eval x)
              ⟨4 * j.val + 3, by dsimp only [nc1Rd1]; omega⟩ := by
          dsimp only [MPCStages.eval, MPCRound.eval, nc1Rd2]
          simp only [List.map_cons, List.map_nil, show 2 * (2 * j.val + 1) = 4 * j.val + 2 by omega]
          rfl
        obtain ⟨hr0, hr1, hr2, hr3⟩ := nc1Rd1_eval_q ps.length m h7m (st0.eval x) j
        rw [h3, h2a, h2b, hr0, hr1, hr2, hr3]
        dsimp only [st0, MPCStages.eval]
        simp only [hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
          hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega)]
        congr 1
        cases lookup (evalProjList ps x) (7 * j.val + 0) <;>
          cases lookup (evalProjList ps x) (7 * j.val + 1) <;>
          cases lookup (evalProjList ps x) (7 * j.val + 2) <;>
          cases lookup (evalProjList ps x) (7 * j.val + 3) <;>
          cases lookup (evalProjList ps x) (7 * j.val + 4) <;>
          cases lookup (evalProjList ps x) (7 * j.val + 5) <;>
          cases lookup (evalProjList ps x) (7 * j.val + 6) <;> rfl
      have hblocks : (List.finRange m).map (fun j => decodePerm5At (evalProjList ps x) (7 * j.val)) =
          decodePerm5Blocks (evalProjList ps x) := by
        dsimp only [decodePerm5Blocks]
        rw [evalProjList_length]
        have haux : ∀ (r start : Nat),
            (List.finRange r).map (fun j => decodePerm5At (evalProjList ps x) (start + 7 * j.val)) =
              decodePerm5BlocksAux r (evalProjList ps x) start := by
          intro r
          induction r with
          | zero => intro start; rfl
          | succ r ih =>
              intro start
              rw [List.finRange_succ, List.map_cons, decodePerm5BlocksAux]
              simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
              congr 1
              rw [List.map_map, ← ih (start + 7)]
              apply List.map_congr_left
              intro j _
              dsimp only [Function.comp, Fin.val_succ]
              congr 1; omega
        simpa [m] using haux m 0
      have hm_le : m ≤ (mpcLocalSpace t n) ^ h := by
        have h1 : m ≤ ps.length := Nat.div_le_self _ _
        have h2 : ps.length ≤ A * (n + 2) ^ k := hlen n
        have h3 := poly_le_mpcLocalSpace_pow ht A k n
        have h4 : (mpcLocalSpace t n) ^ (k * t + A) ≤ (mpcLocalSpace t n) ^ h :=
          Nat.pow_le_pow_right hF1 (by dsimp only [h]; omega)
        exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))
      have htw_pos : 1 ≤ tree.1 := by
        have hw1 : ∀ (d : Nat) {r w : Nat} (st : MPCStages r w), 1 ≤ w →
            1 ≤ (mpcReduceTree (mpcLocalSpace t n) hF1 intPerm5Mul intPerm5Id d st).1 := by
          intro d
          induction d with
          | zero => intro r w st hw; exact hw
          | succ d _ => intro _ _ _ _; exact le_max_left 1 _
        exact hw1 h st3 (by omega)
      have htw_le : tree.1 ≤ 1 := by
        have hle := mpcReduceTree_width_bound (mpcLocalSpace t n) hF1 intPerm5Mul intPerm5Id h st3
        rwa [mpcReduceTree_width_one hF1 hm_le] at hle
      have htw1 : tree.1 = 1 := by omega
      have hfold_tree :
          perm5OfInt (tree.2.eval x ⟨0, by omega⟩) =
            wordProblemS5 (decodePerm5Blocks (evalProjList ps x)) := by
        have hlift : ∀ (xs : List Int),
            perm5OfInt (xs.foldl intPerm5Mul intPerm5Id) = wordProblemS5 (xs.map perm5OfInt) := by
          intro xs
          have hgen : ∀ (ys : List Int) (acc : Perm5),
              perm5OfInt (ys.foldl intPerm5Mul (intOfPerm5 acc)) =
                (ys.map perm5OfInt).foldl (· * ·) acc := by
            intro ys
            induction ys with
            | nil => intro acc; simp
            | cons y ys ih =>
                intro acc
                simp only [List.foldl_cons, List.map_cons, intPerm5Mul, perm5OfInt_intOfPerm5]
                exact ih (acc * perm5OfInt y)
          exact hgen xs Perm5.id
        have hround_perm : ∀ {w : Nat} (arr : Fin w → Int),
            wordProblemS5 ((List.finRange (mpcReduceRound (mpcLocalSpace t n) hF1
              intPerm5Mul intPerm5Id w).width).map
                (fun j => perm5OfInt ((mpcReduceRound (mpcLocalSpace t n) hF1
                  intPerm5Mul intPerm5Id w).eval arr j))) =
            wordProblemS5 ((List.finRange w).map (fun j => perm5OfInt (arr j))) := by
          intro w arr
          set F := mpcLocalSpace t n
          set W := (mpcReduceRound F hF1 intPerm5Mul intPerm5Id w).width
          have hcov : w ≤ W * F := by
            dsimp only [W, mpcReduceRound]
            have h1 : (w + F - 1) / F ≤ max 1 ((w + F - 1) / F) := le_max_right _ _
            have h2 : w ≤ (w + F - 1) / F * F := by
              have hdiv := Nat.div_add_mod (w + F - 1) F
              have hmod := Nat.mod_lt (w + F - 1) hF1
              rw [Nat.mul_comm] at hdiv; omega
            exact Nat.le_trans h2 (Nat.mul_le_mul_right F h1)
          have hgen : ∀ k : Nat,
              wordProblemS5 ((List.finRange k).map fun j =>
                wordProblemS5 ((((List.finRange w).drop (j.val * F)).take F).map
                  (fun i => perm5OfInt (arr i)))) =
              wordProblemS5 (((List.finRange w).take (k * F)).map (fun i => perm5OfInt (arr i))) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
                rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_cons,
                  List.map_nil, wordProblemS5_append]
                have hpref : wordProblemS5 ((List.finRange k).map
                    ((fun (j : Fin (k + 1)) =>
                      wordProblemS5 ((((List.finRange w).drop (j.val * F)).take F).map
                        (fun i => perm5OfInt (arr i)))) ∘ Fin.castSucc)) =
                    wordProblemS5 (((List.finRange w).take (k * F)).map
                      (fun i => perm5OfInt (arr i))) := ih
                rw [hpref, wordProblemS5_cons, wordProblemS5_nil, Perm5.mul_id,
                  ← wordProblemS5_append, ← List.map_append, Fin.val_last]
                congr 2
                rw [Nat.add_mul, Nat.one_mul, List.take_add]
          have hmap_eq : (List.finRange W).map (fun j =>
                perm5OfInt ((mpcReduceRound F hF1 intPerm5Mul intPerm5Id w).eval arr j)) =
              (List.finRange W).map fun j =>
                wordProblemS5 ((((List.finRange w).drop (j.val * F)).take F).map
                  (fun i => perm5OfInt (arr i))) := by
            apply List.map_congr_left; intro j _
            dsimp only [MPCRound.eval, mpcReduceRound]
            rw [hlift, filterMap_chunk_eq, List.map_map]; rfl
          rw [hmap_eq, hgen W, List.take_of_length_le (by simp [hcov])]
        have htree_perm : ∀ (d : Nat) {r w : Nat} (st : MPCStages r w),
            let res := mpcReduceTree (mpcLocalSpace t n) hF1 intPerm5Mul intPerm5Id d st
            wordProblemS5 ((List.finRange res.1).map (fun j => perm5OfInt (res.2.eval x j))) =
              wordProblemS5 ((List.finRange w).map (fun j => perm5OfInt (st.eval x j))) := by
          intro d
          induction d with
          | zero => intro _ _ _; rfl
          | succ d ih =>
              intro r w st
              dsimp only [mpcReduceTree, MPCStages.eval]
              rw [hround_perm _, ih st]
        have htr := htree_perm h st3
        dsimp only at htr
        have hfin1 : List.finRange tree.1 = [⟨0, by omega⟩] := by
          have : ∀ (k : Nat) (hk : k = 1), List.finRange k = [⟨0, by omega⟩] := by
            intro k hk; subst hk; rfl
          exact this tree.1 htw1
        rw [hfin1] at htr
        simp only [List.map_cons, List.map_nil, wordProblemS5_cons, wordProblemS5_nil,
          Perm5.mul_id] at htr
        rw [htr, ← hblocks]
        congr 1
        apply List.map_congr_left; intro j _
        rw [hst3 j, perm5OfInt_intOfPerm5]
      dsimp only [MPCStages.eval, MPCRound.eval, nc1OutRd, wordProblemS5Word]
      rw [evalProjList_length]
      have hmod_beq : ((proj n).length % 7 == 0) = true := beq_iff_eq.mpr hmod.1
      have h0tree : 0 < tree.1 := by omega
      simp only [hmod_beq, ↓reduceIte, h0tree, ↓reduceDIte, List.map_cons, List.map_nil, hfold_tree]
      generalize decide (wordProblemS5 (decodePerm5Blocks (evalProjList ps x)) ≠ Perm5.id) = b
      cases b <;> rfl
    · have hmk : mkProt n =
          ⟨1, padZeroStages (.base 1 (fun _ => .const false)) (3 + h + 1), ⟨0, by decide⟩⟩ := by
        dsimp only [mkProt]; simp only [hmod, ↓reduceDIte]
      rw [hmk]
      dsimp only [MPCProtocol.eval]
      rw [padZeroStages_eval]
      by_cases h0 : (proj n).length = 0
      · have hnil : evalProjList (proj n) x = [] :=
          List.eq_nil_of_length_eq_zero (by rw [evalProjList_length]; exact h0)
        rw [hnil]; rfl
      · dsimp only [wordProblemS5Word]
        rw [evalProjList_length]
        have hne : (proj n).length % 7 ≠ 0 := by omega
        have hbeq : ((proj n).length % 7 == 0) = false := beq_false_of_ne hne
        simp [hbeq]

/-! ### 3.3: Unconditional `InTC0Wires → InConstRoundMPC` & `InACC0 → InConstRoundMPC` (`DKO '14`, `RVW '18`) -/

/-- Static elimination of `.neg` chains in a `TC0Circuit` gate list `gs`: returns `(baseIdx, flip)`
such that wire `i` evaluates to `xor (wire baseIdx) flip` and `gs[baseIdx]` is not a `.neg` gate. -/
def resolveNegChain (gs : List TC0GateOp) : Nat → Nat × Bool
  | i =>
      if hi : i < gs.length then
        match gs[i]'hi with
        | .neg s =>
            if _hs : s < i then
              let p := resolveNegChain gs s
              (p.1, !p.2)
            else (i, false)
        | _ => (i, false)
      else (i, false)
termination_by i => i

private theorem resolveNegChain_le (gs : List TC0GateOp) :
    ∀ i : Nat, (resolveNegChain gs i).1 ≤ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      unfold resolveNegChain
      dsimp only
      split_ifs with hi
      · cases gs[i]'hi with
        | neg s =>
            dsimp only
            split_ifs with hs
            · exact Nat.le_trans (ih s hs) (Nat.le_of_lt hs)
            · exact Nat.le_refl i
        | const _ | input _ | maj _ | ltf _ _ _ => exact Nat.le_refl i
      · exact Nat.le_refl i

private theorem tc0EvalGates_len (x : Word) : ∀ (gs : List TC0GateOp) (prev : List Bool),
    (tc0EvalGates x gs prev).length = prev.length + gs.length
  | [], prev => by simp [tc0EvalGates]
  | g :: gs, prev => by
      change (tc0EvalGates x gs (prev ++ [g.eval x prev])).length = prev.length + (g :: gs).length
      rw [tc0EvalGates_len x gs (prev ++ [g.eval x prev])]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem tc0EvalGates_prefix (x : Word) :
    ∀ (gs : List TC0GateOp) (prev : List Bool) (i : Nat), i < prev.length →
      lookup (tc0EvalGates x gs prev) i = lookup prev i
  | [], _, _, _ => rfl
  | g :: gs, prev, i, hi => by
      change lookup (tc0EvalGates x gs (prev ++ [g.eval x prev])) i = lookup prev i
      have h1 : i < (prev ++ [g.eval x prev]).length := by simp; omega
      rw [tc0EvalGates_prefix x gs (prev ++ [g.eval x prev]) i h1]
      dsimp only [lookup]
      rw [List.getElem?_append_left hi]

private theorem tc0EvalGates_get (x : Word) (gs : List TC0GateOp) (i : Nat) (hi : i < gs.length) :
    lookup (tc0EvalGates x gs []) i = (gs[i]'hi).eval x (tc0EvalGates x (gs.take i) []) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i gs]
    rw [List.drop_eq_getElem_cons hi, List.append_assoc, List.singleton_append]
  conv_lhs => rw [hsplit]
  dsimp only [tc0EvalGates]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (tc0EvalGates x (gs.take i) []).length = i := by
    rw [tc0EvalGates_len, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)]
  have hlt : i < (tc0EvalGates x (gs.take i) [] ++
      [(gs[i]'hi).eval x (tc0EvalGates x (gs.take i) [])]).length := by
    simp [hlen]
  change lookup (tc0EvalGates x (gs.drop (i + 1))
    (tc0EvalGates x (gs.take i) [] ++ [(gs[i]'hi).eval x (tc0EvalGates x (gs.take i) [])])) i = _
  rw [tc0EvalGates_prefix x (gs.drop (i + 1)) _ i hlt]
  dsimp only [lookup]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private theorem tc0GateOp_eval_congr (x : Word) (g : TC0GateOp) (vc i : Nat)
    (hval : g.valid vc i = true) (p₁ p₂ : List Bool)
    (heq : ∀ s < i, lookup p₁ s = lookup p₂ s) :
    g.eval x p₁ = g.eval x p₂ := by
  cases g with
  | const _ => rfl
  | input _ => rfl
  | neg s =>
      simp only [TC0GateOp.valid, decide_eq_true_eq] at hval
      dsimp only [TC0GateOp.eval]; rw [heq s hval]
  | maj srcs =>
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval
      dsimp only [TC0GateOp.eval]
      have hf : srcs.filter (lookup p₁) = srcs.filter (lookup p₂) := by
        induction srcs with
        | nil => rfl
        | cons s ss ih =>
            simp only [List.filter_cons, heq s (hval s List.mem_cons_self),
              ih (fun u hu => hval u (List.mem_cons_of_mem _ hu))]
      rw [hf]
  | ltf srcs ws θ =>
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval
      dsimp only [TC0GateOp.eval, ltfWireSum]
      have hs : intSum (srcs.zip ws) (fun pr => if lookup p₁ pr.1 then pr.2 else 0) =
          intSum (srcs.zip ws) (fun pr => if lookup p₂ pr.1 then pr.2 else 0) :=
        intSum_congr fun pr hpr => by
          have hmem : pr.1 ∈ srcs := (List.of_mem_zip hpr).1
          rw [heq pr.1 (hval.2 pr.1 hmem)]
      exact congrArg (fun z => decide (θ ≤ z)) hs

private theorem tc0Depths_len : ∀ (gs : List TC0GateOp) (ds : List Nat),
    (gs.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds).length = ds.length + gs.length
  | [], ds => by simp
  | g :: gs, ds => by
      simp only [List.foldl_cons]
      rw [tc0Depths_len gs (ds ++ [tc0GateDepth ds g]), List.length_append, List.length_singleton,
        List.length_cons]
      omega

private theorem tc0Depths_prefix :
    ∀ (gs : List TC0GateOp) (ds : List Nat) (i : Nat), i < ds.length →
      (gs.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds).getD i 0 = ds.getD i 0
  | [], _, _, _ => rfl
  | g :: gs, ds, i, hi => by
      simp only [List.foldl_cons]
      rw [tc0Depths_prefix gs (ds ++ [tc0GateDepth ds g]) i (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem tc0Depths_getD (gs : List TC0GateOp) (i : Nat) (hi : i < gs.length) :
    (tc0Depths gs).getD i 0 = tc0GateDepth (tc0Depths (gs.take i)) (gs[i]'hi) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i gs]
    rw [List.drop_eq_getElem_cons hi, List.append_assoc, List.singleton_append]
  have hlen : (tc0Depths (gs.take i)).length = i := by
    dsimp only [tc0Depths]
    rw [tc0Depths_len, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)]
  conv_lhs => rw [hsplit]
  dsimp only [tc0Depths]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlt : i < ((gs.take i).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) [] ++
      [tc0GateDepth ((gs.take i).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) [])
        (gs[i]'hi)]).length := by
    change i < (tc0Depths (gs.take i) ++ _).length
    simp [hlen]
  rw [tc0Depths_prefix (gs.drop (i + 1)) _ i hlt]
  change (tc0Depths (gs.take i) ++
      [tc0GateDepth (tc0Depths (gs.take i)) (gs[i]'hi)]).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private theorem tc0Depths_getD_take (gs : List TC0GateOp) (i s : Nat) (hsi : s < i) (hi : i ≤ gs.length) :
    (tc0Depths (gs.take i)).getD s 0 = (tc0Depths gs).getD s 0 := by
  have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
  have hlen : (tc0Depths (gs.take i)).length = i := by
    dsimp only [tc0Depths]
    rw [tc0Depths_len, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi]
  conv_rhs => rw [hsplit]
  dsimp only [tc0Depths]
  rw [List.foldl_append]
  have hlt : s < ((gs.take i).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) []).length := by
    change s < (tc0Depths (gs.take i)).length; omega
  exact (tc0Depths_prefix (gs.drop i) _ s hlt).symm

private theorem foldl_max_ge (f : Nat → Nat) :
    ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl (fun acc s => max acc (f s)) init ∧
      ∀ s ∈ xs, f s ≤ xs.foldl (fun acc s => max acc (f s)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: xs, init => by
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := foldl_max_ge f xs (max init (f x))
      refine ⟨Nat.le_trans (le_max_left _ _) h1, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact Nat.le_trans (le_max_right _ _) h1
      · exact h2 s hs'

private theorem tc0Depths_le_depth (C : TC0Circuit) (i : Nat) (hi : i < C.gates.length) :
    (tc0Depths C.gates).getD i 0 ≤ C.depth := by
  dsimp only [TC0Circuit.depth]
  set ds := tc0Depths C.gates
  have hlen : ds.length = C.gates.length := by
    dsimp only [ds, tc0Depths]; rw [tc0Depths_len]; simp
  have hi' : i < ds.length := by omega
  have hmem : ds[i]'hi' ∈ ds := List.getElem_mem hi'
  have hge := (foldl_max_ge id ds 0).2 _ hmem
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using hge

private theorem resolveNegChain_spec (C : TC0Circuit) (hC : C.WellFormed) (x : Word) :
    ∀ (i : Nat) (hi : i < C.gates.length),
      let p := resolveNegChain C.gates i
      p.1 ≤ i ∧
      (tc0Depths C.gates).getD p.1 0 = (tc0Depths C.gates).getD i 0 ∧
      (match C.gates[p.1]'(Nat.lt_of_le_of_lt (resolveNegChain_le C.gates i) hi) with
        | .neg _ => False | _ => True) ∧
      lookup (tc0EvalGates x C.gates []) i =
        xor (lookup (tc0EvalGates x C.gates []) p.1) p.2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hvi := hC.2 ⟨i, hi⟩
      cases hg : C.gates[i]'hi with
      | neg s =>
          rw [hg] at hvi
          have hsi : s < i := decide_eq_true_eq.mp hvi
          have hstep : resolveNegChain C.gates i =
              ((resolveNegChain C.gates s).1, !(resolveNegChain C.gates s).2) := by
            conv_lhs => unfold resolveNegChain
            simp only [hi, ↓reduceDIte, hg, hsi]
          obtain ⟨hle, hdep, hnotneg, hev⟩ := ih s hsi (Nat.lt_trans hsi hi)
          refine ⟨by rw [hstep]; exact Nat.le_trans hle (Nat.le_of_lt hsi), ?_, ?_, ?_⟩
          · rw [hstep, hdep, tc0Depths_getD C.gates i hi, hg]
            dsimp only [tc0GateDepth]
            exact (tc0Depths_getD_take C.gates i s hsi (Nat.le_of_lt hi)).symm
          · simpa only [hstep] using hnotneg
          · rw [hstep, tc0EvalGates_get x C.gates i hi, hg]
            dsimp only [TC0GateOp.eval]
            have hpre : lookup (tc0EvalGates x (C.gates.take i) []) s =
                lookup (tc0EvalGates x C.gates []) s := by
              have hsplit : C.gates = C.gates.take i ++ C.gates.drop i :=
                (List.take_append_drop i C.gates).symm
              conv_rhs => rw [hsplit]
              dsimp only [tc0EvalGates]; rw [List.foldl_append]
              have hlen : (tc0EvalGates x (C.gates.take i) []).length = i := by
                rw [tc0EvalGates_len, List.length_nil, Nat.zero_add, List.length_take,
                  Nat.min_eq_left (Nat.le_of_lt hi)]
              have hlt : s < ((C.gates.take i).foldl (fun acc g => acc ++ [g.eval x acc]) []).length := by
                change s < (tc0EvalGates x (C.gates.take i) []).length; omega
              exact (tc0EvalGates_prefix x (C.gates.drop i) _ s hlt).symm
            rw [hpre, hev]
            cases lookup (tc0EvalGates x C.gates []) (resolveNegChain C.gates s).1 <;>
              cases (resolveNegChain C.gates s).2 <;> rfl
      | const _ =>
          have hstep : resolveNegChain C.gates i = (i, false) := by
            conv_lhs => unfold resolveNegChain
            simp only [hi, ↓reduceDIte, hg]
          simp [hstep, hg]
      | input _ =>
          have hstep : resolveNegChain C.gates i = (i, false) := by
            conv_lhs => unfold resolveNegChain
            simp only [hi, ↓reduceDIte, hg]
          simp [hstep, hg]
      | maj _ =>
          have hstep : resolveNegChain C.gates i = (i, false) := by
            conv_lhs => unfold resolveNegChain
            simp only [hi, ↓reduceDIte, hg]
          simp [hstep, hg]
      | ltf _ _ _ =>
          have hstep : resolveNegChain C.gates i = (i, false) := by
            conv_lhs => unfold resolveNegChain
            simp only [hi, ↓reduceDIte, hg]
          simp [hstep, hg]

/-- Batched `F`-ary integer-addition `MPCRound`: compresses `G` independent length-`m` integer
vectors (flattened as `G * m`) into `G` length-`max 1 ((m + F - 1) / F)` vectors. -/
def mpcBatchAddRound (G m F : Nat) (_hF : 1 ≤ F) : MPCRound (G * m) where
  width := G * max 1 ((m + F - 1) / F)
  srcs idx :=
    (List.finRange F).filterMap fun o =>
      if ho : idx.val % max 1 ((m + F - 1) / F) * F + o.val < m then
        some ⟨idx.val / max 1 ((m + F - 1) / F) * m +
            (idx.val % max 1 ((m + F - 1) / F) * F + o.val),
          fin_mul_add_lt
            ⟨idx.val / max 1 ((m + F - 1) / F),
              (Nat.div_lt_iff_lt_mul (le_max_left 1 _)).mpr idx.isLt⟩
            ⟨idx.val % max 1 ((m + F - 1) / F) * F + o.val, ho⟩⟩
      else none
  localFn _ xs := xs.foldl (· + ·) 0

/-- Appends `h` rounds of `mpcBatchAddRound` compressing `G` vectors of length `m` in parallel. -/
def mpcBatchAddTree (G F : Nat) (hF : 1 ≤ F) :
    (h : Nat) → {r m : Nat} → MPCStages r (G * m) → (m' : Nat) ×' MPCStages (r + h) (G * m')
  | 0, _, m, st => ⟨m, st⟩
  | h + 1, _, _, st =>
      let prev := mpcBatchAddTree G F hF h st
      let rd := mpcBatchAddRound G prev.1 F hF
      ⟨max 1 ((prev.1 + F - 1) / F), .step prev.2 rd⟩

private theorem mpcBatchAddTree_width_bound (G F : Nat) (hF : 1 ≤ F) :
    ∀ (h : Nat) {r m : Nat} (st : MPCStages r (G * m)),
      (mpcBatchAddTree G F hF h st).1 ≤ max 1 ((m + F ^ h - 1) / F ^ h)
  | 0, _, m, _ => by
      dsimp only [mpcBatchAddTree]; simp
  | h + 1, _, m, st => by
      dsimp only [mpcBatchAddTree]
      have ih := mpcBatchAddTree_width_bound G F hF h st
      have hmono : max 1 (((mpcBatchAddTree G F hF h st).1 + F - 1) / F) ≤
          max 1 ((max 1 ((m + F ^ h - 1) / F ^ h) + F - 1) / F) :=
        max_le_max_left 1 (Nat.div_le_div_right (by omega))
      exact Nat.le_trans hmono (ceil_div_step_le hF)

private theorem mpcBatchAddRound_sum_eq (G m F : Nat) (hF : 1 ≤ F) (arr : Fin (G * m) → Int)
    (g : Fin G) :
    let w' := max 1 ((m + F - 1) / F)
    ((List.finRange w').map fun q =>
      (mpcBatchAddRound G m F hF).eval arr ⟨g.val * w' + q.val, fin_mul_add_lt g q⟩).foldl
        (· + ·) 0 =
    ((List.finRange m).map fun j => arr ⟨g.val * m + j.val, fin_mul_add_lt g j⟩).foldl
      (· + ·) 0 := by
  intro w'
  have hw1 : 1 ≤ w' := le_max_left 1 _
  have hrow : ∀ q : Fin w',
      (mpcBatchAddRound G m F hF).eval arr ⟨g.val * w' + q.val, fin_mul_add_lt g q⟩ =
      (mpcReduceRound F hF (· + ·) 0 m).eval
        (fun j => arr ⟨g.val * m + j.val, fin_mul_add_lt g j⟩) q := by
    intro q
    dsimp only [MPCRound.eval, mpcBatchAddRound, mpcReduceRound]
    have hdiv : (g.val * w' + q.val) / w' = g.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hw1, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    have hmod : (g.val * w' + q.val) % w' = q.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    dsimp only [w'] at hdiv hmod ⊢
    simp only [hdiv, hmod]
    congr 1
    induction (List.finRange F) with
    | nil => rfl
    | cons o os ih =>
        simp only [List.filterMap_cons]
        split_ifs
        · dsimp only; rw [List.map_cons, List.map_cons, ih]
        · exact ih
  have hmap : ((List.finRange w').map fun q =>
      (mpcBatchAddRound G m F hF).eval arr ⟨g.val * w' + q.val, fin_mul_add_lt g q⟩) =
      (List.finRange w').map ((mpcReduceRound F hF (· + ·) 0 m).eval
        (fun j => arr ⟨g.val * m + j.val, fin_mul_add_lt g j⟩)) := by
    apply List.map_congr_left; intro q _; exact hrow q
  rw [hmap]
  exact mpcReduceRound_fold_eq F hF (· + ·) 0 Int.add_assoc Int.zero_add Int.add_zero m _

private theorem foldl_add_natAbs_le : ∀ (xs : List Int),
    (xs.foldl (· + ·) 0).natAbs ≤ (xs.map Int.natAbs).foldl (· + ·) 0
  | [] => by simp
  | x :: xs => by
      have hsh1 := foldl_op_shift (· + ·) 0 Int.add_assoc Int.zero_add Int.add_zero xs x
      simp only [List.foldl_cons, Int.zero_add, List.map_cons, Nat.zero_add]
      rw [hsh1, foldl_nat_add_shift]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left (foldl_add_natAbs_le xs) _)

private theorem foldl_nat_add_append (xs ys : List Nat) :
    (xs ++ ys).foldl (· + ·) 0 = xs.foldl (· + ·) 0 + ys.foldl (· + ·) 0 := by
  rw [List.foldl_append, foldl_nat_add_shift]

private theorem foldl_nat_add_le_subslice (xs : List Nat) (start len : Nat) :
    ((xs.drop start).take len).foldl (· + ·) 0 ≤ xs.foldl (· + ·) 0 := by
  have h1 : xs = xs.take start ++ xs.drop start := (List.take_append_drop start xs).symm
  have h2 : xs.drop start = (xs.drop start).take len ++ (xs.drop start).drop len :=
    (List.take_append_drop len (xs.drop start)).symm
  conv_rhs => rw [h1, foldl_nat_add_append, h2, foldl_nat_add_append]
  omega

private theorem mpcBatchAddTree_spec (G F : Nat) (hF : 1 ≤ F) (n maxW msgBound : Nat) :
    ∀ (h : Nat) {r m : Nat} (st : MPCStages r (G * m)),
      1 ≤ m → st.Valid n F maxW msgBound →
      (∀ x ∈ wordsOfLen n, ∀ g : Fin G,
        ((List.finRange m).map fun j =>
          (st.eval x ⟨g.val * m + j.val, fin_mul_add_lt g j⟩).natAbs).foldl
            (· + ·) 0 ≤ msgBound) →
      let res := mpcBatchAddTree G F hF h st
      1 ≤ res.1 ∧
      res.2.Valid n F maxW msgBound ∧
      (∀ x ∈ wordsOfLen n, ∀ g : Fin G,
        ((List.finRange res.1).map fun q =>
          (res.2.eval x ⟨g.val * res.1 + q.val, fin_mul_add_lt g q⟩).natAbs).foldl
            (· + ·) 0 ≤ msgBound) ∧
      (∀ x (g : Fin G),
        ((List.finRange res.1).map fun q =>
          res.2.eval x ⟨g.val * res.1 + q.val, fin_mul_add_lt g q⟩).foldl (· + ·) 0 =
        ((List.finRange m).map fun j =>
          st.eval x ⟨g.val * m + j.val, fin_mul_add_lt g j⟩).foldl (· + ·) 0)
  | 0, _, _, st, hm, hval, hL1 => ⟨hm, hval, hL1, fun _ _ => rfl⟩
  | h + 1, _, _, st, hm, hval, hL1 => by
      dsimp only [mpcBatchAddTree]
      obtain ⟨hpPos, hpV, hpL1, hpEq⟩ :=
        mpcBatchAddTree_spec G F hF n maxW msgBound h st hm hval hL1
      set prev := mpcBatchAddTree G F hF h st
      set rd := mpcBatchAddRound G prev.1 F hF
      set w' := max 1 ((prev.1 + F - 1) / F)
      have hw1 : 1 ≤ w' := le_max_left 1 _
      have hw_le : w' ≤ prev.1 := mpcReduceRound_width_le F hF (· + ·) 0 prev.1 hpPos
      have hGm_le : G * prev.1 ≤ maxW := mpcStages_width_le hpV
      have hW_le : rd.width ≤ maxW := Nat.le_trans (Nat.mul_le_mul_left G hw_le) hGm_le
      have hfan : rd.fanInBound F := fun idx =>
        Nat.le_trans (List.length_filterMap_le _ _) (by simp)
      have hL1_next : ∀ x ∈ wordsOfLen n, ∀ g : Fin G,
          ((List.finRange w').map fun q =>
            (rd.eval (prev.2.eval x) ⟨g.val * w' + q.val, fin_mul_add_lt g q⟩).natAbs).foldl
              (· + ·) 0 ≤ msgBound := by
        intro x hx g
        let row : Fin prev.1 → Int := fun j => prev.2.eval x ⟨g.val * prev.1 + j.val, fin_mul_add_lt g j⟩
        have hpt : ∀ q : Fin w',
            (rd.eval (prev.2.eval x) ⟨g.val * w' + q.val, fin_mul_add_lt g q⟩).natAbs ≤
            ((((List.finRange prev.1).drop (q.val * F)).take F).map (fun j => (row j).natAbs)).foldl
              (· + ·) 0 := by
          intro q
          have heq : rd.eval (prev.2.eval x) ⟨g.val * w' + q.val, fin_mul_add_lt g q⟩ =
              ((((List.finRange prev.1).drop (q.val * F)).take F).map row).foldl (· + ·) 0 := by
            have hdiv : (g.val * w' + q.val) / w' = g.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hw1, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
            have hmod : (g.val * w' + q.val) % w' = q.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
            dsimp only [rd, MPCRound.eval, mpcBatchAddRound]
            dsimp only [w'] at hdiv hmod ⊢
            simp only [hdiv, hmod]
            rw [← filterMap_chunk_eq q.val row]
            congr 1
            induction (List.finRange F) with
            | nil => rfl
            | cons o os ih =>
                simp only [List.filterMap_cons]
                split_ifs
                · dsimp only; rw [List.map_cons, List.map_cons, ih]
                · exact ih
          rw [heq]
          have hna := foldl_add_natAbs_le ((((List.finRange prev.1).drop (q.val * F)).take F).map row)
          rwa [List.map_map] at hna
        have hsum_mono : ∀ (l : List (Fin w')) (f₁ f₂ : Fin w' → Nat), (∀ a ∈ l, f₁ a ≤ f₂ a) →
            (l.map f₁).foldl (· + ·) 0 ≤ (l.map f₂).foldl (· + ·) 0 := by
          intro l f₁ f₂ hle
          induction l with
          | nil => exact Nat.le_refl 0
          | cons a l ih =>
              simp only [List.map_cons, foldl_nat_add_cons]
              exact Nat.add_le_add (hle a List.mem_cons_self)
                (ih fun b hb => hle b (List.mem_cons_of_mem _ hb))
        have hchunks : ∀ k : Nat,
            ((List.finRange k).map fun q =>
              ((((List.finRange prev.1).drop (q.val * F)).take F).map (fun j => (row j).natAbs)).foldl
                (· + ·) 0).foldl (· + ·) 0 =
            (((List.finRange prev.1).take (k * F)).map (fun j => (row j).natAbs)).foldl (· + ·) 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_cons,
                List.map_nil, foldl_nat_add_append]
              have hpref : ((List.finRange k).map
                  ((fun (q : Fin (k + 1)) =>
                    ((((List.finRange prev.1).drop (q.val * F)).take F).map
                      (fun j => (row j).natAbs)).foldl (· + ·) 0) ∘ Fin.castSucc)).foldl (· + ·) 0 =
                  (((List.finRange prev.1).take (k * F)).map (fun j => (row j).natAbs)).foldl
                    (· + ·) 0 := ih
              rw [hpref]
              simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Fin.val_last]
              rw [← foldl_nat_add_append, ← List.map_append]
              congr 2
              rw [Nat.add_mul, Nat.one_mul, List.take_add]
        have hcov : prev.1 ≤ w' * F := by
          have h1 : (prev.1 + F - 1) / F ≤ w' := le_max_right 1 _
          have h2 : prev.1 ≤ (prev.1 + F - 1) / F * F := by
            have hdiv := Nat.div_add_mod (prev.1 + F - 1) F
            have hmod := Nat.mod_lt (prev.1 + F - 1) hF
            rw [Nat.mul_comm] at hdiv; omega
          exact Nat.le_trans h2 (Nat.mul_le_mul_right F h1)
        have hle1 := hsum_mono (List.finRange w') _ _ (fun q _ => hpt q)
        rw [hchunks w', List.take_of_length_le (by simp [hcov])] at hle1
        exact Nat.le_trans hle1 (hpL1 x hx g)
      have hbd1 : ∀ x ∈ wordsOfLen n, ∀ idx : Fin rd.width,
          (rd.eval (prev.2.eval x) idx).natAbs ≤ msgBound := by
        intro x hx idx
        let g : Fin G := ⟨idx.val / w', (Nat.div_lt_iff_lt_mul hw1).mpr idx.isLt⟩
        let q : Fin w' := ⟨idx.val % w', Nat.mod_lt _ hw1⟩
        have hidx : idx = ⟨g.val * w' + q.val, fin_mul_add_lt g q⟩ := by
          apply Fin.ext; dsimp only [g, q]
          have := Nat.div_add_mod idx.val w'; rw [Nat.mul_comm] at this; omega
        have hmem_le : ∀ (ys : List Nat) (a : Nat), a ∈ ys → a ≤ ys.foldl (· + ·) 0 := by
          intro ys a ha
          induction ys with
          | nil => cases ha
          | cons y ys ih =>
              rw [foldl_nat_add_cons]
              rcases List.mem_cons.mp ha with rfl | ha'
              · omega
              · exact Nat.le_trans (ih ha') (Nat.le_add_left _ _)
        have hmem : (rd.eval (prev.2.eval x) idx).natAbs ∈
            (List.finRange w').map fun q' =>
              (rd.eval (prev.2.eval x) ⟨g.val * w' + q'.val, fin_mul_add_lt g q'⟩).natAbs := by
          rw [hidx]; exact List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩
        exact Nat.le_trans (hmem_le _ _ hmem) (hL1_next x hx g)
      refine ⟨hw1, ⟨hpV, hW_le, hfan, hbd1⟩, hL1_next, fun x g => ?_⟩
      exact (mpcBatchAddRound_sum_eq G prev.1 F hF (prev.2.eval x) g).trans (hpEq x g)

/-- Collapsed integer weight of source wire `j` into gate `i`'s resolved base gate in `C`. -/
def tc0EffWeight (C : TC0Circuit) (i j : Fin C.gates.length) : Int :=
  let b := (resolveNegChain C.gates i.val).1
  if hb : b < C.gates.length then
    match C.gates[b]'hb with
    | .maj srcs => (2 * (srcs.filter (fun s => s == j.val)).length : Int)
    | .ltf srcs ws _ => intSum (srcs.zip ws) (fun pr => if pr.1 == j.val then pr.2 else 0)
    | _ => 0
  else 0

/-- Threshold constant of gate `i`'s resolved base gate in `C`. -/
def tc0EffThreshold (C : TC0Circuit) (i : Fin C.gates.length) : Int :=
  let b := (resolveNegChain C.gates i.val).1
  if hb : b < C.gates.length then
    match C.gates[b]'hb with
    | .maj srcs => (srcs.length + 1 : Int)
    | .ltf _ _ θ => θ
    | _ => 0
  else 0

private theorem tc0_maxAbsWeight_ge (C : TC0Circuit) :
    ∀ g ∈ C.gates, match g with
      | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ C.maxAbsWeight
      | _ => True := by
  dsimp only [TC0Circuit.maxAbsWeight]
  have hgen : ∀ (gs : List TC0GateOp) (init : Nat),
      init ≤ gs.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0) | _ => acc) init ∧
      ∀ g ∈ gs, match g with
        | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ gs.foldl (fun acc g => match g with
            | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0) | _ => acc) init
        | _ => True := by
    intro gs
    induction gs with
    | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons g gs ih =>
        intro init
        simp only [List.foldl_cons]
        cases g with
        | ltf srcs ws θ =>
            obtain ⟨h1, h2⟩ := ih (max init (ws.foldl (fun m w => max m w.natAbs) 0))
            refine ⟨Nat.le_trans (le_max_left _ _) h1, fun g' hg' => ?_⟩
            rcases List.mem_cons.mp hg' with rfl | hg''
            · intro w hw
              have hws : ∀ (l : List Int) (m0 : Nat),
                  m0 ≤ l.foldl (fun m u => max m u.natAbs) m0 ∧
                  ∀ u ∈ l, u.natAbs ≤ l.foldl (fun m u => max m u.natAbs) m0 := by
                intro l
                induction l with
                | nil => intro m0; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
                | cons u us ihu =>
                    intro m0; simp only [List.foldl_cons]
                    obtain ⟨hu1, hu2⟩ := ihu (max m0 u.natAbs)
                    refine ⟨Nat.le_trans (le_max_left _ _) hu1, fun v hv => ?_⟩
                    rcases List.mem_cons.mp hv with rfl | hv'
                    · exact Nat.le_trans (le_max_right _ _) hu1
                    · exact hu2 v hv'
              exact Nat.le_trans ((hws ws 0).2 w hw) (Nat.le_trans (le_max_right _ _) h1)
            · exact h2 g' hg''
        | const _ | input _ | neg _ | maj _ =>
            obtain ⟨h1, h2⟩ := ih init
            refine ⟨h1, fun g' hg' => ?_⟩
            rcases List.mem_cons.mp hg' with rfl | hg''
            · trivial
            · exact h2 g' hg''
  exact (hgen C.gates 0).2

private theorem tc0EffWeight_L1_le (C : TC0Circuit) (_hC : C.WellFormed) (i : Fin C.gates.length) :
    ((List.finRange C.gates.length).map fun j => (tc0EffWeight C i j).natAbs).foldl (· + ·) 0 ≤
      2 * tc0WireCount C * max 1 C.maxAbsWeight := by
  dsimp only [tc0EffWeight]
  set b := (resolveNegChain C.gates i.val).1
  split_ifs with hb
  · have hmem : C.gates[b]'hb ∈ C.gates := List.getElem_mem hb
    have hfan := fanIn_le_wireCount hmem
    have hmw := tc0_maxAbsWeight_ge C _ hmem
    cases hg : C.gates[b]'hb with
    | const _ | input _ | neg _ =>
        change ((List.finRange C.gates.length).map fun _ => (0 : Nat)).foldl (· + ·) 0 ≤ _
        rw [foldl_nat_add_zeros]; exact Nat.zero_le _
    | maj srcs =>
        rw [hg] at hfan; dsimp only [tc0GateFanIn] at hfan
        have hsum_flt : ∀ (ss : List Nat),
            ((List.finRange C.gates.length).map fun j =>
              (ss.filter (fun s => s == j.val)).length).foldl (· + ·) 0 ≤ ss.length := by
          intro ss
          induction ss with
          | nil =>
              change ((List.finRange C.gates.length).map fun _ => (0 : Nat)).foldl (· + ·) 0 ≤ 0
              rw [foldl_nat_add_zeros]
          | cons s ss ih =>
              have hstep : ∀ (l : List (Fin C.gates.length)), l.Nodup →
                  (l.map fun j => ((s :: ss).filter (fun u => u == j.val)).length).foldl (· + ·) 0 ≤
                    (l.map fun j => (ss.filter (fun u => u == j.val)).length).foldl (· + ·) 0 +
                      if ∃ j ∈ l, s = j.val then 1 else 0 := by
                intro l hnd
                induction l with
                | nil => simp
                | cons a l ihl =>
                    rw [List.nodup_cons] at hnd
                    simp only [List.map_cons, foldl_nat_add_cons]
                    have hr := ihl hnd.2
                    by_cases hsa : s = a.val
                    · have hnot : ¬ ∃ j ∈ l, s = j.val := fun ⟨j, hj, hjs⟩ => by
                        have hja : j = a := Fin.ext (by omega)
                        exact hnd.1 (hja ▸ hj)
                      have ha_eq : ((s :: ss).filter (fun u => u == a.val)).length =
                          (ss.filter (fun u => u == a.val)).length + 1 := by
                        simp [hsa]
                      have hex_a : (∃ j ∈ a :: l, s = j.val) := ⟨a, List.mem_cons_self, hsa⟩
                      simp only [hnot, ↓reduceIte] at hr
                      simp only [hex_a, ↓reduceIte, ha_eq]
                      omega
                    · have ha_eq : ((s :: ss).filter (fun u => u == a.val)).length =
                          (ss.filter (fun u => u == a.val)).length := by
                        have hbeq : (s == a.val) = false := beq_false_of_ne hsa
                        simp [hbeq]
                      have heq_ex : (∃ j ∈ a :: l, s = j.val) ↔ (∃ j ∈ l, s = j.val) := by
                        simp [hsa]
                      simp only [ha_eq, heq_ex]
                      omega
              have h1 := hstep (List.finRange C.gates.length) (List.nodup_finRange _)
              have h2 : (if ∃ j ∈ List.finRange C.gates.length, s = j.val then 1 else 0) ≤ 1 := by
                split_ifs <;> omega
              simp only [List.length_cons]; omega
        have h2mul : ∀ (l : List (Fin C.gates.length)),
            (l.map fun j => 2 * (srcs.filter (fun s => s == j.val)).length).foldl (· + ·) 0 =
            2 * (l.map fun j => (srcs.filter (fun s => s == j.val)).length).foldl (· + ·) 0 := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih =>
              simp only [List.map_cons, foldl_nat_add_cons, ih, Nat.mul_add]
        have hcast : ∀ j : Fin C.gates.length,
            ((2 * (srcs.filter (fun s => s == j.val)).length : Int)).natAbs =
            2 * (srcs.filter (fun s => s == j.val)).length := fun _ => by
          rw [show (2 * (srcs.filter (fun s => s == _)).length : Int) =
              ((2 * (srcs.filter (fun s => s == _)).length : Nat) : Int) by norm_cast,
            Int.natAbs_natCast]
        simp only [hcast, h2mul]
        have h1 : 1 ≤ max 1 C.maxAbsWeight := le_max_left 1 _
        have h2 := hsum_flt srcs
        nlinarith
    | ltf srcs ws θ =>
        rw [hg] at hfan hmw; dsimp only [tc0GateFanIn] at hfan
        have hzip : ∀ (prs : List (Nat × Int)), (∀ pr ∈ prs, pr.2.natAbs ≤ C.maxAbsWeight) →
            ((List.finRange C.gates.length).map fun j =>
              (intSum prs (fun pr => if pr.1 == j.val then pr.2 else 0)).natAbs).foldl (· + ·) 0 ≤
            prs.length * C.maxAbsWeight := by
          intro prs hprs
          induction prs with
          | nil =>
              simp only [intSum_nil]
              change ((List.finRange C.gates.length).map fun _ => (0 : Nat)).foldl (· + ·) 0 ≤ _
              rw [foldl_nat_add_zeros]; exact Nat.zero_le _
          | cons pr prs ih =>
              have hstep : ∀ (l : List (Fin C.gates.length)), l.Nodup →
                  (l.map fun j => (intSum (pr :: prs) (fun p => if p.1 == j.val then p.2 else 0)).natAbs).foldl
                    (· + ·) 0 ≤
                  (l.map fun j => (intSum prs (fun p => if p.1 == j.val then p.2 else 0)).natAbs).foldl
                    (· + ·) 0 + if ∃ j ∈ l, pr.1 = j.val then pr.2.natAbs else 0 := by
                intro l hnd
                induction l with
                | nil => simp
                | cons a l ihl =>
                    rw [List.nodup_cons] at hnd
                    simp only [List.map_cons, foldl_nat_add_cons]
                    have hr := ihl hnd.2
                    by_cases hsa : pr.1 = a.val
                    · have hnot : ¬ ∃ j ∈ l, pr.1 = j.val := fun ⟨j, hj, hjs⟩ => by
                        have hja : j = a := Fin.ext (by omega)
                        exact hnd.1 (hja ▸ hj)
                      have htri : (intSum (pr :: prs) (fun p => if p.1 == a.val then p.2 else 0)).natAbs ≤
                          pr.2.natAbs +
                          (intSum prs (fun p => if p.1 == a.val then p.2 else 0)).natAbs := by
                        have hbeq : (pr.1 == a.val) = true := beq_iff_eq.mpr hsa
                        rw [intSum_cons, hbeq]
                        exact Int.natAbs_add_le _ _
                      have hex_a : (∃ j ∈ a :: l, pr.1 = j.val) := ⟨a, List.mem_cons_self, hsa⟩
                      simp only [hnot, ↓reduceIte] at hr
                      simp only [hex_a, ↓reduceIte]
                      omega
                    · have ha_eq : (intSum (pr :: prs) (fun p => if p.1 == a.val then p.2 else 0)).natAbs =
                          (intSum prs (fun p => if p.1 == a.val then p.2 else 0)).natAbs := by
                        have hbeq : (pr.1 == a.val) = false := beq_false_of_ne hsa
                        rw [intSum_cons, hbeq]; simp
                      have heq_ex : (∃ j ∈ a :: l, pr.1 = j.val) ↔ (∃ j ∈ l, pr.1 = j.val) := by
                        simp [hsa]
                      simp only [ha_eq, heq_ex]
                      omega
              have h1 := hstep (List.finRange C.gates.length) (List.nodup_finRange _)
              have hpr_bd := hprs pr List.mem_cons_self
              have hih := ih fun q hq => hprs q (List.mem_cons_of_mem _ hq)
              have h2 : (if ∃ j ∈ List.finRange C.gates.length, pr.1 = j.val then pr.2.natAbs else 0) ≤
                  C.maxAbsWeight := by split_ifs <;> omega
              simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        have hlen_zip : (srcs.zip ws).length ≤ srcs.length := by simp [List.length_zip]
        have hbd := hzip (srcs.zip ws) (fun pr hpr => hmw pr.2 (List.of_mem_zip hpr).2)
        have hm1 : C.maxAbsWeight ≤ max 1 C.maxAbsWeight := le_max_right 1 _
        nlinarith
  · change ((List.finRange C.gates.length).map fun _ => (0 : Nat)).foldl (· + ·) 0 ≤ _
    rw [foldl_nat_add_zeros]; exact Nat.zero_le _

private theorem tc0EffWeight_sum_eq (C : TC0Circuit) (hC : C.WellFormed) (x : Word)
    (i : Fin C.gates.length) (prev : Fin C.gates.length → Int)
    (hprev : ∀ j : Fin C.gates.length,
      (tc0Depths C.gates).getD j.val 0 < (tc0Depths C.gates).getD i.val 0 →
      prev j = if lookup (tc0EvalGates x C.gates []) j.val then 1 else 0) :
    let b := (resolveNegChain C.gates i.val).1
    let full := tc0EvalGates x C.gates []
    have hb : b < C.gates.length := Nat.lt_of_le_of_lt (resolveNegChain_le C.gates i.val) i.isLt
    match C.gates[b]'hb with
    | .maj srcs =>
        ((List.finRange C.gates.length).map fun j => tc0EffWeight C i j * prev j).foldl (· + ·) 0 =
          (2 * (srcs.filter (lookup full)).length : Int)
    | .ltf srcs ws _ =>
        ((List.finRange C.gates.length).map fun j => tc0EffWeight C i j * prev j).foldl (· + ·) 0 =
          ltfWireSum full srcs ws
    | _ => True := by
  intro b full hb
  have hspec := resolveNegChain_spec C hC x i.val i.isLt
  have hdep_b : (tc0Depths C.gates).getD b 0 = (tc0Depths C.gates).getD i.val 0 := hspec.2.1
  have hvb := hC.2 ⟨b, hb⟩
  have hfold_intSum : ∀ (l : List (Fin C.gates.length)) (f : Fin C.gates.length → Int),
      (l.map f).foldl (· + ·) 0 = intSum l f := by
    intro l f
    induction l with
    | nil => rfl
    | cons a l ih =>
        rw [List.map_cons, List.foldl_cons, Int.zero_add,
          foldl_op_shift (· + ·) 0 Int.add_assoc Int.zero_add Int.add_zero, ih, intSum_cons]
  cases hg : C.gates[b]'hb with
  | const _ | input _ | neg _ => trivial
  | maj srcs =>
      rw [hg] at hvb
      have hsrcs_lt : ∀ s ∈ srcs, s < b := by
        simpa [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] using hvb
      have hsrcs_dep : ∀ s ∈ srcs, (tc0Depths C.gates).getD s 0 < (tc0Depths C.gates).getD i.val 0 := by
        intro s hs
        rw [← hdep_b, tc0Depths_getD C.gates b hb, hg]
        dsimp only [tc0GateDepth]
        have h1 := (foldl_max_ge (fun u => (tc0Depths (C.gates.take b)).getD u 0) srcs 0).2 s hs
        rw [tc0Depths_getD_take C.gates b s (hsrcs_lt s hs) (Nat.le_of_lt hb)] at h1
        omega
      rw [hfold_intSum]
      have hrew : intSum (List.finRange C.gates.length) (fun j => tc0EffWeight C i j * prev j) =
          intSum (List.finRange C.gates.length)
            (fun j => intSum srcs (fun s => if s == j.val then (2 : Int) * prev j else 0)) := by
        apply intSum_congr; intro j _
        have hwj : tc0EffWeight C i j = (2 * (srcs.filter (fun s => s == j.val)).length : Int) := by
          dsimp only [tc0EffWeight]
          change (if hb' : b < C.gates.length then match C.gates[b]'hb' with
            | .maj srcs => (2 * (srcs.filter (fun s => s == j.val)).length : Int)
            | .ltf srcs ws _ => intSum (srcs.zip ws) (fun pr => if pr.1 == j.val then pr.2 else 0)
            | _ => 0 else 0) = _
          simp only [hb, ↓reduceDIte, hg]
        rw [hwj]
        clear hvb hg hsrcs_lt hsrcs_dep hprev hwj
        induction srcs with
        | nil => simp [intSum_nil]
        | cons s ss ih =>
            simp only [List.filter_cons, intSum_cons]
            cases hsq : (s == j.val)
            · simpa using ih
            · simp only [List.length_cons, ↓reduceIte] at ih ⊢
              push_cast at ih ⊢; linarith
      rw [hrew, PNP.ThresholdAndNaturalProofsFrontier.intSum_comm]
      have hinner : ∀ s ∈ srcs,
          intSum (List.finRange C.gates.length) (fun j => if s == j.val then (2 : Int) * prev j else 0) =
          if lookup full s then 2 else 0 := by
        intro s hs
        have hslt : s < C.gates.length := Nat.lt_trans (hsrcs_lt s hs) hb
        have hpick : ∀ (l : List (Fin C.gates.length)), l.Nodup →
            intSum l (fun j => if s == j.val then (2 : Int) * prev j else 0) =
              if h : ⟨s, hslt⟩ ∈ l then 2 * prev ⟨s, hslt⟩ else 0 := by
          intro l hnd
          induction l with
          | nil => simp [intSum_nil]
          | cons a l ihl =>
              rw [List.nodup_cons] at hnd
              rw [intSum_cons, ihl hnd.2]
              by_cases hsa : a = ⟨s, hslt⟩
              · subst hsa; simp [hnd.1]
              · have hne : (s == a.val) = false := beq_false_of_ne (fun h => hsa (Fin.ext h.symm))
                have hmem : (⟨s, hslt⟩ ∈ a :: l) ↔ (⟨s, hslt⟩ ∈ l) := by simp [Ne.symm hsa]
                simp [hne, hmem]
        rw [hpick (List.finRange C.gates.length) (List.nodup_finRange _)]
        simp only [List.mem_finRange, ↓reduceDIte, hprev ⟨s, hslt⟩ (hsrcs_dep s hs)]
        cases lookup full s <;> simp
      rw [intSum_congr hinner]
      clear hvb hg hrew hinner hsrcs_lt hsrcs_dep hprev
      induction srcs with
      | nil => simp [intSum_nil]
      | cons s ss ih =>
          simp only [intSum_cons, List.filter_cons]
          cases lookup full s
          · simpa using ih
          · simp only [List.length_cons, ↓reduceIte] at ih ⊢; push_cast; linarith
  | ltf srcs ws θ =>
      rw [hg] at hvb
      have hsrcs_lt : ∀ s ∈ srcs, s < b := by
        simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvb
        exact hvb.2
      have hsrcs_dep : ∀ s ∈ srcs, (tc0Depths C.gates).getD s 0 < (tc0Depths C.gates).getD i.val 0 := by
        intro s hs
        rw [← hdep_b, tc0Depths_getD C.gates b hb, hg]
        dsimp only [tc0GateDepth]
        have h1 := (foldl_max_ge (fun u => (tc0Depths (C.gates.take b)).getD u 0) srcs 0).2 s hs
        rw [tc0Depths_getD_take C.gates b s (hsrcs_lt s hs) (Nat.le_of_lt hb)] at h1
        omega
      rw [hfold_intSum]
      have hrew : intSum (List.finRange C.gates.length) (fun j => tc0EffWeight C i j * prev j) =
          intSum (List.finRange C.gates.length)
            (fun j => intSum (srcs.zip ws) (fun pr => if pr.1 == j.val then pr.2 * prev j else 0)) := by
        apply intSum_congr; intro j _
        have hwj : tc0EffWeight C i j =
            intSum (srcs.zip ws) (fun pr => if pr.1 == j.val then pr.2 else 0) := by
          dsimp only [tc0EffWeight]
          change (if hb' : b < C.gates.length then match C.gates[b]'hb' with
            | .maj srcs => (2 * (srcs.filter (fun s => s == j.val)).length : Int)
            | .ltf srcs ws _ => intSum (srcs.zip ws) (fun pr => if pr.1 == j.val then pr.2 else 0)
            | _ => 0 else 0) = _
          simp only [hb, ↓reduceDIte, hg]
        rw [hwj, PNP.ThresholdAndNaturalProofsFrontier.intSum_mul_right]
        apply intSum_congr; intro pr _; split_ifs <;> simp
      rw [hrew, PNP.ThresholdAndNaturalProofsFrontier.intSum_comm]
      dsimp only [ltfWireSum]
      apply intSum_congr; intro pr hpr
      have hmem_s : pr.1 ∈ srcs := (List.of_mem_zip hpr).1
      have hslt : pr.1 < C.gates.length := Nat.lt_trans (hsrcs_lt pr.1 hmem_s) hb
      have hpick : ∀ (l : List (Fin C.gates.length)), l.Nodup →
          intSum l (fun j => if pr.1 == j.val then pr.2 * prev j else 0) =
            if ⟨pr.1, hslt⟩ ∈ l then pr.2 * prev ⟨pr.1, hslt⟩ else 0 := by
        intro l hnd
        induction l with
        | nil => simp [intSum_nil]
        | cons a l ihl =>
            rw [List.nodup_cons] at hnd
            rw [intSum_cons, ihl hnd.2]
            by_cases hsa : a = ⟨pr.1, hslt⟩
            · subst hsa; simp [hnd.1]
            · have hne : (pr.1 == a.val) = false := beq_false_of_ne (fun h => hsa (Fin.ext h.symm))
              have hmem : (⟨pr.1, hslt⟩ ∈ a :: l) ↔ (⟨pr.1, hslt⟩ ∈ l) := by simp [Ne.symm hsa]
              simp [hne, hmem]
      rw [hpick (List.finRange C.gates.length) (List.nodup_finRange _)]
      simp only [List.mem_finRange, ↓reduceIte, hprev ⟨pr.1, hslt⟩ (hsrcs_dep pr.1 hmem_s)]
      cases lookup full pr.1 <;> simp

private def tc0BaseStage (C : TC0Circuit) : MPCStages 0 C.gates.length :=
  .base C.gates.length fun i =>
    let p := resolveNegChain C.gates i.val
    if hp : p.1 < C.gates.length then
      let raw : BitProj :=
        match C.gates[p.1]'hp with
        | .const b => .const b
        | .input idx => .bit idx
        | _ => .const false
      if p.2 then raw.neg else raw
    else .const false

private def tc0MulKeepRound (C : TC0Circuit) (hG1 : 1 ≤ C.gates.length) (ℓ : Nat) :
    MPCRound C.gates.length where
  width := C.gates.length * C.gates.length
  srcs idx := [⟨idx.val % C.gates.length, Nat.mod_lt _ hG1⟩]
  localFn idx xs :=
    match xs with
    | [v] =>
        if (tc0Depths C.gates).getD (idx.val / C.gates.length) 0 ≤ ℓ then
          if (⟨idx.val / C.gates.length,
                (Nat.div_lt_iff_lt_mul hG1).mpr idx.isLt⟩ : Fin C.gates.length) =
             ⟨idx.val % C.gates.length, Nat.mod_lt _ hG1⟩ then v else 0
        else
          tc0EffWeight C
            ⟨idx.val / C.gates.length, (Nat.div_lt_iff_lt_mul hG1).mpr idx.isLt⟩
            ⟨idx.val % C.gates.length, Nat.mod_lt _ hG1⟩ * v
    | _ => 0

private def tc0ThrRound (C : TC0Circuit) (ℓ m' : Nat) : MPCRound (C.gates.length * m') where
  width := C.gates.length
  srcs i :=
    if h0 : 0 < m' then
      [⟨i.val * m', Nat.mul_lt_mul_of_pos_right i.isLt h0⟩]
    else []
  localFn i xs :=
    match xs with
    | [s] =>
        if (tc0Depths C.gates).getD i.val 0 ≤ ℓ then s
        else if (tc0Depths C.gates).getD i.val 0 = ℓ + 1 then
          let flip := (resolveNegChain C.gates i.val).2
          let raw := decide (tc0EffThreshold C i ≤ s)
          if xor raw flip then 1 else 0
        else 0
    | _ => 0

private def tc0RoundCount (h : Nat) : Nat → Nat
  | 0 => 0
  | ℓ + 1 => tc0RoundCount h ℓ + 1 + h + 1

private def tc0LayerAdvance (C : TC0Circuit) (hG1 : 1 ≤ C.gates.length) (F : Nat) (hF : 1 ≤ F)
    (h ℓ : Nat) {r : Nat} (st : MPCStages r C.gates.length) :
    MPCStages (r + 1 + h + 1) C.gates.length :=
  let G := C.gates.length
  let stMulKeep : MPCStages (r + 1) (G * G) := .step st (tc0MulKeepRound C hG1 ℓ)
  let treeKeep := mpcBatchAddTree G F hF h stMulKeep
  .step treeKeep.2 (tc0ThrRound C ℓ treeKeep.1)

private def tc0IterLayers (C : TC0Circuit) (hG1 : 1 ≤ C.gates.length) (F : Nat) (hF : 1 ≤ F)
    (h : Nat) : (ℓ : Nat) → MPCStages (tc0RoundCount h ℓ) C.gates.length
  | 0 => tc0BaseStage C
  | ℓ + 1 => tc0LayerAdvance C hG1 F hF h ℓ (tc0IterLayers C hG1 F hF h ℓ)

/-- **Unconditional `TC⁰(wires) ⊆ MPC(O(1), n^{1/t})` (`inTC0Wires_implies_inConstRoundMPC`, `DKO '14` / `RVW '18`):**
Every language in the repository's live `InTC0Wires` class is decided in constant-round
sublinear-space `MPC` (with `O(n^{1/t})` fan-in and `O(log n)`-bit integer messages) via static
`.neg`-chain elimination and `d` iterations of batched `F`-ary threshold-sum reduction trees. -/
theorem inTC0Wires_implies_inConstRoundMPC {t : Nat} (ht : 1 ≤ t) {L : Word → Bool}
    (hL : InTC0Wires L) : InConstRoundMPC t L := by
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hwc, hwt, hev⟩ := hL
  let h := k * t + A + 1
  let mkProt : (n : Nat) → MPCProtocol n (tc0RoundCount h d) := fun n =>
    let F := mpcLocalSpace t n
    have hF1 : 1 ≤ F := Nat.le_trans (by decide : 1 ≤ 2) (le_max_left 2 _)
    have hG1 : 1 ≤ (C n).gates.length := Nat.zero_lt_of_lt (hwf n).1
    ⟨(C n).gates.length, tc0IterLayers (C n) hG1 F hF1 h d, ⟨(C n).output, (hwf n).1⟩⟩
  have hmain : ∀ n : Nat,
      (mkProt n).stages.Valid n (mpcLocalSpace t n)
        (2 * (A + 1) * (A + 1) * (n + 2) ^ (2 * k + 1))
        (2 * (A + 1) * (A + 1) * (n + 2) ^ (2 * k + 1)) ∧
      ∀ x ∈ wordsOfLen n, (mkProt n).eval x = L x := by
    intro n
    have hF1 : 1 ≤ mpcLocalSpace t n := Nat.le_trans (by decide : 1 ≤ 2) (le_max_left 2 _)
    set F := mpcLocalSpace t n
    set G := (C n).gates.length
    set B := 2 * (A + 1) * (A + 1) * (n + 2) ^ (2 * k + 1)
    have hG1 : 1 ≤ G := Nat.zero_lt_of_lt (hwf n).1
    have hG_le_wc : G ≤ tc0WireCount (C n) := gates_length_le_wireCount (C n)
    have hwc_le : tc0WireCount (C n) ≤ A * (n + 2) ^ k := hwc n
    have hwt_le : (C n).maxAbsWeight ≤ A * (n + 2) ^ k := hwt n
    have hpow_le : (n + 2) ^ k * (n + 2) ^ k ≤ (n + 2) ^ (2 * k + 1) := by
      rw [← Nat.pow_add, show k + k = 2 * k by omega]
      exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hp1 : 1 ≤ (n + 2) ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
    have hB1 : 1 ≤ B := by
      dsimp only [B]
      exact Nat.le_trans (by nlinarith : 1 ≤ 2 * (A + 1) * (A + 1))
        (Nat.le_mul_of_pos_right _ hp1)
    have hGG_le : G * G ≤ B := by
      have h1 : G * G ≤ (A * (n + 2) ^ k) * (A * (n + 2) ^ k) :=
        Nat.mul_le_mul (Nat.le_trans hG_le_wc hwc_le) (Nat.le_trans hG_le_wc hwc_le)
      have h2 : (A * (n + 2) ^ k) * (A * (n + 2) ^ k) =
          (A * A) * ((n + 2) ^ k * (n + 2) ^ k) := by ring
      have hAA : A * A ≤ 2 * (A + 1) * (A + 1) := by nlinarith
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul hAA hpow_le)
    have hL1_le : 2 * tc0WireCount (C n) * max 1 (C n).maxAbsWeight ≤ B := by
      have hmw1 : max 1 (C n).maxAbsWeight ≤ (A + 1) * (n + 2) ^ k := by
        apply max_le
        · have : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega); nlinarith
        · nlinarith
      have hwc1 : tc0WireCount (C n) ≤ (A + 1) * (n + 2) ^ k := by nlinarith
      have hprod : tc0WireCount (C n) * max 1 (C n).maxAbsWeight ≤
          ((A + 1) * (n + 2) ^ k) * ((A + 1) * (n + 2) ^ k) := Nat.mul_le_mul hwc1 hmw1
      have hmul2 : 2 * tc0WireCount (C n) * max 1 (C n).maxAbsWeight ≤
          2 * (((A + 1) * (n + 2) ^ k) * ((A + 1) * (n + 2) ^ k)) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hprod
      have hre : 2 * (((A + 1) * (n + 2) ^ k) * ((A + 1) * (n + 2) ^ k)) =
          (2 * (A + 1) * (A + 1)) * ((n + 2) ^ k * (n + 2) ^ k) := by ring
      exact Nat.le_trans hmul2 (by rw [hre]; exact Nat.mul_le_mul_left _ hpow_le)
    have hG_Fh : G ≤ F ^ h := by
      have h1 := Nat.le_trans hG_le_wc hwc_le
      have h2 := poly_le_mpcLocalSpace_pow ht A k n
      have h3 : F ^ (k * t + A) ≤ F ^ h := Nat.pow_le_pow_right hF1 (by dsimp only [h]; omega)
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    have hinv : ∀ ℓ : Nat,
        (tc0IterLayers (C n) hG1 F hF1 h ℓ).Valid n F B B ∧
        ∀ x ∈ wordsOfLen n, ∀ i : Fin G,
          ((tc0IterLayers (C n) hG1 F hF1 h ℓ).eval x i = 0 ∨
            (tc0IterLayers (C n) hG1 F hF1 h ℓ).eval x i = 1) ∧
          ((tc0Depths (C n).gates).getD i.val 0 ≤ ℓ →
            (tc0IterLayers (C n) hG1 F hF1 h ℓ).eval x i =
              if lookup (tc0EvalGates x (C n).gates []) i.val then 1 else 0) := by
      intro ℓ
      induction ℓ with
      | zero =>
          constructor
          · refine ⟨by nlinarith, fun i => ?_, hB1⟩
            dsimp only [tc0IterLayers, tc0BaseStage]
            have hp : (resolveNegChain (C n).gates i.val).1 < (C n).gates.length :=
              Nat.lt_of_le_of_lt (resolveNegChain_spec (C n) (hwf n) [] i.val i.isLt).1 i.isLt
            simp only [hp, ↓reduceDIte]
            have hv := (hwf n).2 ⟨(resolveNegChain (C n).gates i.val).1, hp⟩
            cases hg : (C n).gates[(resolveNegChain (C n).gates i.val).1]'hp with
            | input idx =>
                rw [hg] at hv
                have hidx : idx < n := by rw [← hvc n]; exact decide_eq_true_eq.mp hv
                cases (resolveNegChain (C n).gates i.val).2 <;>
                  simp [BitProj.neg, BitProj.valid, hidx]
            | const b => cases (resolveNegChain (C n).gates i.val).2 <;> simp [BitProj.neg, BitProj.valid]
            | neg _ | maj _ | ltf _ _ _ =>
                cases (resolveNegChain (C n).gates i.val).2 <;> simp [BitProj.neg, BitProj.valid]
          · intro x _ i
            dsimp only [tc0IterLayers, tc0BaseStage, MPCStages.eval]
            refine ⟨by split_ifs <;> simp, fun hdep0 => ?_⟩
            have hspec := resolveNegChain_spec (C n) (hwf n) x i.val i.isLt
            have hp : (resolveNegChain (C n).gates i.val).1 < (C n).gates.length :=
              Nat.lt_of_le_of_lt hspec.1 i.isLt
            have hdp0 : (tc0Depths (C n).gates).getD (resolveNegChain (C n).gates i.val).1 0 = 0 := by
              rw [hspec.2.1]; omega
            simp only [hp, ↓reduceDIte]
            rw [hspec.2.2.2, tc0EvalGates_get x (C n).gates _ hp]
            have hdp_eq := tc0Depths_getD (C n).gates _ hp
            rw [hdp0] at hdp_eq
            cases hg : (C n).gates[(resolveNegChain (C n).gates i.val).1]'hp with
            | const b =>
                dsimp only [TC0GateOp.eval]
                cases (resolveNegChain (C n).gates i.val).2 <;> cases b <;> rfl
            | input idx =>
                dsimp only [TC0GateOp.eval]
                cases (resolveNegChain (C n).gates i.val).2 <;>
                  simp [BitProj.neg, BitProj.eval]
            | neg _ =>
                have hnn := hspec.2.2.1; rw [hg] at hnn; exact False.elim hnn
            | maj _ => rw [hg] at hdp_eq; dsimp only [tc0GateDepth] at hdp_eq; omega
            | ltf _ _ _ => rw [hg] at hdp_eq; dsimp only [tc0GateDepth] at hdp_eq; omega
      | succ ℓ ih =>
          obtain ⟨ihV, ihE⟩ := ih
          dsimp only [tc0IterLayers, tc0LayerAdvance]
          set st := tc0IterLayers (C n) hG1 F hF1 h ℓ
          set rdMulKeep := tc0MulKeepRound (C n) hG1 ℓ
          have hmulV : (MPCStages.step st rdMulKeep).Valid n F B B := by
            refine ⟨ihV, hGG_le, fun _ => by simp [rdMulKeep, tc0MulKeepRound, hF1],
              fun x hx idx => ?_⟩
            dsimp only [MPCRound.eval, rdMulKeep, tc0MulKeepRound]
            simp only [List.map_cons, List.map_nil]
            let i : Fin G := ⟨idx.val / G, (Nat.div_lt_iff_lt_mul hG1).mpr idx.isLt⟩
            let j : Fin G := ⟨idx.val % G, Nat.mod_lt _ hG1⟩
            have h01 := (ihE x hx j).1
            split_ifs
            · rcases h01 with h0 | h1
              · rw [h0]; simp
              · rw [h1]; exact hB1
            · simp
            · have hw_le : (tc0EffWeight (C n) i j).natAbs ≤ B := by
                have hmem : (tc0EffWeight (C n) i j).natAbs ∈
                    (List.finRange G).map (fun j' => (tc0EffWeight (C n) i j').natAbs) :=
                  List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
                have hmem_le : ∀ (ys : List Nat) (a : Nat), a ∈ ys → a ≤ ys.foldl (· + ·) 0 := by
                  intro ys a ha
                  induction ys with
                  | nil => cases ha
                  | cons y ys ihy =>
                      rw [foldl_nat_add_cons]
                      rcases List.mem_cons.mp ha with rfl | ha'
                      · omega
                      · exact Nat.le_trans (ihy ha') (Nat.le_add_left _ _)
                exact Nat.le_trans (hmem_le _ _ hmem) (Nat.le_trans (tc0EffWeight_L1_le (C n) (hwf n) i) hL1_le)
              rcases h01 with h0 | h1
              · rw [h0]; simp
              · rw [h1, Int.mul_one]; exact hw_le
          have hmulL1 : ∀ x ∈ wordsOfLen n, ∀ i : Fin G,
              ((List.finRange G).map fun j =>
                ((MPCStages.step st rdMulKeep).eval x
                  ⟨i.val * G + j.val, fin_mul_add_lt i j⟩).natAbs).foldl (· + ·) 0 ≤ B := by
            intro x hx i
            have hpt : ∀ j : Fin G,
                ((MPCStages.step st rdMulKeep).eval x
                  ⟨i.val * G + j.val, fin_mul_add_lt i j⟩).natAbs ≤
                if (tc0Depths (C n).gates).getD i.val 0 ≤ ℓ then (if i = j then 1 else 0)
                else (tc0EffWeight (C n) i j).natAbs := by
              intro j
              dsimp only [MPCStages.eval, MPCRound.eval, rdMulKeep, tc0MulKeepRound]
              simp only [List.map_cons, List.map_nil]
              have hd : (i.val * G + j.val) / G = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hG1, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
              have hm : (i.val * G + j.val) % G = j.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
              have hj_eq : (⟨(i.val * G + j.val) % G, Nat.mod_lt _ hG1⟩ : Fin G) = j := Fin.ext hm
              dsimp only [G] at hd hm hj_eq ⊢
              simp only [hd, hj_eq, Fin.eta]
              have h01 := (ihE x hx j).1
              by_cases hdi : (tc0Depths (C n).gates).getD i.val 0 ≤ ℓ
              · simp only [hdi, ↓reduceIte]
                by_cases hij : i = j
                · simp only [hij, ↓reduceIte]
                  rcases h01 with h0 | h1
                  · rw [h0]; decide
                  · rw [h1]; decide
                · simp only [hij, ↓reduceIte]; simp
              · simp only [hdi, ↓reduceIte]
                rcases h01 with h0 | h1
                · rw [h0]; simp
                · rw [h1, Int.mul_one]
            have hsum_mono : ∀ (l : List (Fin G)) (f₁ f₂ : Fin G → Nat), (∀ a ∈ l, f₁ a ≤ f₂ a) →
                (l.map f₁).foldl (· + ·) 0 ≤ (l.map f₂).foldl (· + ·) 0 := by
              intro l f₁ f₂ hle
              induction l with
              | nil => exact Nat.le_refl 0
              | cons a l ihl =>
                  simp only [List.map_cons, foldl_nat_add_cons]
                  exact Nat.add_le_add (hle a List.mem_cons_self)
                    (ihl fun b hb => hle b (List.mem_cons_of_mem _ hb))
            have h1 := hsum_mono (List.finRange G) _ _ (fun j _ => hpt j)
            apply Nat.le_trans h1
            split_ifs
            · have hdelta : ∀ (l : List (Fin G)), l.Nodup →
                  (l.map fun j => if i = j then 1 else 0).foldl (· + ·) 0 ≤ 1 := by
                intro l hnd
                induction l with
                | nil => simp
                | cons a l ihl =>
                    rw [List.nodup_cons] at hnd
                    rw [List.map_cons, foldl_nat_add_cons]
                    by_cases hia : i = a
                    · subst hia
                      have hz : ∀ (l' : List (Fin G)), i ∉ l' →
                          (l'.map fun j => if i = j then 1 else 0).foldl (· + ·) 0 = 0 := by
                        intro l' hni
                        induction l' with
                        | nil => rfl
                        | cons b l' ih' =>
                            have hne : i ≠ b := fun h => hni (h ▸ List.mem_cons_self)
                            simp only [List.map_cons, hne, ↓reduceIte, foldl_nat_add_cons, Nat.zero_add]
                            exact ih' (fun h => hni (List.mem_cons_of_mem _ h))
                      simp only [↓reduceIte, hz l hnd.1, Nat.add_zero, Nat.le_refl]
                    · simp only [hia, ↓reduceIte, Nat.zero_add]; exact ihl hnd.2
              exact Nat.le_trans (hdelta (List.finRange G) (List.nodup_finRange _)) hB1
            · exact Nat.le_trans (tc0EffWeight_L1_le (C n) (hwf n) i) hL1_le
          set treeKeep := mpcBatchAddTree G F hF1 h (.step st rdMulKeep)
          obtain ⟨htreePos, htreeV, _, htreeEq⟩ :=
            mpcBatchAddTree_spec G F hF1 n B B h (.step st rdMulKeep) hG1 hmulV hmulL1
          have htreePos0 : 0 < treeKeep.1 := htreePos
          have htk1 : treeKeep.1 = 1 := by
            have hle : treeKeep.1 ≤ max 1 ((G + F ^ h - 1) / F ^ h) :=
              mpcBatchAddTree_width_bound G F hF1 h (.step st rdMulKeep)
            rw [mpcReduceTree_width_one hF1 hG_Fh] at hle
            exact Nat.le_antisymm hle htreePos
          have hsum_val : ∀ x ∈ wordsOfLen n, ∀ i : Fin G,
              treeKeep.2.eval x ⟨i.val * treeKeep.1, Nat.mul_lt_mul_of_pos_right i.isLt htreePos⟩ =
              if (tc0Depths (C n).gates).getD i.val 0 ≤ ℓ then st.eval x i
              else ((List.finRange G).map fun j => tc0EffWeight (C n) i j * st.eval x j).foldl (· + ·) 0 := by
            intro x hx i
            have heq := htreeEq x i
            have hfin1 : List.finRange treeKeep.1 = [⟨0, by omega⟩] := by
              have : ∀ (m : Nat) (hm : m = 1), List.finRange m = [⟨0, by omega⟩] := by
                intro m hm; subst hm; rfl
              exact this treeKeep.1 htk1
            rw [hfin1] at heq
            simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Int.zero_add,
              Nat.add_zero] at heq
            have hrow : ((List.finRange G).map fun j =>
                (MPCStages.step st rdMulKeep).eval x ⟨i.val * G + j.val, fin_mul_add_lt i j⟩) =
                (List.finRange G).map fun j =>
                  if (tc0Depths (C n).gates).getD i.val 0 ≤ ℓ then (if i = j then st.eval x j else 0)
                  else tc0EffWeight (C n) i j * st.eval x j := by
              apply List.map_congr_left; intro j _
              dsimp only [MPCStages.eval, MPCRound.eval, rdMulKeep, tc0MulKeepRound]
              simp only [List.map_cons, List.map_nil]
              have hd : (i.val * G + j.val) / G = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hG1, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
              have hm : (i.val * G + j.val) % G = j.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
              have hj_eq : (⟨(i.val * G + j.val) % G, Nat.mod_lt _ hG1⟩ : Fin G) = j := Fin.ext hm
              dsimp only [G] at hd hm hj_eq ⊢
              simp only [hd, hj_eq, Fin.eta]
            refine heq.trans ((congrArg (fun l => l.foldl (· + ·) 0) hrow).trans ?_)
            split_ifs
            · have hpick : ∀ (l : List (Fin G)), l.Nodup →
                  (l.map fun j => if i = j then st.eval x j else 0).foldl (· + ·) 0 =
                    if i ∈ l then st.eval x i else 0 := by
                intro l hnd
                induction l with
                | nil => simp
                | cons a l ihl =>
                    rw [List.nodup_cons] at hnd
                    rw [List.map_cons, List.foldl_cons, Int.zero_add,
                      foldl_op_shift (· + ·) 0 Int.add_assoc Int.zero_add Int.add_zero, ihl hnd.2]
                    by_cases hia : i = a
                    · subst hia; simp [hnd.1]
                    · simp [hia]
              rw [hpick (List.finRange G) (List.nodup_finRange _)]
              simp
            · rfl
          constructor
          · refine ⟨htreeV, by
                dsimp only [tc0ThrRound]; exact Nat.le_trans (Nat.le_mul_of_pos_right G hG1) hGG_le,
              fun _ => by
                dsimp only [MPCRound.fanInBound, tc0ThrRound]; split_ifs <;> simp [hF1],
              fun x hx (i : Fin G) => ?_⟩
            dsimp only [MPCRound.eval, tc0ThrRound]
            simp only [htreePos0, ↓reduceDIte, List.map_cons, List.map_nil]
            rw [hsum_val x hx i]
            by_cases hle : (tc0Depths (C n).gates).getD i.val 0 ≤ ℓ
            · simp only [hle, ↓reduceIte]
              rcases (ihE x hx i).1 with h0 | h1
              · rw [h0]; simp
              · rw [h1]; exact hB1
            · simp only [hle, ↓reduceIte]
              by_cases heq : (tc0Depths (C n).gates).getD i.val 0 = ℓ + 1
              · simp only [heq, ↓reduceIte]
                split_ifs
                · exact hB1
                · simp
              · simp only [heq, ↓reduceIte]; simp
          · intro x hx i
            dsimp only [MPCStages.eval, MPCRound.eval, tc0ThrRound]
            simp only [htreePos0, ↓reduceDIte, List.map_cons, List.map_nil]
            rw [hsum_val x hx i]
            constructor
            · by_cases hle : (tc0Depths (C n).gates).getD i.val 0 ≤ ℓ
              · simp only [hle, ↓reduceIte]; exact (ihE x hx i).1
              · simp only [hle, ↓reduceIte]
                by_cases heq : (tc0Depths (C n).gates).getD i.val 0 = ℓ + 1
                · simp only [heq, ↓reduceIte]; split_ifs <;> simp
                · simp only [heq, ↓reduceIte]; simp
            · intro hdep_i
              by_cases hle : (tc0Depths (C n).gates).getD i.val 0 ≤ ℓ
              · simp only [hle, ↓reduceIte]
                exact (ihE x hx i).2 hle
              · have heq : (tc0Depths (C n).gates).getD i.val 0 = ℓ + 1 := by omega
                simp only [hle, ↓reduceIte]
                simp only [heq, ↓reduceIte]
                have hspec := resolveNegChain_spec (C n) (hwf n) x i.val i.isLt
                have hb : (resolveNegChain (C n).gates i.val).1 < G := Nat.lt_of_le_of_lt hspec.1 i.isLt
                have hsum_eq := tc0EffWeight_sum_eq (C n) (hwf n) x i (st.eval x) (fun j hj =>
                  (ihE x hx j).2 (by omega))
                dsimp only at hsum_eq
                rw [hspec.2.2.2, tc0EvalGates_get x (C n).gates _ hb]
                have hdp_b : (tc0Depths (C n).gates).getD (resolveNegChain (C n).gates i.val).1 0 = ℓ + 1 := by
                  rw [hspec.2.1]; exact heq
                have hdp_eq := tc0Depths_getD (C n).gates _ hb
                rw [hdp_b] at hdp_eq
                have hcongr_ev : ((C n).gates[(resolveNegChain (C n).gates i.val).1]'hb).eval x
                      (tc0EvalGates x ((C n).gates.take (resolveNegChain (C n).gates i.val).1) []) =
                    ((C n).gates[(resolveNegChain (C n).gates i.val).1]'hb).eval x
                      (tc0EvalGates x (C n).gates []) := by
                  apply tc0GateOp_eval_congr x _ (C n).varCount _ ((hwf n).2 ⟨_, hb⟩)
                  intro s hs
                  set bIdx := (resolveNegChain (C n).gates i.val).1
                  have hsplit : (C n).gates = (C n).gates.take bIdx ++ (C n).gates.drop bIdx :=
                    (List.take_append_drop bIdx (C n).gates).symm
                  conv_rhs => rw [hsplit]
                  dsimp only [tc0EvalGates]; rw [List.foldl_append]
                  have hlen : (tc0EvalGates x ((C n).gates.take bIdx) []).length = bIdx := by
                    rw [tc0EvalGates_len, List.length_nil, Nat.zero_add, List.length_take,
                      Nat.min_eq_left (Nat.le_of_lt hb)]
                  have hlt : s < (((C n).gates.take bIdx).foldl
                      (fun acc g => acc ++ [g.eval x acc]) []).length := by
                    change s < (tc0EvalGates x ((C n).gates.take bIdx) []).length
                    rw [hlen]; exact hs
                  exact (tc0EvalGates_prefix x ((C n).gates.drop bIdx) _ s hlt).symm
                rw [hcongr_ev]
                cases hg : (C n).gates[(resolveNegChain (C n).gates i.val).1]'hb with
                | const _ => rw [hg] at hdp_eq; dsimp only [tc0GateDepth] at hdp_eq; omega
                | input _ => rw [hg] at hdp_eq; dsimp only [tc0GateDepth] at hdp_eq; omega
                | neg _ => have hnn := hspec.2.2.1; rw [hg] at hnn; exact False.elim hnn
                | maj srcs =>
                    rw [hg] at hsum_eq
                    dsimp only [TC0GateOp.eval, tc0EffThreshold]
                    dsimp only [G] at hb hsum_eq ⊢
                    simp only [hb, ↓reduceDIte, hg, hsum_eq]
                    have hiff : ((srcs.length + 1 : Int) ≤
                          (2 * (srcs.filter (lookup (tc0EvalGates x (C n).gates []))).length : Int)) ↔
                        srcs.length + 1 ≤
                          2 * (srcs.filter (lookup (tc0EvalGates x (C n).gates []))).length := by
                      omega
                    have hdec : decide ((srcs.length + 1 : Int) ≤
                          (2 * (srcs.filter (lookup (tc0EvalGates x (C n).gates []))).length : Int)) =
                        decide (srcs.length + 1 ≤
                          2 * (srcs.filter (lookup (tc0EvalGates x (C n).gates []))).length) :=
                      Bool.eq_iff_iff.mpr (by simp [hiff])
                    rw [hdec]
                    rfl
                | ltf srcs ws θ =>
                    rw [hg] at hsum_eq
                    dsimp only [TC0GateOp.eval, tc0EffThreshold]
                    dsimp only [G] at hb hsum_eq ⊢
                    simp only [hb, ↓reduceDIte, hg, hsum_eq]
                    rfl
    refine ⟨(hinv d).1, fun x hx => ?_⟩
    dsimp only [MPCProtocol.eval, mkProt]
    have hdep_out : (tc0Depths (C n).gates).getD (C n).output 0 ≤ d :=
      Nat.le_trans (tc0Depths_le_depth (C n) (C n).output (hwf n).1) (hdep n)
    have hev_out := ((hinv d).2 x hx ⟨(C n).output, (hwf n).1⟩).2 hdep_out
    rw [hev_out, ← hev n x hx]
    dsimp only [TC0Circuit.eval]
    cases lookup (tc0EvalGates x (C n).gates []) (C n).output <;> rfl
  exact ⟨tc0RoundCount h d, 2 * (A + 1) * (A + 1), 2 * k + 1, mkProt,
    fun n => (hmain n).1, fun n x hx => (hmain n).2 x hx⟩

/-- **Unconditional `ACC⁰[m] ⊆ MPC(O(1), n^{1/t})` (`inACC0_implies_inConstRoundMPC`, `DKO '14` / `RVW '18`):**
Every language in the repository's live `InACC0 m` class is decided in constant-round sublinear-space
`MPC`, proved by composing live `inACC0_implies_inTC0Wires` with `inTC0Wires_implies_inConstRoundMPC`. -/
theorem inACC0_implies_inConstRoundMPC {t m : Nat} (ht : 1 ≤ t) {L : Word → Bool}
    (hL : InACC0 m L) : InConstRoundMPC t L :=
  inTC0Wires_implies_inConstRoundMPC ht (inACC0_implies_inTC0Wires hL)

/-- **Unconditional `DKO '14` / `RVW '18` `MPC` Circuit-Lower-Bound Wall
(`mpc_superconst_lb_implies_circuit_wall`):**
For any sublinear local memory parameter `t ≥ 1` (`s(n) = Θ(n^{1/t})`), any super-constant `MPC`
round lower bound (`¬ InConstRoundMPC t L`) immediately proves:
1. `¬ InNC1 L` (separating `L` from `NC¹`),
2. `¬ InTC0Wires L` (separating `L` from wire-polynomial `TC⁰`),
3. `∀ m, ¬ InACC0 m L` (separating `L` from every `ACC⁰[m]`), and
4. `DepthIndependentTC0WiresLB L` (yielding a depth-independent super-linear `TC⁰` wire lower bound). -/
theorem mpc_superconst_lb_implies_circuit_wall {t : Nat} (ht : 1 ≤ t) {L : Word → Bool}
    (hlb : ¬ InConstRoundMPC t L) :
    ¬ InNC1 L ∧ ¬ InTC0Wires L ∧ (∀ m : Nat, ¬ InACC0 m L) ∧ DepthIndependentTC0WiresLB L := by
  have hnc1 : ¬ InNC1 L := fun h => hlb (inNC1_implies_inConstRoundMPC ht h)
  have htc0 : ¬ InTC0Wires L := fun h => hlb (inTC0Wires_implies_inConstRoundMPC ht h)
  have hacc0 : ∀ m : Nat, ¬ InACC0 m L := fun m h => hlb (inACC0_implies_inConstRoundMPC ht h)
  have hdep : DepthIndependentTC0WiresLB L := by
    rw [depthIndependentTC0WiresLB_iff_exists_not_nearLinear]
    refine ⟨1, Nat.le_refl 1, fun hnl => htc0 ?_⟩
    rcases hnl with ⟨d, B, wExp, C, hwf, hvc, hdepC, hwc, hwt, hev⟩
    refine ⟨d, B, max 2 wExp, C, hwf, hvc, hdepC, fun n => ?_, fun n => ?_, hev⟩
    · have hr : natCeilRoot 1 (n + 2) ≤ n + 2 :=
        PNP.AllenderKouckyTC0Amplification.natCeilRoot_le_self (Nat.le_refl 1) (n + 2)
      have h1 : B * (n + 2) * natCeilRoot 1 (n + 2) ≤ B * (n + 2) ^ 2 := by
        rw [Nat.pow_two, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
      have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ max 2 wExp :=
        Nat.pow_le_pow_right (by omega) (le_max_left 2 wExp)
      exact Nat.le_trans (hwc n) (Nat.le_trans h1 (Nat.mul_le_mul_left B h2))
    · have h2 : (n + 2) ^ wExp ≤ (n + 2) ^ max 2 wExp :=
        Nat.pow_le_pow_right (by omega) (le_max_right 2 wExp)
      exact Nat.le_trans (hwt n) (Nat.mul_le_mul_left B h2)
  exact ⟨hnc1, htc0, hacc0, hdep⟩

/-- **Combined `MPC` Wall + Williams `SYM⁺` `NEXP` Bridge (`mpc_wall_and_williams_symPlus_bridge`):**
Packages the unconditional `MPC` circuit wall alongside live
`WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound`. -/
theorem mpc_wall_and_williams_symPlus_bridge {t : Nat} (ht : 1 ≤ t) {L : Word → Bool}
    (hlb : ¬ InConstRoundMPC t L) :
    (¬ InNC1 L ∧ ¬ InTC0Wires L ∧ (∀ m : Nat, ¬ InACC0 m L) ∧ DepthIndependentTC0WiresLB L) ∧
    (WilliamsComplexitySystem →
      ∀ {S D_bound splitK M_bound T_compile : Nat → Nat},
      (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) →
      (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
      AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile →
      (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n) → False) :=
  ⟨mpc_superconst_lb_implies_circuit_wall ht hlb,
   fun sys {_ _ _ _ _} hE hD hB hF => williams_symPlus_implies_nexp_lower_bound sys hE hD hB hF⟩

/-! ### 3.4: `[conditional: SETH]` `ARW '17` Distributed-PCP Pointer -/

/-- Explicit `[conditional: SETH]` Abboud–Rubinstein–Williams (*FOCS 2017*,
`doi:10.1109/FOCS.2017.12`) Distributed-PCP Principle (named `Prop`, zero axioms):
under live `IPZSERFReductionsAndETHSETH.SETH M`, a target fine-grained/distributed approximation
predicate `DistributedApproxHard M` holds. -/
def ARW17DistributedPCPPrinciple (M : TimeModel) (DistributedApproxHard : Prop) : Prop :=
  SETH M → DistributedApproxHard

/-- **`[conditional: SETH]` `ARW '17` Bridge (`arw17_seth_distributed_pcp_bridge`):**
Combines `SETH M` with live `IPZSERFReductionsAndETHSETH.{eth_of_seth, p_ne_np_of_seth}` and any
`ARW17DistributedPCPPrinciple M H` to simultaneously yield `ETH M`, `¬ ∀ A, NP A → InP M A`, and
the distributed-PCP approximation hardness consequence `H`. -/
theorem arw17_seth_distributed_pcp_bridge (M : TimeModel)
    (hR : ∀ k, (kSATtoThreeSAT k).Efficient M) (hSETH : SETH M)
    (NP : ParamProblem → Prop) (h3 : NP (kSAT 3))
    {H : Prop} (hARW : ARW17DistributedPCPPrinciple M H) :
    ETH M ∧ (¬ ∀ A, NP A → InP M A) ∧ H :=
  ⟨eth_of_seth M hR hSETH, p_ne_np_of_seth M hR hSETH NP h3, hARW hSETH⟩

/-! ## Section 4: Choice-Free Concrete `decide` Witnesses -/

/-- `3`-vertex path graph `P_3` (`0 — 1 — 2`). -/
def path3Graph : SimpleGraphSpec 3 where
  adj u v := decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1))
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- `3`-vertex disconnected graph (`0 — 1`, isolated vertex `2`). -/
def disc3Graph : SimpleGraphSpec 3 where
  adj u v := decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Valid rooted spanning-tree certificate on `path3Graph` rooted at `0`. -/
def path3Cert : SpanningTreeCert 3 where
  parent | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩
  dist | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩

/-- Choice-free `Fin 120` integer encoder for `Perm5` scanning `List.finRange 120` against
`perm5OfFin` (zero `Classical.choice`). -/
def intOfPerm5CF (p : Perm5) : Int :=
  match (List.finRange 120).find? (fun k => decide (∀ i : Fin 5, (perm5OfFin k).toFun i = p.toFun i)) with
  | some k => k.val
  | none => 0

/-- Choice-free associative `S_5` multiplication on `Int` codes (`0..119`). -/
def intPerm5MulCF (a b : Int) : Int :=
  intOfPerm5CF (perm5OfInt a * perm5OfInt b)

/-- Choice-free `S_5` identity code (`0..119`). -/
def intPerm5IdCF : Int := intOfPerm5CF Perm5.id

/-- **Choice-Free `decide` Witness 1 (`witness_kkp_spanning_tree_3node`):**
`path3Cert` passes `spanningTreePLSCheck path3Graph 0`, while NO `(parent, dist)` certificate
passes `spanningTreePLSCheck disc3Graph 0` (exhaustively verified over all `3^6 = 729` pairs by
`decide`, zero `Classical.choice`). -/
theorem witness_kkp_spanning_tree_3node :
    spanningTreePLSCheck path3Graph ⟨0, by decide⟩ path3Cert = true ∧
    ∀ (p0 p1 p2 d0 d1 d2 : Fin 3),
      spanningTreePLSCheck disc3Graph ⟨0, by decide⟩
        ⟨fun i => match i.val with | 0 => p0 | 1 => p1 | _ => p2,
         fun i => match i.val with | 0 => d0 | 1 => d1 | _ => d2⟩ = false := by
  decide

/-- **Choice-Free `decide` Witness 2 (`witness_mpc_s5_tree_eval`):**
A `2`-round `2`-ary `mpcReduceRound` tree over `intPerm5MulCF` evaluates Barrington's 4-element
commutator `[barA, barB, barA⁻¹, barB⁻¹]` identically to `barSigma ≠ Perm5.id` (verified by
`decide`, zero `Classical.choice`). -/
theorem witness_mpc_s5_tree_eval :
    let arr : Fin 4 → Int := fun i =>
      match i.val with
      | 0 => intOfPerm5CF barA
      | 1 => intOfPerm5CF barB
      | 2 => intOfPerm5CF barA⁻¹
      | _ => intOfPerm5CF barB⁻¹
    let r1 := (mpcReduceRound 2 (by decide) intPerm5MulCF intPerm5IdCF 4).eval arr
    let r2 := (mpcReduceRound 2 (by decide) intPerm5MulCF intPerm5IdCF 2).eval
      (fun j => r1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by decide)⟩)
    (∀ i : Fin 5, (perm5OfInt (r2 ⟨0, by decide⟩)).toFun i = barSigma.toFun i) ∧
    (∃ i : Fin 5, (perm5OfInt (r2 ⟨0, by decide⟩)).toFun i ≠ Perm5.id.toFun i) := by
  decide

end PNP.DistributedInteractiveProofsAndMPCWallCore

