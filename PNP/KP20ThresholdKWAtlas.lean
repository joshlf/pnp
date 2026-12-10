/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP20ExplicitMaj3AndThresholdTheorem
import PNP.Valiant84ShortMonotoneMajTheorem
import PNP.CommunicationLiftingGrandAtlas
import PNP.GrandBarrierSynthesis
import PNP.AlgebrizationBarrier

/-!
# Kozachinskiy–Podolskii (2020) Threshold & Multiparty KW Grand Atlas (`KP '20`)

Integrates the multiparty Karchmer–Wigderson characterization and explicit threshold-circuit
constructions of Alexander Kozachinskiy and Vladimir V. Podolskii,
*Multiparty Karchmer–Wigderson Games and Threshold Circuits*, *35th Computational Complexity
Conference (CCC 2020)*, LIPIcs Vol. 169, pp. 24:1–24:22, 2020,
`https://doi.org/10.4230/LIPIcs.CCC.2020.24`, `https://doi.org/10.48550/arXiv.2002.07444`,
ECCC `https://eccc.weizmann.ac.il/report/2020/017/`, with the repository's monotone formula,
communication-lifting, and complexity-barrier atlases:

1. **Concrete Kernel-Checked `{MAJ_3}` Witnesses (`MAJ_3` & `MAJ_5`):**
   - `concreteMaj3Formula3` (`8` truth-table checks on `Fin 3 → Bool`) and
     `concreteMaj5Formula` (`32` checks on `Fin 5 → Bool`), verified constructively in
     `concrete_maj3_witness`.
2. **Complete `KP '20` Theorem Suite (`KP20MultipartyKWThresholdSuite`):**
   - Structural characterizations `Propositions 4, 5, 10, 11, 14–16, 19`, completeness and
     communication-profile steps (`Lemmas 17, 18, 22`), depth equivalences (`Theorems 6 & 7`),
     effective symbolic `[k]^k`-array compilation (`Theorems 21 & 23`), explicit pair-partition and
     probabilistic `{MAJ_3}` majority compilation (`Lemmas 12 & 13`, `Theorems 1 & 2`), and general
     `THR^{kn+1}_{n+1}` computation over `{THR^{k+1}_2}` (`Corollary 20`, `Theorem 3`).
3. **Real-Exponent Liftings & Odd-Majority `MAJ_{2n+1}` Trilogy:**
   - Lifts the exact integer power inequalities (`s ^ 25 ≤ C ^ 25 * (2n - 1) ^ 68` and
     `s ^ 100 ≤ C ^ 100 * n ^ 159`) into real `rpow` bounds `O(n^{2.72})` and `O(n^{1.59})`.
   - Unifies `Valiant '84` (`O(n^{5.3})` fan-in-2 formulas, `strictMajorityFamily ∈ mNC¹`,
     `MAJ_3` gadget optimality, `stConn ∉ mNC¹`), `AKS '83` (`O(log n)`-depth `{MAJ_3}`
     formulas/circuits via `Theorem 1` + `Theorem 2`), and computable choice-free `Batcher`
     bitonic networks (`InMonotoneNCLevel 2`, `O(log² n)` `{MAJ_3}` formulas & `ThrCircuit`s),
     connecting tree-like `KW` depth (`kw_monotone_depth_iff`) to multiparty `Q_k`/`R_k` DAG
     depth (`Theorems 6 & 7`).
4. **`CommunicationLiftingGrandAtlas`, `Type 0` Complexity Anchors, & Three/Four-Barrier Synthesis:**
   - Unites the Peano-free communication-lifting stack, `Type 0` anchors
     (`SATCertificate.InP`, `SATCertificate.InNP`, `ConstructiveKarpLipton.InPPoly`), and
     relativization / natural-proofs / algebrization syntheses, culminating in a single capstone
     theorem isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

**Import hygiene.** This integration module introduces zero direct `Mathlib.*` imports,
re-using only transitive exports from `PNP.*`.
-/

set_option autoImplicit false

namespace PNP.KP20ThresholdKWAtlas

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula KWProtocol kw_monotone_depth_iff)
open PNP.MonotoneNCHierarchyCore (BoolFamily InMonotoneNCLevel)
open PNP.KP20DAGProtocolAndHypothesisCore
open PNP.KP20MultipartyKWThresholdEquivTheorem
open PNP.KP20ExplicitMaj3AndThresholdTheorem

/-! ## Section 1: Concrete Computable `{MAJ_3}` Witnesses & Majority Family Alignment -/

/-- Kernel-checked monotone `{MAJ_3}` formula for `MAJ_3` (`8` inputs). -/
def concreteMaj3Formula3 : ThrFormula 2 3 :=
  explicitMonoFormulaToMaj3 1
    (.or (.and (.var 0) (.var 1)) (.or (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2))))

/-- Kernel-checked monotone `{MAJ_3}` formula for `MAJ_5` (`32` inputs): built from
`S₂ = TH₂(x₁..x₄)` and `S₃ = TH₃(x₁..x₄)` via `MAJ₃(x₀, S₂, S₃) = MAJ₅`. -/
def concreteMaj5Formula : ThrFormula 2 5 :=
  let m3 (a b c : MonoFormula 5) : MonoFormula 5 :=
    .or (.and a b) (.or (.and a c) (.and b c))
  let s2 : MonoFormula 5 :=
    .or (.and (.or (.var 1) (.var 2)) (.or (.var 3) (.var 4)))
      (.or (.and (.var 1) (.var 2)) (.and (.var 3) (.var 4)))
  let s3 : MonoFormula 5 :=
    .or (.and (.and (.var 1) (.var 2)) (.or (.var 3) (.var 4)))
      (.and (.or (.var 1) (.var 2)) (.and (.var 3) (.var 4)))
  explicitMonoFormulaToMaj3 2 (m3 (.var 0) s2 s3)

/-- Kernel-checked witness verifying `concreteMaj3Formula3` matches `MAJ_3` on all `8` inputs
and `concreteMaj5Formula` matches `MAJ_5` on all `32` inputs (`Fin 3 → Bool`, `Fin 5 → Bool`),
together with exact evaluation checks. -/
theorem concrete_maj3_witness :
    concreteMaj3Formula3.IsMonotone ∧
    (∀ x : Assignment 3, concreteMaj3Formula3.eval x = thrGate 3 2 x) ∧
    (∀ b0 b1 b2 : Bool,
      concreteMaj3Formula3.eval (fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2) =
        maj3 (fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2)) ∧
    concreteMaj5Formula.IsMonotone ∧
    (∀ x : Assignment 5, concreteMaj5Formula.eval x = thrGate 5 3 x) := by
  have hF3 : ∀ x : Assignment 3,
      (MonoFormula.or (.and (.var 0) (.var 1))
        (.or (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2)))).eval x = thrGate 3 2 x := by
    intro x
    have hm := maj3_eq_and_or x
    have hmeq : maj3 x = thrGate 3 2 x := rfl
    rw [← hmeq, hm]
    simp only [MonoFormula.eval]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  have hsp3 := explicitMonoFormulaToMaj3_spec 1 _ hF3
  have hF5 : ∀ x : Assignment 5,
      (let m3 (a b c : MonoFormula 5) : MonoFormula 5 :=
        .or (.and a b) (.or (.and a c) (.and b c))
      let s2 : MonoFormula 5 :=
        .or (.and (.or (.var 1) (.var 2)) (.or (.var 3) (.var 4)))
          (.or (.and (.var 1) (.var 2)) (.and (.var 3) (.var 4)))
      let s3 : MonoFormula 5 :=
        .or (.and (.and (.var 1) (.var 2)) (.or (.var 3) (.var 4)))
          (.and (.or (.var 1) (.var 2)) (.and (.var 3) (.var 4)))
      m3 (.var 0) s2 s3).eval x = thrGate 5 3 x := by
    intro x
    have hcard : hammingWeight x =
        (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) +
        (if x 3 then 1 else 0) + (if x 4 then 1 else 0) := by
      unfold hammingWeight
      have hlist : (Finset.univ.filter (fun i : Fin 5 => x i = true)).card =
          ((List.finRange 5).filter (fun i : Fin 5 => x i = true)).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
        congr 1; ext i; simp
      rw [hlist, show List.finRange 5 = [0, 1, 2, 3, 4] by decide]
      simp only [List.filter_cons, List.filter_nil]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> rfl
    unfold thrGate
    rw [hcard]
    simp only [MonoFormula.eval]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> rfl
  have hsp5 := explicitMonoFormulaToMaj3_spec 2 _ hF5
  refine ⟨hsp3.1, hsp3.2.1, fun b0 b1 b2 => hsp3.2.1 _, hsp5.1, hsp5.2.1⟩

/-- Pointwise agreement between `thrGate m a` and `PNP.Valiant84.thresholdFn m a`. -/
theorem thrGate_eq_valiantThresholdFn (m a : Nat) (x : Assignment m) :
    thrGate m a x = PNP.Valiant84.thresholdFn m a x := by
  unfold thrGate hammingWeight PNP.Valiant84.thresholdFn PNP.Valiant84.hammingWeight
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]

/-- Exact extensional equality between the Batcher strict-majority family
`strictMajorityBoolFamily` (`thrGate m (m / 2 + 1)`) and Valiant's `strictMajorityFamily`. -/
theorem strictMajorityBoolFamily_eq_strictMajorityFamily :
    strictMajorityBoolFamily = PNP.Valiant84.strictMajorityFamily := by
  funext m x
  exact thrGate_eq_valiantThresholdFn m (m / 2 + 1) x

/-! ## Section 2: Complete `KP '20` Theorem Suite -/

/-- Master bundle of every formalized `KP '20` theorem: `Props 4, 5, 10, 11, 14–16, 19`,
`Lemmas 12, 13, 17, 18, 22`, `Cor 20`, and `Theorems 1, 2, 3, 6, 7, 21, 23`. -/
structure KP20MultipartyKWThresholdSuite : Prop where
  qk_in_rk : ∀ {k n : Nat} {f : Assignment n → Bool}, InQk k n f → InRk k n f
  selfDual_r2 : ∀ {n : Nat} {f : Assignment n → Bool}, IsSelfDualBool f → InRk 2 n f
  monotone_selfDual_q2 : ∀ {n : Nat} {f : Assignment n → Bool},
    IsMonotoneBool f → IsSelfDualBool f → InQk 2 n f
  thr_kn1_in_qk : ∀ k n : Nat, InQk k (k * n + 1) (thrGate (k * n + 1) (n + 1))
  prop4_qk : ∀ {k n : Nat} (_hk : 1 ≤ k) (_hn : 0 < n) (f : Assignment n → Bool),
    InQk k n f ↔ ∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f
  prop5_rk : ∀ {k n : Nat} (_hk : 1 ≤ k) (_hn : 0 < n) (f : Assignment n → Bool),
    InRk k n f ↔ ∃ C : ThrCircuit k n, C.LowerBounds f
  props10_11_a : ∀ {mode : GameMode} {k n : Nat} {S : HypStrategy k n} {f : Assignment n → Bool},
    S.IsWinning mode f → S.lightForm.ValidFor mode ∧ S.lightForm.LowerBounds f
  props10_11_b : ∀ {mode : GameMode} {k n : Nat} (C : ThrCircuit k n) {f : Assignment n → Bool},
    C.ValidFor mode → C.LowerBounds f → ∃ S : HypStrategy k n, S.lightForm = C ∧ S.IsWinning mode f
  prop14_qk_c2p : ∀ {k n : Nat} (hk : 1 ≤ k) (C : ThrCircuit k n) {f : Assignment n → Bool},
    C.IsMonotone → C.LowerBounds f →
      DagProtocol.ComputesQk ((circuitToProtocol C hk).mapOutput Prod.fst) f ∧
      ((circuitToProtocol C hk).mapOutput Prod.fst).light.dag.depthBound ≤ (k + 1) * k * C.depth
  prop15_rk_c2p : ∀ {k n : Nat} (hk : 1 ≤ k) (C : ThrCircuit k n) {f : Assignment n → Bool},
    C.LowerBounds f →
      DagProtocol.ComputesRk (circuitToProtocol C hk) f ∧
      (circuitToProtocol C hk).light.dag.depthBound ≤ (k + 1) * k * C.depth
  prop16_qk_p2c : ∀ {k n : Nat} (_hk : 1 ≤ k) (_hn : 0 < n)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool},
    DagProtocol.ComputesGame .qk π f →
      ∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f ∧
        C.depth ≤ kpPairCount k * min π.light.dag.depthBound π.light.dag.numNodes
  prop19_rk_p2c : ∀ {k n : Nat} (_hk : 1 ≤ k) (_hn : 0 < n)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool},
    DagProtocol.ComputesGame .rk π f →
      ∃ C : ThrCircuit k n, C.LowerBounds f ∧
        C.depth ≤ kpPairCount k * min π.light.dag.depthBound π.light.dag.numNodes
  lemma17_complete : ∀ {mode : GameMode} {k n m : Nat} (_hk : 1 ≤ k) (_hn : 0 < n)
    {π : DagProtocol k (Assignment n) (Fin n × Bool)} {f : Assignment n → Bool}
    (_hcomp : DagProtocol.ComputesGame mode π f)
    {Z : Assignment n → Prop} (_hZf : ∀ z, Z z → f z = false)
    {U : Fin m → Fin π.light.dag.numNodes} (_hUT : ∀ idx, π.light.dag.isTerminal (U idx) = true)
    {g : Assignment n → Fin k} (_hcompl : WeakComplete U g Z),
    ∃ l : Fin n × Bool, (match mode with | .qk => l.2 = false | .rk => True) ∧
      ∀ z, Z z → litEval l z = false
  lemma18_profile : ∀ {k n : Nat} (π : DagProtocol k (Assignment n) (Fin n × Bool))
    {xs : Fin k → Assignment n} {v : Fin π.light.dag.numNodes} {b : Bool},
    π.Visits xs v → π.light.dag.isTerminal v = false →
    commProfile π v (xs (π.light.owner v)) = b →
    π.Visits xs (π.light.dag.next v (bitOfProfile b))
  lemma22_array : ∀ {mode : GameMode} {k n : Nat}
    {π : DagProtocol k (Assignment n) (Fin n × Bool)} {f : Assignment n → Bool}
    (_hstrong : DagProtocol.StronglyComputesGame mode π f)
    {Z : Assignment n → Prop} (_hZf : ∀ z, Z z → f z = false)
    {M : Fin (kpDim k) → Fin π.light.dag.numNodes}
    (_hMT : π.light.dag.isTerminal (M (packVec k k (fun i => i))) = true)
    {g : (z : Assignment n) → Z z → Fin k} (_hcompl : StrongComplete M Z g),
    ∀ z, Z z →
      DagProtocol.LitAnswerOk mode (π.light.output (M (packVec k k (fun i => i)))) z
  theorem6_qk_equiv : ∀ {k n : Nat} (_hk : 2 ≤ k) (_hn : 0 < n) (f : Assignment n → Bool),
    (∀ d, (∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f ∧ C.depth ≤ d) →
      ∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
        DagProtocol.ComputesGame .qk π f ∧ π.light.dag.depthBound ≤ (k + 1) * k * d) ∧
    (∀ d, (∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
        DagProtocol.ComputesGame .qk π f ∧
        min π.light.dag.depthBound π.light.dag.numNodes ≤ d) →
      ∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f ∧ C.depth ≤ kpPairCount k * d)
  theorem7_rk_equiv : ∀ {k n : Nat} (_hk : 2 ≤ k) (_hn : 0 < n) (f : Assignment n → Bool),
    (∀ d, (∃ C : ThrCircuit k n, C.LowerBounds f ∧ C.depth ≤ d) →
      ∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
        DagProtocol.ComputesGame .rk π f ∧ π.light.dag.depthBound ≤ (k + 1) * k * d) ∧
    (∀ d, (∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
        DagProtocol.ComputesGame .rk π f ∧
        min π.light.dag.depthBound π.light.dag.numNodes ≤ d) →
      ∃ C : ThrCircuit k n, C.LowerBounds f ∧ C.depth ≤ kpPairCount k * d)
  theorem21_effective_qk : ∀ {k n : Nat} (hk : 1 ≤ k)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool},
    DagProtocol.StronglyComputesGame .qk π f →
      let C := compileProtocolLightToThrCircuit k n hk π.light
      C.IsMonotone ∧ C.LowerBounds f ∧
      C.depth ≤ (kpPairCount k + 1) * min π.light.dag.depthBound π.light.dag.numNodes ∧
      C.size ≤ 2 * (2 ^ kpPairCount k) * π.light.dag.numNodes ^ (k ^ k + 1)
  theorem23_effective_rk : ∀ {k n : Nat} (hk : 1 ≤ k)
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) {f : Assignment n → Bool},
    DagProtocol.StronglyComputesGame .rk π f →
      let C := compileProtocolLightToThrCircuit k n hk π.light
      C.LowerBounds f ∧
      C.depth ≤ (kpPairCount k + 1) * min π.light.dag.depthBound π.light.dag.numNodes ∧
      C.size ≤ 2 * (2 ^ kpPairCount k) * π.light.dag.numNodes ^ (k ^ k + 1)
  lemma12_pair_tree : ∀ (n : Nat) (hn : 1 ≤ n),
    let T := buildPairTree n hn
    T.depth ≤ 2 * Nat.log 2 (2 * n - 1) + 4 ∧
    T.leafCount ≤ 3 * (2 * n - 1) ^ 3 ∧
    T.leafCount ^ 25 ≤ 3 ^ 25 * (2 * n - 1) ^ 68 ∧
    ∀ (x : Assignment (2 * n + 1)) (f : Fin (2 * n + 1) → Fin (2 * n + 1) → Bool),
      (∃ k : Fin (2 * n + 1), x k = false) →
      (∀ i j : Fin (2 * n + 1), x i = false ∨ x j = false → f i j = false) →
      T.evalWith f = false
  theorem1_general_explicit : ∀ (n : Nat) (F : MonoFormula (2 * n + 1)),
    (∀ x : Assignment (2 * n + 1), F.eval x = thrGate (2 * n + 1) (n + 1) x) →
    let ψ := explicitMonoFormulaToMaj3 n F
    ψ.IsMonotone ∧
    (∀ x : Assignment (2 * n + 1), ψ.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
    (1 ≤ n →
      ψ.depth ≤ F.depth + 2 * Nat.log 2 (2 * n - 1) + 5 ∧
      ψ.nodeSize ≤ 18 * (2 * n - 1) ^ 3 * monoFormulaSize F ∧
      ψ.nodeSize ^ 25 ≤ (18 * monoFormulaSize F) ^ 25 * (2 * n - 1) ^ 68)
  lemma13_treeset : ∀ (n : Nat) (_hn : 1 ≤ n),
    let d := Nat.clog 2 n + 10
    (∀ x : Assignment (2 * n + 1), hammingWeight x ≤ n →
      3 * ((badTreeSet (2 * n + 1) d x).card : ℚ) / (Fintype.card (TreeSet (2 * n + 1) d) : ℚ) ≤
        ((3 : ℚ) / 4) ^ (2 ^ d) ∧
      ((3 : ℚ) / 4) ^ (2 ^ d) < ((1 : ℚ) / 2) ^ (2 * n + 1)) ∧
    ∃ D : TreeSet (2 * n + 1) d, ∀ x : Assignment (2 * n + 1),
      hammingWeight x ≤ n → D.eval x = false
  theorem2_sharp_maj3 : ∀ (n : Nat) (_hn : 1 ≤ n) (F : MonoFormula (2 * n + 1)),
    (∀ x : Assignment (2 * n + 1), F.eval x = thrGate (2 * n + 1) (n + 1) x) →
    ∃ ψ : ThrFormula 2 (2 * n + 1),
      ψ.IsMonotone ∧
      (∀ x : Assignment (2 * n + 1), ψ.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
      ψ.depth ≤ F.depth + Nat.clog 2 n + 11 ∧
      ψ.nodeSize ≤ 6 * 3 ^ 11 * monoFormulaSize F * 3 ^ (Nat.log 2 n) ∧
      ψ.nodeSize ≤ 6 * 3 ^ 11 * monoFormulaSize F * n ^ 2 ∧
      ψ.nodeSize ^ 100 ≤ (6 * 3 ^ 11 * monoFormulaSize F) ^ 100 * n ^ 159 ∧
      ∃ C : ThrCircuit 2 (2 * n + 1),
        C.IsMonotone ∧
        (∀ x : Assignment (2 * n + 1), C.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
        C.depth ≤ F.depth + Nat.clog 2 n + 11 ∧
        C.size ≤ 6 * 3 ^ 11 * monoFormulaSize F * 3 ^ (Nat.log 2 n)
  theorem1_aks83 : ∀ (n : Nat) (_hn : 1 ≤ n),
    let N := 2 * n + 1
    let d := PNP.AKS83LogDepthSortingTheorem.aksDepthConst
    ∃ ψ : ThrFormula 2 N,
      ψ.IsMonotone ∧
      (∀ x : Assignment N, ψ.eval x = thrGate N (n + 1) x) ∧
      ψ.depth ≤ d * (Nat.log 2 N + 1) + Nat.clog 2 n + 11 ∧
      ψ.nodeSize ≤ 6 * 3 ^ 11 * (2 ^ (d + 1) * N ^ d) * n ^ 2 ∧
      ∃ C : ThrCircuit 2 N,
        C.IsMonotone ∧
        (∀ x : Assignment N, C.eval x = thrGate N (n + 1) x) ∧
        C.depth ≤ d * (Nat.log 2 N + 1) + Nat.clog 2 n + 11 ∧
        C.size ≤ 6 * 3 ^ 11 * (2 ^ (d + 1) * N ^ d) * n ^ 2
  theorem1_batcher_dag : ∀ n : Nat,
    let C := batcherMaj3ThrCircuit n
    let logN := Nat.log 2 (2 * n + 3) + 1
    C.IsMonotone ∧
    (∀ x : Assignment (2 * n + 1), C.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
    C.depth ≤ (kpPairCount 2 + 1) * (4 * (Nat.log 2 (2 * n + 3)) ^ 2 + 4) ∧
    C.size ≤ 2 * 2 ^ kpPairCount 2 * (8 * logN ^ 2 * (2 * n + 3) + (2 * n + 1)) ^ 5
  cor20_thr_eq : ∀ (k n : Nat) (_hk : 1 ≤ k) (C : ThrCircuit k (k * n + 1)),
    C.IsMonotone → C.LowerBounds (thrGate (k * n + 1) (n + 1)) →
    ∀ z : Assignment (k * n + 1), C.eval z = thrGate (k * n + 1) (n + 1) z
  theorem3_thr_kn1_circuit : ∀ (k n : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n),
    let C := thrKn1ThrCircuit k n hk hn
    C.IsMonotone ∧
    (∀ z : Assignment (k * n + 1), C.eval z = thrGate (k * n + 1) (n + 1) z) ∧
    C.depth ≤ (kpPairCount k + 1) *
      ((Nat.clog 2 (k * n + 1) + 1) * (k * (Nat.clog 2 (n + 1) + 2) + 1)) ∧
    C.size ≤ 2 * 2 ^ kpPairCount k *
      ((k * n + 1) ^ 2 * k * (n + 1) ^ (2 * k + 2)) ^ (k ^ k + 1)

/-- Constructive witness bundling the complete `KP '20` theorem suite. -/
theorem kp20_multiparty_kw_and_threshold_suite : KP20MultipartyKWThresholdSuite where
  qk_in_rk := fun hf => inQk_subset_inRk hf
  selfDual_r2 := fun hsd => selfDual_in_R2 hsd
  monotone_selfDual_q2 := fun hm hsd => monotone_selfDual_in_Q2 hm hsd
  thr_kn1_in_qk := thr_kn1_n1_in_Qk
  prop4_qk := fun hk hn f => prop4_qk_iff hk hn f
  prop5_rk := fun hk hn f => prop5_rk_iff hk hn f
  props10_11_a := HypStrategy.lightForm_lowerBounds
  props10_11_b := HypStrategy.of_thrCircuit
  prop14_qk_c2p := prop14_qk_circuit_to_protocol
  prop15_rk_c2p := prop15_rk_circuit_to_protocol
  prop16_qk_p2c := prop16_qk_protocol_to_circuit
  prop19_rk_p2c := prop19_rk_protocol_to_circuit
  lemma17_complete := lemma17_complete_set_terminal
  lemma18_profile := lemma18_communication_profile_step
  lemma22_array := lemma22_complete_array_terminal
  theorem6_qk_equiv := theorem6_qk_depth_equivalence
  theorem7_rk_equiv := theorem7_rk_depth_equivalence
  theorem21_effective_qk := theorem21_effective_qk_protocol_to_circuit
  theorem23_effective_rk := theorem23_effective_rk_protocol_to_circuit
  lemma12_pair_tree := buildPairTree_spec
  theorem1_general_explicit := explicitMonoFormulaToMaj3_spec
  lemma13_treeset := lemma13_valiant_treeset_exists
  theorem2_sharp_maj3 := theorem2_sharp_maj3_from_monoFormula
  theorem1_aks83 := theorem1_aks83_maj3_log_depth
  theorem1_batcher_dag := batcherMaj3ThrCircuit_spec
  cor20_thr_eq := cor20_qk_circuit_lowerBound_thr_kn1_n1_eq
  theorem3_thr_kn1_circuit := theorem3_thr_kn1_n1_over_kp1_2

/-! ## Section 3: Real-Exponent Liftings & Odd-Majority `MAJ_{2n+1}` Trilogy -/

/-- Convert `s ^ 25 ≤ C ^ 25 * m ^ 68` into `(s : ℝ) ≤ (C : ℝ) * (m : ℝ) ^ ((68 : ℝ) / 25)`
(`O(n^{2.72})` matching `O(n^{2.71...})` from `Theorem 1`). -/
theorem real_rpow_68_25_of_pow25_le {s C m : Nat} (h : s ^ 25 ≤ C ^ 25 * m ^ 68) :
    (s : ℝ) ≤ (C : ℝ) * (m : ℝ) ^ ((68 : ℝ) / 25) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hreal : (s : ℝ) ^ 25 ≤ (C : ℝ) ^ 25 * (m : ℝ) ^ 68 := by exact_mod_cast h
  have hrhs0 : (0 : ℝ) ≤ (C : ℝ) * (m : ℝ) ^ ((68 : ℝ) / 25) := by positivity
  have hrhs25 : ((C : ℝ) * (m : ℝ) ^ ((68 : ℝ) / 25)) ^ (25 : Nat) =
      (C : ℝ) ^ 25 * (m : ℝ) ^ 68 := by
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((68 : ℝ) / 25)) 25, ← Real.rpow_mul hm0]
    norm_num
  have hle25 : (s : ℝ) ^ (25 : Nat) ≤ ((C : ℝ) * (m : ℝ) ^ ((68 : ℝ) / 25)) ^ (25 : Nat) := by
    rw [hrhs25]; exact hreal
  exact le_of_pow_le_pow_left₀ (by decide : (25 : Nat) ≠ 0) hrhs0 hle25

/-- Convert `s ^ 100 ≤ C ^ 100 * n ^ 159` into `(s : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((159 : ℝ) / 100)`
(`O(n^{1.59})` matching `O(n^{log_2 3})` from `Theorem 2`). -/
theorem real_rpow_159_100_of_pow100_le {s C n : Nat} (h : s ^ 100 ≤ C ^ 100 * n ^ 159) :
    (s : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((159 : ℝ) / 100) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hreal : (s : ℝ) ^ 100 ≤ (C : ℝ) ^ 100 * (n : ℝ) ^ 159 := by exact_mod_cast h
  have hrhs0 : (0 : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((159 : ℝ) / 100) := by positivity
  have hrhs100 : ((C : ℝ) * (n : ℝ) ^ ((159 : ℝ) / 100)) ^ (100 : Nat) =
      (C : ℝ) ^ 100 * (n : ℝ) ^ 159 := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((159 : ℝ) / 100)) 100, ← Real.rpow_mul hn0]
    norm_num
  have hle100 : (s : ℝ) ^ (100 : Nat) ≤ ((C : ℝ) * (n : ℝ) ^ ((159 : ℝ) / 100)) ^ (100 : Nat) := by
    rw [hrhs100]; exact hreal
  exact le_of_pow_le_pow_left₀ (by decide : (100 : Nat) ≠ 0) hrhs0 hle100

/-- Real-exponent `Theorem 1` size bound (`O(n^{2.72} · size(F))`) for `explicitMonoFormulaToMaj3`. -/
theorem theorem1_real_size_bound {n : Nat} (hn : 1 ≤ n) (F : MonoFormula (2 * n + 1))
    (hF : ∀ x : Assignment (2 * n + 1), F.eval x = thrGate (2 * n + 1) (n + 1) x) :
    ((explicitMonoFormulaToMaj3 n F).nodeSize : ℝ) ≤
      ((18 * monoFormulaSize F : Nat) : ℝ) * ((2 * n - 1 : Nat) : ℝ) ^ ((68 : ℝ) / 25) :=
  real_rpow_68_25_of_pow25_le ((explicitMonoFormulaToMaj3_spec n F hF).2.2 hn).2.2

/-- Real-exponent `Theorem 2` size bound (`O(n^{1.59} · size(F))`) matching `O(n^{log_2 3} · s)`. -/
theorem theorem2_real_size_bound {n : Nat} (hn : 1 ≤ n) (F : MonoFormula (2 * n + 1))
    (hF : ∀ x : Assignment (2 * n + 1), F.eval x = thrGate (2 * n + 1) (n + 1) x) :
    ∃ ψ : ThrFormula 2 (2 * n + 1),
      ψ.IsMonotone ∧
      (∀ x : Assignment (2 * n + 1), ψ.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
      ψ.depth ≤ F.depth + Nat.clog 2 n + 11 ∧
      (ψ.nodeSize : ℝ) ≤ ((6 * 3 ^ 11 * monoFormulaSize F : Nat) : ℝ) * (n : ℝ) ^ ((159 : ℝ) / 100) := by
  obtain ⟨ψ, hm, hev, hdep, _, _, h100, _⟩ := theorem2_sharp_maj3_from_monoFormula n hn F hF
  exact ⟨ψ, hm, hev, hdep, real_rpow_159_100_of_pow100_le h100⟩

/-- **Odd Majority `MAJ_{2n+1}` Trilogy (`AKS83` + `Valiant84` + `Batcher`) & `KW`/`KP` Bridge:**
combines:
1. `Valiant '84`: `O(log n)`-depth, `O(n^{5.3})`-leaf fan-in-2 formulas for strict odd majority,
   `strictMajorityBoolFamily ∈ InMonotoneNCLevel 1`, `MAJ ∈ mNC¹` vs `STCONN ∉ mNC¹`, and
   `valiant_vs_maj3_amplification_optimality`;
2. `AKS '83`: deterministic `O(log n)`-depth, `poly(n)`-size `{MAJ_3}` formula and circuit for
   `MAJ_{2n+1}` (`Theorem 1` / `Theorem 2`);
3. Computable choice-free `Batcher`: `strictMajorityBoolFamily ∈ InMonotoneNCLevel 2` alongside
   explicit `O(log² n)`-depth `{MAJ_3}` formulas (`batcherMaj3Formula`) and `ThrCircuit`s
   (`batcherMaj3ThrCircuit`), plus concrete `MAJ_3`/`MAJ_5` witnesses;
4. Tree-like `KW` (`kw_monotone_depth_iff`) vs multiparty `Q_k`/`R_k` DAG depth equivalence
   (`Theorems 6 & 7`). -/
theorem kp20_odd_majority_trilogy :
    -- (1) Valiant '84: `mNC¹` (`O(n^{5.3})` leaves), live separation vs STCONN, & optimality:
    ((∀ n : Nat,
        ∃ φ : PNP.Valiant84.MonoFormula (2 * n + 1),
          (∀ x : Assignment (2 * n + 1), φ.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
          φ.depth ≤ 6 * Nat.log 2 (2 * n + 1) + 32 ∧
          (φ.leafSize : ℝ) ≤ (PNP.Valiant84.valiantSizeConst : ℝ) *
            ((2 * n + 1 : Nat) : ℝ) ^ ((53 : ℝ) / 10)) ∧
      InMonotoneNCLevel 1 strictMajorityBoolFamily ∧
      (PNP.MonotoneNCHierarchyCore.IsMonotoneFamily PNP.Valiant84.majorityFamily ∧
        InMonotoneNCLevel 1 PNP.Valiant84.majorityFamily ∧
        ¬ InMonotoneNCLevel 1 PNP.STConnMonotoneKWGameCore.stConnFamily ∧
        ¬ InMonotoneNCLevel 1 PNP.STConnMonotoneKWGameCore.undirSTConnFamily) ∧
      (∀ φ : PNP.Valiant84.MonoFormula 3, (∀ x, φ.eval x = thrGate 3 2 x) → 5 ≤ φ.leafSize)) ∧
    -- (2) AKS '83 `O(log n)`-depth `{MAJ_3}` compilation:
    (∀ (n : Nat) (_hn : 1 ≤ n),
      let N := 2 * n + 1
      let d := PNP.AKS83LogDepthSortingTheorem.aksDepthConst
      ∃ ψ : ThrFormula 2 N,
        ψ.IsMonotone ∧ (∀ x : Assignment N, ψ.eval x = thrGate N (n + 1) x) ∧
        ψ.depth ≤ d * (Nat.log 2 N + 1) + Nat.clog 2 n + 11 ∧
        ψ.nodeSize ≤ 6 * 3 ^ 11 * (2 ^ (d + 1) * N ^ d) * n ^ 2) ∧
    -- (3) Computable `0`-`Classical.choice` Batcher `mNC²` & `{MAJ_3}` formula/DAG + concrete MAJ3/5:
    (InMonotoneNCLevel 2 strictMajorityBoolFamily ∧
      (∀ n : Nat, (batcherMaj3Formula n).IsMonotone ∧
        (∀ x, (batcherMaj3Formula n).eval x = thrGate (2 * n + 1) (n + 1) x)) ∧
      (∀ n : Nat, (batcherMaj3ThrCircuit n).IsMonotone ∧
        (∀ x, (batcherMaj3ThrCircuit n).eval x = thrGate (2 * n + 1) (n + 1) x) ∧
        (batcherMaj3ThrCircuit n).depth ≤ (kpPairCount 2 + 1) * (4 * (Nat.log 2 (2 * n + 3)) ^ 2 + 4)) ∧
      (concreteMaj3Formula3.IsMonotone ∧ concreteMaj5Formula.IsMonotone)) ∧
    -- (4) Tree-like KW depth characterization alongside KP '20 DAG `Q_k`/`R_k` depth equivalence:
    ((∀ {n : Nat} (_hn : 0 < n) (f : Assignment n → Bool) (d : Nat),
        (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
        (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x : Assignment n, φ.eval x = f x)) ∧
      (∀ {k n : Nat} (_hk : 2 ≤ k) (_hn : 0 < n) (f : Assignment n → Bool),
        (∀ d, (∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f ∧ C.depth ≤ d) →
          ∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
            DagProtocol.ComputesGame .qk π f ∧ π.light.dag.depthBound ≤ (k + 1) * k * d) ∧
        (∀ d, (∃ π : DagProtocol k (Assignment n) (Fin n × Bool),
            DagProtocol.ComputesGame .qk π f ∧
            min π.light.dag.depthBound π.light.dag.numNodes ≤ d) →
          ∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f ∧ C.depth ≤ kpPairCount k * d))) := by
  refine ⟨⟨fun n => ?_, ?_, ?_, fun φ hφ => ?_⟩, fun n hn => ?_,
    ⟨batcher_strictMajority_in_mNC2, fun n => ?_, fun n => ?_,
      ⟨concrete_maj3_witness.1, concrete_maj3_witness.2.2.2.1⟩⟩,
    ⟨fun hn f d => kw_monotone_depth_iff hn f d,
      fun hk hn f => theorem6_qk_depth_equivalence hk hn f⟩⟩
  · obtain ⟨φ, hev, hdep, _, hrp⟩ :=
      PNP.Valiant84.valiant84_strict_majority_formula (by omega : 1 ≤ 2 * n + 1)
    refine ⟨φ, fun x => ?_, hdep, hrp⟩
    rw [hev x]
    have h1 : PNP.Valiant84.strictMajorityFn (2 * n + 1) x =
        PNP.Valiant84.thresholdFn (2 * n + 1) ((2 * n + 1) / 2 + 1) x := rfl
    rw [h1, show (2 * n + 1) / 2 + 1 = n + 1 by omega]
    exact (thrGate_eq_valiantThresholdFn (2 * n + 1) (n + 1) x).symm
  · rw [strictMajorityBoolFamily_eq_strictMajorityFamily]
    exact PNP.Valiant84.valiant84_strict_majority_monotone_nc1
  · exact PNP.Valiant84.majority_in_mNC1_stConn_not_in_mNC1
  · refine PNP.Valiant84.valiant_vs_maj3_amplification_optimality.1 φ fun x => ?_
    rw [hφ x]
    have hm3 : PNP.Valiant84.majorityFn 3 x = PNP.Valiant84.thresholdFn 3 2 x := rfl
    rw [hm3]
    exact thrGate_eq_valiantThresholdFn 3 2 x
  · obtain ⟨ψ, hm, hev, hd, hs, _⟩ := theorem1_aks83_maj3_log_depth n hn
    exact ⟨ψ, hm, hev, hd, hs⟩
  · exact ⟨(batcherMaj3Formula_spec n).1, (batcherMaj3Formula_spec n).2.1⟩
  · obtain ⟨hm, hev, hd, _⟩ := batcherMaj3ThrCircuit_spec n
    exact ⟨hm, hev, hd⟩

/-! ## Section 4: `CommunicationLiftingGrandAtlas`, `Type 0` Anchors, & Peano-Free Barriers -/

/-- **Unconditional Monotone Lifting, `Type 0` Complexity, & Classical Barriers Synthesis
(`Peano`-consistency free):**
combines `KP '20` (`kp20_multiparty_kw_and_threshold_suite`), the odd-majority trilogy (`AKS83` +
`Valiant84` + `Batcher`), `CommunicationLiftingGrandAtlas`, `Type 0` anchors (`SATCertificate.InP`,
`SATCertificate.InNP`, `ConstructiveKarpLipton.InPPoly`), choice-free unconditional circuit
separations, and the three classical barriers (`Relativization`, `Natural Proofs`,
`Algebrization`) without requiring `[Entailment.Consistent Peano]`. -/
theorem kp20_unconditional_monotone_and_barriers_synthesis :
    KP20MultipartyKWThresholdSuite ∧
    PNP.CommunicationLiftingGrandAtlas.CommunicationLiftingGrandAtlasPackage ∧
    -- `Type 0` complexity class anchors (`Word : Type`, `SATCertificate.{InP, InNP}`, `InPPoly`):
    ((PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
      (∀ {L : PNP.SATCertificate.Word → Bool},
        PNP.SATCertificate.InNP L →
          PNP.SATCertificate.PolyPrimrecReduces L PNP.SATCertificate.satWord) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Peano-free unconditional circuit lower bounds & Three-Barriers synthesis:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
    (∀ L : List Bool → Bool,
      PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  refine ⟨kp20_multiparty_kw_and_threshold_suite,
    PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas,
    ⟨PNP.SATCertificate.inP_satWord_iff_satExists,
      fun hL => PNP.SATCertificate.inNP_polyPrimrecReduces_satWord hL,
      PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩,
    ⟨hunc.1, hunc.2.1, fun c k => (hunc.2.2.1 c k).2⟩, hbar.1.1, hbar.2.2.2.2.2⟩

/-! ## Section 5: Grand Capstone (`[FFL.Entailment.Consistent Peano]` Isolated) -/

/-- **Grand Capstone (`kp20_threshold_kw_and_barriers_grand_atlas`):**
single capstone isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting:
1. Full `KP '20` multiparty KW & threshold circuit characterization (`kp20_multiparty_kw_and_threshold_suite`),
2. `Odd Majority` trilogy (`Valiant '84` `mNC¹` + `AKS '83` `O(log n)` `{MAJ_3}` + computable `Batcher`),
3. `CommunicationLiftingGrandAtlas` (`TreeLike`, `DAG-Like GGKS`, `Cutting Planes`, `KRW/GMWW`),
4. Three classical complexity barriers + Peano-consistent non-extensional counterexamples, and
5. The four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem kp20_threshold_kw_and_barriers_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    KP20MultipartyKWThresholdSuite ∧
    PNP.CommunicationLiftingGrandAtlas.CommunicationLiftingGrandAtlasPackage ∧
    (concreteMaj3Formula3.IsMonotone ∧ concreteMaj5Formula.IsMonotone) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.SATCertificate.Word) (m T : Nat),
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ L : List Bool → Bool,
      PNP.OracleComplexityClasses.InNPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3p := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  refine ⟨kp20_multiparty_kw_and_threshold_suite,
    PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas,
    ⟨concrete_maj3_witness.1, concrete_maj3_witness.2.2.2.1⟩,
    ⟨h3p.2.1, h3p.2.2.2.1⟩,
    fun p x m T => (h4.2.2.1.1 p x m T).2,
    h3.2.2.2.2.1⟩

end PNP.KP20ThresholdKWAtlas
