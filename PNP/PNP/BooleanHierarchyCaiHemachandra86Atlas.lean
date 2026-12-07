/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH86BooleanHierarchyCore
import PNP.CH86CollapseAndQueryEquivTheorem
import PNP.CH86HardwareAndHausdorffCore
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SelfReduciblePSPACE

/-!
# Atlas: The Boolean Hierarchy — Hardware over `NP` (Cai–Hemachandra 1986)

This capstone atlas unifies our four-module formalization of Jin-yi Cai and Lane Hemachandra,
*"The boolean hierarchy: Hardware over NP"*, *Structure in Complexity Theory*, LNCS 223,
pp. 105–124 (1986), `doi:10.1007/3-540-16486-3_93` (and the expanded journal treatment by
Cai, Gundermann, Hartmanis, Hemachandra, Sewelson, Wagner, and Wechsung, *SIAM J. Comput.* 1988),
and builds five structural bridges to live companion modules in `PNP`:

- `PNP.CH86BooleanHierarchyCore`: closed set rings `IsClosedClass 𝒞`, difference hierarchy
  `BHClass 𝒞 k` (`BH_1 = 𝒞`, `BH_2 = DP`, `BH_{2m} = BH_{2m-1} \ 𝒞`, `BH_{2m+1} = BH_{2m} ∪ 𝒞`),
  co-difference hierarchy `coBHClass 𝒞 k`, exact complement duality, monotonicity and interleaving
  (`bh_mono`, `coBH_subset_bh_succ`, `bh_subset_coBH_succ`), Hausdorff descending-chain normal form
  (`bh_iff_hausdorff_chain`, `hausdorffChain_eq_biUnion_diff`), computable `mindChangeRank`, and
  exact Boolean closure (`bhUnion_eq_booleanClosure`).
- `PNP.CH86HardwareAndHausdorffCore`: elementary symmetric threshold chains (`symThreshold`),
  exact `k`-query hardware and parity equivalence (`bh_eq_parity_and_tt_hardware`:
  `BH_k(𝒞) = ParityQuery k 𝒞 = ZeroPreservingTTQueryClass k 𝒞`,
  `TTQueryClass k 𝒞 = BH_k(𝒞) ∪ co-BH_k(𝒞) ⊆ BH_{k+1}(𝒞)`), concrete step-bounded `NP`
  (`ConcreteNP`, backed by clocked `BinaryMachine` `InBM_NP`), closure `concreteNP_isClosedClass`,
  and concrete `k`-tuple `CNF-SAT` completeness (`bh_complete_sat_tuple`) under physical
  polynomial-time many-one reductions (`CorePolyTimeFn` / `BMPolyTimeFn`).
- `PNP.CH86CollapseAndQueryEquivTheorem`: exact upward collapse (`bh_upward_collapse`,
  `bh_collapse_four_way_iff`, `bh_concreteNP_upward_collapse`), executable adaptive oracle trees
  (`AdaptiveOracleTree`, `binarySearchTree`), adaptive-vs-parallel query equivalence
  (`adaptive_vs_parallel_bh_queries`: `PolyAdaptiveSATZero r = BH_{2^r - 1}(ConcreteNP)`,
  `PolyAdaptiveSAT r = BH_{2^r - 1} ∪ co-BH_{2^r - 1} ⊆ BH_{2^r}`, and `⌈log₂(k + 1)⌉` adaptive
  queries for `BH_k(ConcreteNP)`), unconditional strict separations over finite and graded monotone
  rings (`bh_strict_hierarchy_witness`, `bh_monInf_strict_infinite`), and kernel-checked `decide`
  witnesses for `k = 3`.
- `PNP.BooleanHierarchyCaiHemachandra86Atlas` (this module): five structural bridges to
  `PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`, `PNP.CKSAPTimeEqPSPACETheorem`,
  `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`.

## Honest Scope Notes

- **Concrete `NP` Model:** `ConcreteNP` is instantiated directly on `UniversalMachineNKt.InBM_NP`
  (`= SATCertificate.InNP`), i.e., clocked `BinaryMachine.Program` verifiers with explicit
  polynomial witness-length and step bounds, and polynomial-time many-one reductions are
  `CorePolyTimeFn` (`↔ BMPolyTimeFn`). No vacuous complexity wrappers are used.
- **Query Model:** `TTQueryClass k 𝒞` and `PolyAdaptiveSAT r` use a fixed Boolean hardware gate /
  fixed depth-`r` adaptive decision tree of `CorePolyTimeFn` query maps per language (matching the
  Cai–Hemachandra 1986 hardware formulation and exact `2^r - 1` tree-to-parallel correspondence).
- **Neutrality on Open Separations:** Whether `BH_k(ConcreteNP) ⊂ BH_{k+1}(ConcreteNP)` or
  `ConcreteNP = co-ConcreteNP` holds remains open and unassumed. Our unconditional strict hierarchy
  separations (`bh_strict_hierarchy_witness`, `bh_monInf_strict_infinite`) are proved over concrete
  monotone set rings (`Mon n`, `MonInf`), while our collapse results (`bh_upward_collapse`,
  `bh_concreteNP_upward_collapse`) are strictly conditional on `BH_k = co-BH_k`.
-/

set_option autoImplicit false

namespace PNP.CH86.Atlas

open PNP.CH86
open PNP.SATCertificate (Word)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn BMPolyTimeFn)
open PNP.BinarySATCodecBridge (satWordBin)

/-! ## Bridge 1: `PNP.FiniteAutomata` (Boolean-Closed Regular Ring vs. Non-Collapsing Monotone Rings) -/

/-- The class of regular languages over alphabet `α`, backed directly by Mathlib's
`Language.IsRegular`. -/
def RegularClass (α : Type) : Set (Set (List α)) :=
  { L | Language.IsRegular L }

/-- Product DFA evaluating two DFAs in lockstep, with a caller-supplied acceptance predicate on
state pairs. -/
private def prodDFA {α σ₁ σ₂ : Type} (M₁ : DFA α σ₁) (M₂ : DFA α σ₂)
    (acc : Set (σ₁ × σ₂)) : DFA α (σ₁ × σ₂) where
  step := fun s a => (M₁.step s.1 a, M₂.step s.2 a)
  start := (M₁.start, M₂.start)
  accept := acc

/-- Multi-step evaluation of `prodDFA` evaluates both component DFAs in parallel. -/
private theorem prodDFA_evalFrom {α σ₁ σ₂ : Type} (M₁ : DFA α σ₁) (M₂ : DFA α σ₂)
    (acc : Set (σ₁ × σ₂)) (s : σ₁ × σ₂) (w : List α) :
    (prodDFA M₁ M₂ acc).evalFrom s w = (M₁.evalFrom s.1 w, M₂.evalFrom s.2 w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a ws ih =>
      simp only [DFA.evalFrom_cons, prodDFA]
      exact ih (M₁.step s.1 a, M₂.step s.2 a)

/-- `RegularClass α` is a closed set ring (`IsClosedClass`). -/
theorem regularClass_isClosedClass (α : Type) : IsClosedClass (RegularClass α) where
  empty_mem := by
    refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, ?_⟩
    ext w
    rw [DFA.mem_accepts]
    rfl
  univ_mem := by
    refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), Set.univ⟩, ?_⟩
    ext w
    rw [DFA.mem_accepts]
    rfl
  union_mem := by
    rintro A B ⟨σ₁, hF₁, M₁, rfl⟩ ⟨σ₂, hF₂, M₂, rfl⟩
    refine ⟨σ₁ × σ₂, @instFintypeProd σ₁ σ₂ hF₁ hF₂,
      prodDFA M₁ M₂ { s | s.1 ∈ M₁.accept ∨ s.2 ∈ M₂.accept }, ?_⟩
    ext w
    rw [DFA.mem_accepts, DFA.eval, prodDFA_evalFrom]
    exact Iff.rfl
  inter_mem := by
    rintro A B ⟨σ₁, hF₁, M₁, rfl⟩ ⟨σ₂, hF₂, M₂, rfl⟩
    refine ⟨σ₁ × σ₂, @instFintypeProd σ₁ σ₂ hF₁ hF₂,
      prodDFA M₁ M₂ { s | s.1 ∈ M₁.accept ∧ s.2 ∈ M₂.accept }, ?_⟩
    ext w
    rw [DFA.mem_accepts, DFA.eval, prodDFA_evalFrom]
    exact Iff.rfl

/-- `RegularClass α` is closed under complement (by complementing the accepting state set of any
recognizing DFA). -/
theorem regularClass_compl_mem {α : Type} {L : Set (List α)} (hL : L ∈ RegularClass α) :
    Lᶜ ∈ RegularClass α := by
  rcases hL with ⟨σ, hF, M, rfl⟩
  refine ⟨σ, hF, ⟨M.step, M.start, M.acceptᶜ⟩, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  exact Iff.rfl

/-- **Bridge 1 (`bridge_regular_collapse_vs_monotone_strict`):**
Contrasts immediate level-1 Boolean-hierarchy collapse over `RegularClass` (bridged to
`PNP.FiniteAutomata`'s compiled DFAs) against unconditional strict separation over `Mon n` and
`MonInf`:
1. `RegularClass α` satisfies `BH_1 = co-BH_1`, so by `bh_upward_collapse`,
   `BH_m(RegularClass α) = RegularClass α` for all `m ≥ 1` and
   `BHUnion (RegularClass α) = RegularClass α`;
2. Every explicit finite word-list language (`PNP.FiniteAutomata.list_language_regular`) and every
   finite diagonal language (`PNP.FiniteAutomata.diagonal_language_regular`) lands directly in
   `BHClass (RegularClass _) 1 = BHUnion (RegularClass _)`;
3. By contrast, over `Mon n` (`n ≥ 1`), complement closure fails (`mon_not_closed_compl`),
   `BH_k(Mon n) ⊂ BH_{k + 1}(Mon n)` holds strictly for all `k ≤ n`, and `MonInf` exhibits an
   unconditionally infinite strict Boolean hierarchy. -/
theorem bridge_regular_collapse_vs_monotone_strict :
    (∀ (α : Type),
      (∀ m : ℕ, 1 ≤ m → BHClass (RegularClass α) m = RegularClass α) ∧
      BHUnion (RegularClass α) = RegularClass α) ∧
    (∀ (α : Type) [DecidableEq α] (words : List (List α)),
      { input : List α | input ∈ words } ∈ BHClass (RegularClass α) 1) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      { input : List Bool | PNP.FiniteDiagonal.language run p input = true } ∈
        BHUnion (RegularClass Bool)) ∧
    (∀ n : ℕ, (∀ k : ℕ, k < n → BHClass (Mon n) k ⊂ BHClass (Mon n) (k + 1)) ∧
      BHClass (Mon n) n ⊂ BHClass (Mon n) (n + 1)) ∧
    (∀ k : ℕ, BHClass MonInf k ⊂ BHClass MonInf (k + 1)) := by
  have hreg_collapse : ∀ α : Type,
      (∀ m : ℕ, 1 ≤ m → BHClass (RegularClass α) m = RegularClass α) ∧
      BHUnion (RegularClass α) = RegularClass α := by
    intro α
    have hsym : BHClass (RegularClass α) 1 = coBHClass (RegularClass α) 1 := by
      ext L
      simp only [bh_one_eq, mem_coBH_iff]
      exact ⟨fun hL => by simpa using regularClass_compl_mem hL,
        fun hLc => by simpa using regularClass_compl_mem hLc⟩
    have hcol := bh_upward_collapse (regularClass_isClosedClass α) le_rfl hsym
    refine ⟨fun m hm => ?_, ?_⟩
    · have hm' := (hcol.1 m hm).1
      rwa [bh_one_eq] at hm'
    · have hu := hcol.2.1
      rwa [bh_one_eq] at hu
  refine ⟨hreg_collapse, fun α _ words => ?_, fun run p => ?_, fun n => ?_,
    bh_monInf_strict_infinite⟩
  · rw [bh_one_eq]
    exact PNP.FiniteAutomata.list_language_regular words
  · rw [(hreg_collapse Bool).2]
    exact PNP.FiniteAutomata.diagonal_language_regular run p
  · have h := bh_strict_hierarchy_witness n
    exact ⟨h.1, h.2.1⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` (Effective `k`-Tuple `SAT` & Primitive-Recursive PA Verification) -/

/-- Executable Boolean checker for the `j`-th descending-prefix `CNF-SAT` predicate on `k`-tuples. -/
def prefixCNFSATBool (k : ℕ) (j : Fin k) (z : Word) : Bool :=
  decide (∀ i : Fin k, i ≤ j → satWordBin (projTuple k i z) = true)

/-- Executable Boolean decider for the canonical `BH_k(ConcreteNP)`-complete `k`-tuple `CNF-SAT`
language `blSatTuple k`. -/
def blSatTupleBool (k : ℕ) (z : Word) : Bool :=
  decide (Odd (Finset.univ.filter fun j : Fin k => prefixCNFSATBool k j z = true).card)

/-- Exact correctness of `blSatTupleBool k` against `blSatTuple k`. -/
theorem blSatTupleBool_iff (k : ℕ) (z : Word) :
    blSatTupleBool k z = true ↔ z ∈ blSatTuple k := by
  classical
  simp only [blSatTupleBool, blSatTuple, HausdorffChain, Set.mem_ofPred_eq, decide_eq_true_eq]
  have hcnt : (Finset.univ.filter fun j : Fin k => prefixCNFSATBool k j z = true).card =
      chainCount (prefixCNFSAT k) z := by
    unfold chainCount
    apply congrArg Finset.card
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [prefixCNFSATBool, prefixCNFSAT, coordCNFSAT]
  rw [hcnt]

/-- The class of primitive-recursive subsets of `ℕ` (`PrimrecPred`). -/
def PrimrecNatClass : Set (Set ℕ) :=
  { S | PrimrecPred fun n => n ∈ S }

/-- `PrimrecNatClass` is a closed set ring (`IsClosedClass`). -/
theorem primrecNatClass_isClosedClass : IsClosedClass PrimrecNatClass where
  empty_mem := by
    refine ⟨inferInstance, Primrec.const false |>.of_eq fun _ => by simp⟩
  univ_mem := by
    refine ⟨inferInstance, Primrec.const true |>.of_eq fun _ => by simp⟩
  union_mem := by
    rintro A B hA hB
    exact PrimrecPred.or hA hB
  inter_mem := by
    rintro A B hA hB
    exact PrimrecPred.and hA hB

/-- `PrimrecNatClass` is closed under complement. -/
theorem primrecNatClass_compl_mem {S : Set ℕ} (hS : S ∈ PrimrecNatClass) :
    Sᶜ ∈ PrimrecNatClass :=
  PrimrecPred.not hS

/-- **Bridge 2 (`bridge_blSatTuple_and_computable_peano_proof`):**
Pairs our effective `BH_k(ConcreteNP)`-complete `k`-tuple `CNF-SAT` Hausdorff-chain decider
(`blSatTupleBool`, `bh_complete_sat_tuple`) with the primitive-recursive Peano proof checker of
`PNP.ComputablePeanoProof`:
1. `blSatTupleBool k` is a total computable decider for `blSatTuple k ∈ BH_k(ConcreteNP)`, and
   every `L ∈ BH_k(ConcreteNP)` reduces to `blSatTuple k` via a descending `CNF-SAT` tuple map in
   `CorePolyTimeFn` (`↔ BMPolyTimeFn`);
2. `PrimrecNatClass` collapses immediately at level `1` (`BHUnion PrimrecNatClass = PrimrecNatClass`)
   via `bh_upward_collapse`;
3. `PNP.ComputablePeanoProof.checkProofPeanoNat` is primitive recursive, implements `Proof Peano`
   exactness via `checkProofPeanoCode`, and places both the paired `Proof Peano` set and
   `PNP.FiniteObstruction.badCode` inside `BHClass PrimrecNatClass 1 = BHUnion PrimrecNatClass`. -/
theorem bridge_blSatTuple_and_computable_peano_proof :
    (∀ k : ℕ, blSatTuple k ∈ BHClass ConcreteNP k ∧
      (∀ z : Word, blSatTupleBool k z = true ↔ z ∈ blSatTuple k) ∧
      (∀ L ∈ BHClass ConcreteNP k, PolyManyOneRed L (blSatTuple k))) ∧
    ((∀ m : ℕ, 1 ≤ m → BHClass PrimrecNatClass m = PrimrecNatClass) ∧
      BHUnion PrimrecNatClass = PrimrecNatClass) ∧
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ d φ : ℕ, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
      { p : ℕ | FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
          FFL.FirstOrder.Arithmetic.Peano p.unpair.1 p.unpair.2 } ∈
        BHUnion PrimrecNatClass ∧
      { m : ℕ | PNP.FiniteObstruction.badCode m } ∈ BHClass PrimrecNatClass 1) := by
  have hpr_col : (∀ m : ℕ, 1 ≤ m → BHClass PrimrecNatClass m = PrimrecNatClass) ∧
      BHUnion PrimrecNatClass = PrimrecNatClass := by
    have hsym : BHClass PrimrecNatClass 1 = coBHClass PrimrecNatClass 1 := by
      ext S
      simp only [bh_one_eq, mem_coBH_iff]
      exact ⟨fun hS => by simpa using primrecNatClass_compl_mem hS,
        fun hSc => by simpa using primrecNatClass_compl_mem hSc⟩
    have hcol := bh_upward_collapse primrecNatClass_isClosedClass le_rfl hsym
    refine ⟨fun m hm => ?_, ?_⟩
    · have hm' := (hcol.1 m hm).1
      rwa [bh_one_eq] at hm'
    · have hu := hcol.2.1
      rwa [bh_one_eq] at hu
  refine ⟨fun k => ⟨(bh_complete_sat_tuple k).1, blSatTupleBool_iff k, fun L hL =>
      blSatTuple_bh_hard k hL⟩,
    hpr_col,
    PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff, ?_, ?_⟩
  · rw [hpr_col.2]
    exact PNP.ComputablePeanoProof.primrecPred_proof_peano.comp Primrec.unpair
  · rw [bh_one_eq]
    exact PNP.ComputablePeanoProof.primrecPred_badCode

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` (`⌈log₂(k+1)⌉` Adaptive Queries & CKS `APTIME = PSPACE`) -/

/-- **Bridge 3 (`bridge_bh_adaptive_queries_and_cks_aptime_pspace`):**
Pairs the logarithmic adaptive-query characterization of `BH_k(ConcreteNP)` with Chandra–Kozen–
Stockmeyer's alternating time/space identities in `PNP.CKSAPTimeEqPSPACETheorem`:
1. Every `L ∈ BH_k(ConcreteNP)` is decided by `Nat.clog 2 (k + 1)` (`⌈log₂(k + 1)⌉`) adaptive
   `CorePolyTimeFn` queries to `satWordBin`, and `PolyAdaptiveSATZero r = BH_{2^r - 1}(ConcreteNP)`;
2. CKS `APTIME = PSPACE` two-way simulations hold (`aptime_pspace_simulations`), with `APTIME`
   closed under complement (`aptime_compl`) — in contrast to `ConcreteNP`, where complement
   closure collapses `BHUnion ConcreteNP = ConcreteNP` (`concreteNP_eq_coNP_implies_bh_collapse`);
3. `TQBF` is decided by `qbfATM` at linear alternating depth (`qbfATM_eval`), and `k`-block
   quantified predicates `QPred` are decided in `PSPACE` by `sigmaATM` with at most `k - 1`
   alternations (`sigma_in_dspace`). -/
theorem bridge_bh_adaptive_queries_and_cks_aptime_pspace :
    ((∀ r : ℕ, PolyAdaptiveSATZero r = BHClass ConcreteNP (2 ^ r - 1)) ∧
      (∀ k : ℕ, BHClass ConcreteNP k ⊆ PolyAdaptiveSATZero (Nat.clog 2 (k + 1))) ∧
      (ConcreteNP = coBHClass ConcreteNP 1 → BHUnion ConcreteNP = ConcreteNP)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
              (M.toATM x) M.init (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨⟨adaptive_vs_parallel_bh_queries.1,
    adaptive_vs_parallel_bh_queries.2.2,
    concreteNP_eq_coNP_implies_bh_collapse⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` (Hausdorff Binary Search vs. `TQBF` Local Self-Reducibility) -/

/-- **Bridge 4 (`bridge_hausdorff_binary_search_and_qbf_self_reducibility`):**
Connects binary search over Hausdorff descending chains (`binarySearchTree_eval`,
`witness_binarySearch3_exact`) to downward self-reducibility of `TQBF` in
`PNP.SelfReduciblePSPACE`:
1. `binarySearchTree` locates the exact parity of any descending `k`-query chain in `r` adaptive
   queries whenever `k < 2^r`, with kernel-checked exactness for `k = 3` in `2` adaptive queries;
2. `TQBF` satisfies exact 3-call Bellman local downward self-reducibility
   (`passesQBFLocalTests_iff_correct`) with strict bit-length shrinkage under single-variable
   restriction (`encodeQBF_restrict_length_lt`);
3. Purely existential (`SAT`) queries enjoy single-branch witnessing (`sat_one_branch_witness`),
   whereas purely universal (`∀`) branching faces the exponential one-sided spoofing barrier
   (`universal_one_sided_spoofing_barrier`). -/
theorem bridge_hausdorff_binary_search_and_qbf_self_reducibility :
    ((∀ {α β : Type} (k : ℕ) (q : Fin k → α → β) (dummy : β) (O : β → Bool) (x : α) (c : ℕ),
        c ≤ k → (∀ i : Fin k, O (q i x) = true ↔ i.1 < c) →
        ∀ r : ℕ, c < 2 ^ r →
          (binarySearchTree k q dummy 0 r).eval O x = decide (Odd c)) ∧
      (∀ b : Fin 3 → Bool,
        (binarySearchTree 3 (fun i x => symThreshold3 x i) false 0 2).eval id b =
          xor (xor (b 0) (b 1)) (b 2))) ∧
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
        (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
          (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length)) ∧
    ((∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
        ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
          f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
      (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
        ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
          ∃ s : PNP.FiniteSearch.Assignment qs.length,
            PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
            PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) =
              true)) := by
  refine ⟨⟨fun k q dummy O x c hc hch r hr =>
      binarySearchTree_eval k q dummy O x c hc hch r 0 (Nat.zero_le c) (by simpa using hr),
    witness_binarySearch3_eq_parity⟩,
   ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt⟩,
   ⟨fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
    fun qs hq Q hQ => ?_⟩⟩
  obtain ⟨s, h1, h2, _⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, h1, h2⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Grand Atlas Synthesis) -/

/-- **Bridge 5 — Grand Atlas Synthesis (`cai_hemachandra_86_grand_barrier_atlas`):**
Unites our four-pillar mechanization of Cai–Hemachandra (1986) —
(1) Hausdorff normal form & exact Boolean closure over arbitrary closed rings `IsClosedClass 𝒞`,
(2) `k`-query hardware/parity equivalence & concrete `k`-tuple `CNF-SAT` completeness for
`BH_k(ConcreteNP)`,
(3) exact upward collapse & adaptive-vs-parallel binary-search query equivalence, and
(4) unconditional strict monotone separations (`Mon n`, `MonInf`) plus `k = 3` witnesses —
with the unconditional choice-free separations (`unconditional_constructive_separations_choice_free`)
and four-barrier synthesis (`four_barrier_and_escape_route_synthesis`) of
`PNP.GrandBarrierSynthesis`. -/
theorem cai_hemachandra_86_grand_barrier_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Algebraic Hausdorff normal form, Boolean closure, and hardware equivalence:
    ((∀ {α : Type} {𝒞 : Set (Set α)}, IsClosedClass 𝒞 →
        BHUnion 𝒞 = BooleanClosureSet 𝒞 ∧
        ∀ k : ℕ,
          BHClass 𝒞 k = ParityQuery k 𝒞 ∧
          TTQueryClass k 𝒞 = BHClass 𝒞 k ∪ coBHClass 𝒞 k ∧
          TTQueryClass k 𝒞 ⊆ BHClass 𝒞 (k + 1) ∧
          ZeroPreservingTTQueryClass k 𝒞 = BHClass 𝒞 k) ∧
      -- (2) Concrete clocked `BinaryMachine` `NP` completeness & adaptive/parallel equivalence:
      (∀ k : ℕ, blSatTuple k ∈ BHClass ConcreteNP k ∧
        ∀ L ∈ BHClass ConcreteNP k, PolyManyOneRed L (blSatTuple k)) ∧
      ((∀ {α : Type} {𝒞 : Set (Set α)}, IsClosedClass 𝒞 → ∀ {k : ℕ}, 1 ≤ k →
          BHClass 𝒞 k = coBHClass 𝒞 k →
            (∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k ∧ coBHClass 𝒞 m = BHClass 𝒞 k) ∧
            BHUnion 𝒞 = BHClass 𝒞 k) ∧
        (∀ r : ℕ, PolyAdaptiveSATZero r = BHClass ConcreteNP (2 ^ r - 1)) ∧
        (∀ k : ℕ, BHClass ConcreteNP k ⊆ PolyAdaptiveSATZero (Nat.clog 2 (k + 1)))) ∧
      -- (3) Unconditional strict monotone separations & `k = 3` kernel-checked witness:
      ((∀ n : ℕ, ∀ k : ℕ, k < n → BHClass (Mon n) k ⊂ BHClass (Mon n) (k + 1)) ∧
        (∀ k : ℕ, BHClass MonInf k ⊂ BHClass MonInf (k + 1)) ∧
        (Nat.clog 2 (3 + 1) = 2 ∧ treeNodes 2 = 3))) ∧
    -- (4) `GrandBarrierSynthesis`: unconditional choice-free separations (non-wrapper conjuncts):
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : ℕ, ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k : ℕ, ∀ N₀ : ℕ,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    -- (5) `GrandBarrierSynthesis`: four-barrier & escape-route synthesis (polarity & barriers):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := ℕ) ![])) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨fun h𝒞 => ⟨bhUnion_eq_booleanClosure h𝒞, fun k => bh_eq_parity_and_tt_hardware h𝒞 k⟩,
      fun k => ⟨(bh_complete_sat_tuple k).1, fun L hL => blSatTuple_bh_hard k hL⟩,
      ⟨fun {_α _𝒞} h𝒞 {_k} hk hsym => let h := bh_upward_collapse h𝒞 hk hsym; ⟨h.1, h.2.1⟩,
        adaptive_vs_parallel_bh_queries.1,
        adaptive_vs_parallel_bh_queries.2.2⟩,
      ⟨fun n => (bh_strict_hierarchy_witness n).1,
        bh_monInf_strict_infinite,
        witness_query_counts_bh3⟩⟩,
    ⟨hunc.1, hunc.2.1, fun c k => (hunc.2.2.1 c k).2, fun c k => (hunc.2.2.2 c k).2⟩,
    ⟨hbar.1.1.1, hbar.2.1.1, hbar.2.2.2.2.2.2⟩⟩

end PNP.CH86.Atlas
