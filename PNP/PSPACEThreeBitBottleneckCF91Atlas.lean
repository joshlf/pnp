/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CF91A5CommutatorAndSafeStorageCore
import PNP.CF91QBFBase4TreeCompilerCore
import PNP.CF91SolvableObstructionsAndSharpnessTheorem
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Cai–Furst (1991) Three-Bit Bottleneck Characterization of `PSPACE` and Five Cross-Module Bridges

This capstone atlas unites the three preceding Cai–Furst (1991) formalization modules
(`PNP.CF91A5CommutatorAndSafeStorageCore`, `PNP.CF91QBFBase4TreeCompilerCore`,
`PNP.CF91SolvableObstructionsAndSharpnessTheorem`, formalizing Jin-Yi Cai and Merrick Furst,
*"PSPACE Survives Constant-Width Bottlenecks"*, *International Journal of Foundations of Computer
Science* 2(1):67–76, 1991, `doi:10.1142/s0129054191000054`; conference version *SCT '87*,
pp. 94–102, `doi:10.1109/psct.1987.10319258`) and connects them through five live public
cross-module bridges:

1. **Self-Reducible `TQBF` Bridge (`PNP.SelfReduciblePSPACE`):**
   Builds the exact width-`5` base-`4` bottleneck `BoundedQBFCandidate`, proves it passes every
   3-call Bellman local test (`qbfLocalTest`), and links `TQBF ∈ UniformPermBottleneck 5` with
   `passesQBFLocalTests_iff_correct` and `no_uniform_qbf_collapsing_solver`.
2. **Alternation and `APTIME = PSPACE` Bridge (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Compiles ANY fan-out-`≤ 2` alternating machine (`ATM C`) into width-`5` base-`4` permutation
   products via `atmToNodeKind`, and instantiates this directly on `qbfATM`, `sigmaATM`, and
   `savitchATM` for EVERY `CKS.PSPACE` (`TapeATM` `DSPACE`) language alongside
   `aptime_pspace_simulations`.
3. **One-Pass Finite Automata versus Exponential-Pass `5`-State `PSPACE` Bridge (`PNP.FiniteAutomata`):**
   Compiles every finite-state `DFA Bool Q` (and specifically `PNP.FiniteAutomata.compile words` /
   `decideWord words`) into a `1`-pass (`numPasses x = x.length`) `|Q|`-state uniform bottleneck
   machine, placing all regular list languages inside `1`-pass `UniformBottleneck |Q| ⊆ InPSPACE =
   UniformPermBottleneck 5` and contrasting `1`-pass `REG` with `2^{poly(n)}`-pass `PSPACE`.
4. **Bounded Computable Peano Proof Checking Bridge (`PNP.ComputablePeanoProof`):**
   Compiles bounded-length Peano proof search (`∃ d < 2^k, checkProofPeanoNat d φ = true`) into
   depth-`k` binary `OR`-trees executed on width-`5` permutation bottleneck machines in `4^k`
   passes, placing bounded Peano proof checking inside `UniformPermBottleneck 5 = InPSPACE`
   alongside `checkProofPeanoNat_primrec` and `primrecPred_proof_peano`.
5. **Grand Barrier Synthesis Bridge (`PNP.GrandBarrierSynthesis`):**
   Unites the complete Cai–Furst (1991) characterization and sharpness suite with the constructive
   non-uniform lower-bound core of `unconditional_constructive_separations_choice_free` and the
   four-barrier synthesis `four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.PSPACEThreeBitBottleneckCF91Atlas

open PNP.CF91A5CommutatorAndSafeStorageCore
open PNP.CF91QBFBase4TreeCompilerCore
open PNP.CF91SolvableObstructionsAndSharpnessTheorem
open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem

/-! ## Section 1: Bridge 1 — Self-Reducible `TQBF` (`PNP.SelfReduciblePSPACE`) -/

/-- Total `BoundedQBFCandidate` obtained by executing the `5`-state (`3`-bit) base-`4`
commutator compiler `evalStepQBF` through all `4 ^ qs.length` sequential passes from state `0`. -/
def bottleneckQBFCandidate : BoundedQBFCandidate :=
  fun qs f =>
    some (decide (runBottleneck 5 (4 ^ qs.length) (fun t q => evalStepQBF qs f gamma5 t q) 0 ≠ 0))

/-- `bottleneckQBFCandidate` computes `some (evalQBF qs f)` on every prenex `QBF` instance. -/
theorem bottleneckQBFCandidate_eq_some_evalQBF (qs : List Bool) (f : Formula qs.length) :
    bottleneckQBFCandidate qs f = some (evalQBF qs f) := by
  unfold bottleneckQBFCandidate
  rw [runBottleneck_perm_eq_prodRev, prodRev_evalStepQBF qs f isFiveCycle_gamma5]
  cases evalQBF qs f
  · simp
  · simp [gamma5_zero_ne_zero]

/-- `bottleneckQBFCandidate` passes every 3-call Bellman local test `qbfLocalTest`. -/
theorem bottleneckQBFCandidate_passes_local_tests (qs : List Bool) (f : Formula qs.length) :
    qbfLocalTest bottleneckQBFCandidate qs f = true :=
  (passesQBFLocalTests_iff_correct bottleneckQBFCandidate).mpr
    bottleneckQBFCandidate_eq_some_evalQBF qs f

/-- **Bridge 1 (`cf91_self_reducible_tqbf_bridge`):**
Unites Cai–Furst `TQBF ∈ UniformPermBottleneck 5 = InPSPACE` with the `5`-state bottleneck
`BoundedQBFCandidate` passing every Bellman local test (`qbfLocalTest`), the exact `encodeQBF` /
`decodeQBF` round-trip, and `no_uniform_qbf_collapsing_solver`. -/
theorem cf91_self_reducible_tqbf_bridge :
    InUniformPermBottleneck 5 qbfWord ∧
    InPSPACE qbfWord ∧
    (∀ qs f, qbfLocalTest bottleneckQBFCandidate qs f = true) ∧
    (∀ qs f, bottleneckQBFCandidate qs f = some (qbfWord (encodeQBF qs f))) ∧
    ¬ ∃ e : Nat, ∀ A : SATCertificate.Word → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : SATCertificate.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x) := by
  refine ⟨cf91_tqbf_in_width5_perm_bottleneck, cf91_tqbf_in_pspace,
    bottleneckQBFCandidate_passes_local_tests, ?_,
    no_uniform_qbf_collapsing_solver⟩
  intro qs f
  rw [bottleneckQBFCandidate_eq_some_evalQBF, qbfWord_encode_eq_evalQBF]

/-! ## Section 2: Bridge 2 — `APTIME = PSPACE` and Alternating Machines (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- Translates any alternating configuration graph `M : ATM C` of fan-out `≤ 2` into a `NodeKind (Option C)`
implicit Boolean tree (`none` represents an unconditionally true leaf used when a universal state
has an empty transition list at depth `≥ 1`). -/
def atmToNodeKind {C : Type} (M : ATM C) : Option C → NodeKind (Option C)
  | none => .leaf true
  | some c =>
    match M.mode c with
    | .acc => .leaf true
    | .rej => .leaf false
    | .exist =>
      match M.next c with
      | [] => .leaf false
      | [u] => .idNode (some u)
      | l :: r :: _ => .orNode (some l) (some r)
    | .univ =>
      match M.next c with
      | [] => .idNode none
      | [u] => .idNode (some u)
      | l :: r :: _ => .andNode (some l) (some r)

/-- For any `ATM C` whose transition lists have length `≤ 2`, `evalNode (atmToNodeKind M)` agrees
identically with `M.eval` at every depth `d`. -/
theorem evalNode_atmToNodeKind {C : Type} (M : ATM C) (hfan : ∀ c : C, (M.next c).length ≤ 2) :
    ∀ (d : ℕ) (c : C), evalNode (atmToNodeKind M) d (some c) = M.eval d c
  | 0, c => by
    rw [ATM.eval_zero]
    cases hm : M.mode c with
    | acc => simp [evalNode, atmToNodeKind, hm]
    | rej => simp [evalNode, atmToNodeKind, hm]
    | exist =>
      cases hn : M.next c with
      | nil => simp [evalNode, atmToNodeKind, hm, hn]
      | cons u rest => cases rest <;> simp [evalNode, atmToNodeKind, hm, hn]
    | univ =>
      cases hn : M.next c with
      | nil => simp [evalNode, atmToNodeKind, hm, hn]
      | cons u rest => cases rest <;> simp [evalNode, atmToNodeKind, hm, hn]
  | d + 1, c => by
    have hlen := hfan c
    cases hm : M.mode c with
    | acc =>
      rw [ATM.eval_acc (d + 1) hm]
      simp [evalNode, atmToNodeKind, hm]
    | rej =>
      rw [ATM.eval_rej (d + 1) hm]
      simp [evalNode, atmToNodeKind, hm]
    | exist =>
      have hsucc : M.eval (d + 1) c = (M.next c).any (M.eval d) := by
        show (match M.mode c with
          | .acc => true | .rej => false
          | .exist => (M.next c).any (M.eval d)
          | .univ => (M.next c).all (M.eval d)) = _
        rw [hm]
      rw [hsucc]
      cases hn : M.next c with
      | nil => simp [evalNode, atmToNodeKind, hm, hn]
      | cons u rest =>
        cases rest with
        | nil =>
          simp only [evalNode, atmToNodeKind, hm, hn, List.any_cons, List.any_nil, Bool.or_false]
          exact evalNode_atmToNodeKind M hfan d u
        | cons v tail =>
          rw [hn] at hlen
          have htail : tail = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hlen; omega)
          subst htail
          simp only [evalNode, atmToNodeKind, hm, hn, List.any_cons, List.any_nil, Bool.or_false]
          rw [evalNode_atmToNodeKind M hfan d u, evalNode_atmToNodeKind M hfan d v]
    | univ =>
      have hsucc : M.eval (d + 1) c = (M.next c).all (M.eval d) := by
        show (match M.mode c with
          | .acc => true | .rej => false
          | .exist => (M.next c).any (M.eval d)
          | .univ => (M.next c).all (M.eval d)) = _
        rw [hm]
      rw [hsucc]
      cases hn : M.next c with
      | nil =>
        simp only [evalNode, atmToNodeKind, hm, hn, List.all_nil]
        exact evalNode_leaf (atmToNodeKind M) rfl d
      | cons u rest =>
        cases rest with
        | nil =>
          simp only [evalNode, atmToNodeKind, hm, hn, List.all_cons, List.all_nil, Bool.and_true]
          exact evalNode_atmToNodeKind M hfan d u
        | cons v tail =>
          rw [hn] at hlen
          have htail : tail = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hlen; omega)
          subst htail
          simp only [evalNode, atmToNodeKind, hm, hn, List.all_cons, List.all_nil, Bool.and_true]
          rw [evalNode_atmToNodeKind M hfan d u, evalNode_atmToNodeKind M hfan d v]

/-- **Generic Binary-ATM Width-`5` Base-`4` Compilation (`prodRev_atm_width5_perm`):**
For every alternating machine `M : ATM C` of fan-out `≤ 2`, every depth `d`, and every root
configuration `c : C`, the `4 ^ d`-pass width-`5` permutation product computes `γ` iff
`M.eval d c = true` and `1` otherwise. -/
theorem prodRev_atm_width5_perm {C : Type} (M : ATM C) (hfan : ∀ c : C, (M.next c).length ≤ 2)
    (d : ℕ) (c : C) :
    prodRev (4 ^ d) (barrEvalStep (atmToNodeKind M) d (some c) gamma5 true 1) =
      if M.eval d c then gamma5 else 1 := by
  rw [prodRev_barrEvalStep (atmToNodeKind M) d (some c) gamma5 isFiveCycle_gamma5 true 1]
  rw [evalNode_atmToNodeKind M hfan d c]
  simp

/-- `CKSAPTimeEqPSPACETheorem.qbfATM` has fan-out at most `2` at every configuration. -/
theorem qbfATM_fanout_le_two (c : QBFInst) : (qbfATM.next c).length ≤ 2 := by
  rcases c with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [qbfATM]

/-- `CKSAPTimeEqPSPACETheorem.sigmaATM` has fan-out at most `2` at every configuration. -/
theorem sigmaATM_fanout_le_two (m : ℕ) (V : List (List Bool) → Bool) (c : QCfg) :
    ((sigmaATM m V).next c).length ≤ 2 := by
  rcases c with ⟨_ | k, ex, ys, w⟩
  · simp [sigmaATM]
  · simp only [sigmaATM]; split_ifs <;> simp

/-- `CKSAlternatingTimeVsSpaceCore.savitchATM` has fan-out at most `2` at every configuration. -/
theorem savitchATM_fanout_le_two (E : List Bool → List Bool → Bool) (G : List Bool → Bool)
    (W : ℕ) (c : SCfg) : ((savitchATM E G W).next c).length ≤ 2 := by
  cases c with
  | reach u v k => cases k <;> simp [savitchATM]
  | guess u v k w => simp only [savitchATM]; split_ifs <;> simp
  | target u k w => simp only [savitchATM]; split_ifs <;> simp

/-- Direct `CKS.qbfATM` width-`5` permutation bottleneck execution matches both `dfsEval qbfATM`
and `evalQBF`. -/
theorem cf91_cks_qbfATM_width5_perm (qs : List Bool) (f : Formula qs.length) :
    (runBottleneck 5 (4 ^ qs.length)
      (fun t q => barrEvalStep (atmToNodeKind qbfATM) qs.length (some ⟨qs, f⟩) gamma5 true 1 t q) 0
      = if evalQBF qs f then 3 else 0) ∧
    dfsEval qbfATM ⟨qs, f⟩ qs.length [] = evalQBF qs f := by
  refine ⟨?_, (qbf_in_dspace qs f).1⟩
  rw [runBottleneck_perm_eq_prodRev, prodRev_atm_width5_perm qbfATM qbfATM_fanout_le_two]
  rw [qbfATM_eval]
  cases evalQBF qs f
  · rfl
  · exact gamma5_zero_eq

/-- Direct `CKS.sigmaATM` width-`5` permutation bottleneck execution decides every `k`-block
quantifier predicate `QPred m V k ex []` in `4 ^ (k * (m + 1))` passes. -/
theorem cf91_cks_sigmaATM_width5_perm (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool) :
    (runBottleneck 5 (4 ^ (k * (m + 1)))
      (fun t q => barrEvalStep (atmToNodeKind (sigmaATM m V)) (k * (m + 1))
        (some ⟨k, ex, [], []⟩) gamma5 true 1 t q) 0 ≠ 0 ↔
      QPred m V k ex []) ∧
    (dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k ex []) := by
  refine ⟨?_, (sigma_in_dspace m V k ex).1⟩
  rw [runBottleneck_perm_eq_prodRev,
    prodRev_atm_width5_perm (sigmaATM m V) (sigmaATM_fanout_le_two m V)]
  rw [← sigmaATM_eval m V k ex []]
  cases (sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, [], []⟩
  · simp
  · simp [gamma5_zero_ne_zero]

/-- **Bridge 2 (`cf91_cks_aptime_pspace_bridge`):**
Every literal `TapeATM` `CKS.PSPACE` language `L` compiles via `npspace_subset_aptime_savitch` and
`barrEvalStep (atmToNodeKind (savitchATM ...))` into a polynomial-depth `5`-state (`3`-bit)
permutation bottleneck product deciding `L`, united with `aptime_pspace_simulations` and
`cf91_pspace_eq_three_bit_bottleneck`. -/
theorem cf91_cks_aptime_pspace_bridge :
    (∀ L : List Bool → Bool, CKSAPTimeEqPSPACETheorem.PSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : TapeATM Q Γ) (S : ℕ → ℕ),
        CKSAPTimeEqPSPACETheorem.PolyBounded S ∧
        ∀ x : List Bool,
          let U := cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)
          let W := Nat.size U.card
          let D := W * (W + 2) + W + 1
          let A := savitchATM (encEdge (M.toATM x) U) (encGoal (M.toATM x) U) W
          let root : SCfg := .target (encode U W M.init) W []
          (L x = true ↔
            runBottleneck 5 (4 ^ D)
              (fun t q => barrEvalStep (atmToNodeKind A) D (some root) gamma5 true 1 t q) 0 ≠ 0)) ∧
    (∀ L : List Bool → Bool, InPSPACE L ↔ InUniformPermBottleneck 5 L) ∧
    (∀ L : List Bool → Bool, CKSAPTimeEqPSPACETheorem.APTIME L →
      CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) := by
  refine ⟨?_, cf91_pspace_eq_width5_perm_bottleneck, aptime_pspace_simulations.2.2⟩
  intro L hL
  obtain ⟨Q, Γ, hQ, hQd, hΓ, hΓd, M, S, hS, hspec⟩ :=
    npspace_subset_aptime_savitch (pspace_subset_npspace hL)
  refine ⟨Q, Γ, hQ, hQd, hΓ, hΓd, M, S, hS, fun x => ?_⟩
  dsimp only
  rw [runBottleneck_perm_eq_prodRev,
    prodRev_atm_width5_perm _ (savitchATM_fanout_le_two _ _ _)]
  rw [(hspec x).1]
  cases (savitchATM (encEdge (M.toATM x) (cfgSet x.length (S x.length)))
      (encGoal (M.toATM x) (cfgSet x.length (S x.length)))
      (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card)).eval _ _
  · simp
  · simp [gamma5_zero_ne_zero]

/-! ## Section 3: Bridge 3 — One-Pass Finite Automata vs `2^{poly(n)}`-Pass `PSPACE` (`PNP.FiniteAutomata`) -/

/-- Builds a `0`-step `PassEvaluator` for a single left-to-right pass of any finite-state
`DFA Bool Q` indexed by `Fin (Fintype.card Q)`. -/
noncomputable def dfaPassEvaluator {Q : Type} [Fintype Q] (M : DFA Bool Q) :
    PassEvaluator (Fintype.card Q) where
  passSpace _ := Nat.size (Fintype.card Q)
  passSpace_poly := polyBounded_const _
  passSteps _ := 0
  passSteps_poly := polyBounded_const 0
  State _ := Fin (Fintype.card Q)
  encode _ q := natToBits (Nat.size (Fintype.card Q)) q.val
  decode _ bs :=
    let v := bitsToNat bs
    if hv : v < Fintype.card Q then some ⟨v, hv⟩ else none
  encode_length _ _ := natToBits_length _ _
  decode_encode _ q := by
    have hlt : q.val < 2 ^ Nat.size (Fintype.card Q) :=
      lt_trans q.isLt (lt_two_pow_size (Fintype.card Q))
    simp [bitsToNat_natToBits_of_lt hlt, q.isLt]
  passInit x t q :=
    let e := Fintype.equivFin Q
    match x[t]? with
    | none => q
    | some b => e (M.step (e.symm q) b)
  passNext _ _ s := s
  passOut _ s := s

/-- Compiles any finite-state `DFA Bool Q` (with `[Fintype Q]`, `DecidablePred (· ∈ M.accept)`)
into a `1`-pass (`numPasses x = x.length`) `|Q|`-state `UniformBottleneckMachine (Fintype.card Q)`. -/
noncomputable def dfaToOnePassBottleneck {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (acc : Q → Bool) : UniformBottleneckMachine (Fintype.card Q) where
  expBound n := n
  expBound_poly := polyBounded_id
  numPasses x := x.length
  numPasses_le _ := Nat.le_of_lt Nat.lt_two_pow_self
  init := (Fintype.equivFin Q) M.start
  accept q := acc ((Fintype.equivFin Q).symm q)
  passEval := dfaPassEvaluator M

private theorem dfa_evalFrom_take {Q : Type} [Fintype Q] (M : DFA Bool Q) (q₀ : Q) (x : List Bool) :
    ∀ k : ℕ, k ≤ x.length →
      M.evalFrom q₀ (x.take k) =
        (Fintype.equivFin Q).symm
          (runBottleneck (Fintype.card Q) k ((dfaPassEvaluator M).eval x)
            ((Fintype.equivFin Q) q₀))
  | 0, _ => by simp [runBottleneck]
  | k + 1, hk => by
    have hlt : k < x.length := hk
    have htake : x.take (k + 1) = x.take k ++ [x[k]'hlt] := List.take_succ_eq_append_getElem hlt
    rw [htake, DFA.evalFrom_of_append, dfa_evalFrom_take M q₀ x k (Nat.le_of_lt hlt)]
    simp only [runBottleneck, PassEvaluator.eval, dfaPassEvaluator, Function.iterate_zero, id_eq,
      List.getElem?_eq_getElem hlt, Equiv.symm_apply_apply]
    rfl

/-- `dfaToOnePassBottleneck M acc` agrees with `acc (M.eval x)` on every input `x : List Bool`,
using strictly `x.length` passes (one pass over the input). -/
theorem dfaToOnePassBottleneck_run {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (acc : Q → Bool) (x : List Bool) :
    (dfaToOnePassBottleneck M acc).run x = acc (M.eval x) := by
  unfold UniformBottleneckMachine.run dfaToOnePassBottleneck
  dsimp only
  have h := dfa_evalFrom_take M M.start x x.length (le_refl _)
  rw [List.take_length] at h
  change acc _ = acc (M.evalFrom M.start x)
  rw [← h]

/-- Every finite-state `DFA Bool Q` language belongs to `1`-pass `InUniformBottleneck |Q|`, hence
to `InPSPACE` and `InUniformPermBottleneck 5`. -/
theorem dfa_in_pspace_and_width5_perm {Q : Type} [Fintype Q] [Nonempty Q] (M : DFA Bool Q)
    (acc : Q → Bool) :
    InUniformBottleneck (Fintype.card Q) (fun x => acc (M.eval x)) ∧
    InPSPACE (fun x => acc (M.eval x)) ∧
    InUniformPermBottleneck 5 (fun x => acc (M.eval x)) := by
  have h1 : InUniformBottleneck (Fintype.card Q) (fun x => acc (M.eval x)) :=
    ⟨dfaToOnePassBottleneck M acc, dfaToOnePassBottleneck_run M acc⟩
  have hpos : 1 ≤ Fintype.card Q := Fintype.card_pos
  have hps : InPSPACE (fun x => acc (M.eval x)) :=
    cf91_uniform_bottleneck_subset_pspace (Fintype.card Q) hpos h1
  exact ⟨h1, hps, cf91_pspace_subset_width5_perm_bottleneck hps⟩

/-- **Bridge 3 (`cf91_finite_automata_one_pass_vs_pspace_bridge`):**
Every regular finite-list language compiled by `PNP.FiniteAutomata.compile words` /
`PNP.FiniteAutomata.decideWord words` is decided by a `1`-pass constant-width bottleneck machine
and hence lies in `InPSPACE = InUniformPermBottleneck 5`, contrasted with `TQBF ∈
InUniformPermBottleneck 5` (`2^{poly(n)}` passes) and width-`2` permutation impossibility. -/
theorem cf91_finite_automata_one_pass_vs_pspace_bridge (words : List (List Bool)) :
    Language.IsRegular ({ input | input ∈ words } : Language Bool) ∧
    (∀ input : List Bool, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    InUniformBottleneck (Fintype.card (PNP.FiniteAutomata.ListState words))
      (PNP.FiniteAutomata.decideWord words) ∧
    InUniformPermBottleneck 5 (PNP.FiniteAutomata.decideWord words) ∧
    InUniformPermBottleneck 5 qbfWord ∧
    (∀ P : PermBranchingProg 2 2, ∃ x : Fin 2 → Bool, P.eval x ≠ and2 x) := by
  have hne : Nonempty (PNP.FiniteAutomata.ListState words) :=
    ⟨(PNP.FiniteAutomata.compile words).start⟩
  have hdfa := dfa_in_pspace_and_width5_perm (PNP.FiniteAutomata.compile words)
    (PNP.FiniteAutomata.acceptState words)
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words,
    hdfa.1, hdfa.2.2, cf91_tqbf_in_width5_perm_bottleneck,
    cf91_width2_perm_cannot_compute_and2⟩

/-! ## Section 4: Bridge 4 — Bounded Computable Peano Proof Search (`PNP.ComputablePeanoProof`) -/

/-- Bounded-code Peano proof search predicate: returns `true` iff some proof code `d < 2 ^ k`
satisfies `PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true`. -/
def boundedPeanoProofExists (k φ : ℕ) : Bool :=
  (List.range (2 ^ k)).any (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ)

/-- Explicit depth-`k` binary `OR`-tree searching all `2 ^ k` proof codes starting from offset
`base` for a valid Peano proof of sentence code `φ`. -/
def peanoProofSearchTree (φ : ℕ) : (k : ℕ) → ℕ → AltTree k
  | 0, base => .leaf (PNP.ComputablePeanoProof.checkProofPeanoNat base φ)
  | k + 1, base =>
    .orNode (peanoProofSearchTree φ k base) (peanoProofSearchTree φ k (base + 2 ^ k))

private theorem peanoProofSearchTree_eval (φ : ℕ) :
    ∀ (k base : ℕ),
      (peanoProofSearchTree φ k base).eval =
        (List.range (2 ^ k)).any (fun i => PNP.ComputablePeanoProof.checkProofPeanoNat (base + i) φ)
  | 0, base => by
    simp [peanoProofSearchTree, AltTree.eval]
  | k + 1, base => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [hpow, List.range_add, List.any_append]
    simp only [peanoProofSearchTree, AltTree.eval, peanoProofSearchTree_eval φ k base,
      peanoProofSearchTree_eval φ k (base + 2 ^ k), List.any_map]
    congr 1
    exact List.any_congr rfl (fun i => by simp [Function.comp_apply, Nat.add_assoc])

/-- Executing `4 ^ k` passes of the `5`-state permutation bottleneck compiler on
`peanoProofSearchTree φ k 0` decides `boundedPeanoProofExists k φ`. -/
theorem prodRev_peanoProofSearchTree (k φ : ℕ) :
    prodRev (4 ^ k)
      (barrEvalStep altTreeStep k ⟨k, peanoProofSearchTree φ k 0⟩ gamma5 true 1) =
      if boundedPeanoProofExists k φ then gamma5 else 1 := by
  rw [prodRev_altTree (peanoProofSearchTree φ k 0) isFiveCycle_gamma5]
  rw [peanoProofSearchTree_eval φ k 0]
  simp only [zero_add]
  rfl

/-- Raw-word bounded Peano proof search language: interprets input `x : List Bool` as the
sentence Gödel code `bitsToNat x` and checks whether a Peano proof code `< 2 ^ x.length` exists. -/
def boundedPeanoProofLang (x : List Bool) : Bool :=
  boundedPeanoProofExists x.length (bitsToNat x)

/-- Implicit depth-`|x|` binary `OR`-tree step for `boundedPeanoProofLang`. -/
def peanoLangTreeStep (x : List Bool) (node : { bs : List Bool // bs.length ≤ x.length }) :
    NodeKind { bs : List Bool // bs.length ≤ x.length } :=
  if hlt : node.1.length < x.length then
    .orNode ⟨false :: node.1, hlt⟩ ⟨true :: node.1, hlt⟩
  else
    .leaf (PNP.ComputablePeanoProof.checkProofPeanoNat (bitsToNat node.1) (bitsToNat x))

private theorem evalNode_peanoLangTreeStep (x : List Bool) :
    ∀ (rem : ℕ) (node : { bs : List Bool // bs.length ≤ x.length }),
      node.1.length + rem = x.length →
      (evalNode (peanoLangTreeStep x) rem node = true ↔
        ∃ z : List Bool, z.length = rem ∧
          PNP.ComputablePeanoProof.checkProofPeanoNat
            (bitsToNat (z ++ node.1)) (bitsToNat x) = true) := by
  intro rem
  induction rem with
  | zero =>
    intro node hlen
    have hnot : ¬ node.1.length < x.length := by omega
    simp only [evalNode, peanoLangTreeStep, hnot, ↓reduceDIte]
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨z, hz, h⟩
      have hnil : z = [] := List.eq_nil_of_length_eq_zero hz
      subst hnil
      exact h
  | succ rem ih =>
    intro node hlen
    have hlt : node.1.length < x.length := by omega
    have hstep : peanoLangTreeStep x node =
        .orNode ⟨false :: node.1, hlt⟩ ⟨true :: node.1, hlt⟩ := by
      simp [peanoLangTreeStep, hlt]
    rw [evalNode, hstep, Bool.or_eq_true]
    rw [ih ⟨false :: node.1, hlt⟩ (by simp; omega), ih ⟨true :: node.1, hlt⟩ (by simp; omega)]
    constructor
    · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
      · exact ⟨z ++ [false], by simp [hz], by simpa [List.append_assoc] using h⟩
      · exact ⟨z ++ [true], by simp [hz], by simpa [List.append_assoc] using h⟩
    · rintro ⟨z, hz, h⟩
      have hne : z ≠ [] := by intro h0; subst h0; simp at hz
      have hlast := List.dropLast_append_getLast hne
      let pref := z.dropLast
      let b := z.getLast hne
      have hpref_len : pref.length = rem := by
        simp [pref, List.length_dropLast, hz]
      rw [← hlast, List.append_assoc] at h
      cases hb : b
      · exact Or.inl ⟨pref, hpref_len, by simpa [pref, b, hb] using h⟩
      · exact Or.inr ⟨pref, hpref_len, by simpa [pref, b, hb] using h⟩

/-- Uniform polynomial-depth implicit tree family for `boundedPeanoProofLang`. -/
def peanoLangTreeFamily : UniformTreeFamily where
  depth n := n
  depth_poly := polyBounded_id
  nodeSpace n := Nat.size (n + 1) + n
  nodeSpace_poly := polyBounded_add (polyBounded_size (polyBounded_add_const polyBounded_id 1))
    polyBounded_id
  Node x := { bs : List Bool // bs.length ≤ x.length }
  encodeNode x node := encodeBoundedBits x.length node.1
  decodeNode x code := decodeBoundedBits x.length code
  encodeNode_length _ node := encodeBoundedBits_length node.2
  decodeNode_encode _ node := decodeBoundedBits_encode node
  root _ := ⟨[], Nat.zero_le _⟩
  treeStep := peanoLangTreeStep

/-- Evaluating `peanoLangTreeFamily` at its root equals `boundedPeanoProofLang x`. -/
theorem peanoLangTreeFamily_eval (x : List Bool) :
    evalNode (peanoLangTreeFamily.treeStep x) (peanoLangTreeFamily.depth x.length)
      (peanoLangTreeFamily.root x) = boundedPeanoProofLang x := by
  apply Bool.eq_iff_iff.mpr
  unfold peanoLangTreeFamily boundedPeanoProofLang boundedPeanoProofExists
  dsimp only
  rw [evalNode_peanoLangTreeStep x x.length ⟨[], Nat.zero_le _⟩ (by simp)]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z, hz, hchk⟩
    rw [List.append_nil] at hchk
    refine ⟨bitsToNat z, ?_, hchk⟩
    rw [List.mem_range, ← hz]
    exact bitsToNat_lt_two_pow z
  · rintro ⟨d, hd, hchk⟩
    rw [List.mem_range] at hd
    refine ⟨natToBits x.length d, natToBits_length x.length d, ?_⟩
    rw [List.append_nil, bitsToNat_natToBits_of_lt hd]
    exact hchk

/-- **Bridge 4 (`cf91_computable_peano_proof_bridge`):**
Unites primitive-recursive Peano proof checking (`checkProofPeanoNat_primrec`,
`primrecPred_proof_peano`) with Cai–Furst width-`5` permutation bottleneck execution of bounded
Peano proof search (`prodRev_peanoProofSearchTree`, `boundedPeanoProofLang ∈
InUniformPermBottleneck 5 ∩ InPSPACE`). -/
theorem cf91_computable_peano_proof_bridge :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (∀ k φ : ℕ,
      prodRev (4 ^ k)
        (barrEvalStep altTreeStep k ⟨k, peanoProofSearchTree φ k 0⟩ gamma5 true 1) =
        if boundedPeanoProofExists k φ then gamma5 else 1) ∧
    InUniformPermBottleneck 5 boundedPeanoProofLang ∧
    InPSPACE boundedPeanoProofLang := by
  have h5 : InUniformPermBottleneck 5 boundedPeanoProofLang :=
    inUniformPermBottleneck5_of_treeFamily peanoLangTreeFamily peanoLangTreeFamily_eval
  exact ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.primrecPred_proof_peano,
    prodRev_peanoProofSearchTree,
    h5,
    (cf91_pspace_eq_width5_perm_bottleneck boundedPeanoProofLang).mpr h5⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`cf91_grand_barrier_atlas_synthesis`):**
Capstone synthesis uniting the complete Cai–Furst (1991) `PSPACE = UniformBottleneck(5)`
characterization, width-`2` impossibility, `S₃`/`S₄` solvability versus `A₅` perfection,
`3`-bit minimality, and all four executable `decide` witnesses with the choice-free constructive
non-uniform lower-bound core (`unconditional_constructive_separations_choice_free`) and the
four-barrier synthesis (`four_barrier_and_escape_route_synthesis`) of `PNP.GrandBarrierSynthesis`. -/
theorem cf91_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Cai–Furst (1991) Flagship Equivalence (`PSPACE = UniformBottleneck(W)` for all `W ≥ 5`):
    ((∀ L : List Bool → Bool, InPSPACE L ↔ InUniformBottleneck 5 L) ∧
      (∀ L : List Bool → Bool, InPSPACE L ↔ InUniformPermBottleneck 5 L) ∧
      (∀ W : ℕ, 5 ≤ W → ∀ L : List Bool → Bool, InPSPACE L ↔ InUniformBottleneck W L) ∧
      InUniformPermBottleneck 5 qbfWord) ∧
    -- (2) Width-`2` Impossibility & Solvable-vs-Perfect Group Sharpness (`3` Bits = `5` States):
    ((∀ P : PermBranchingProg 2 2, ∃ x : Fin 2 → Bool, P.eval x ≠ and2 x) ∧
      derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥ ∧
      derivedSeries (Equiv.Perm (Fin 4)) 3 = ⊥ ∧
      ¬ Group.IsSolvable (Equiv.Perm (Fin 5)) ∧
      (∀ n : ℕ, derivedSeries (alternatingGroup (Fin 5)) n = ⊤) ∧
      (Nat.clog 2 5 = 3 ∧ 2 ^ 2 = 4 ∧ 4 < 5 ∧ 5 ≤ 2 ^ 3)) ∧
    -- (3) Choice-Free Constructive Core (`GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-Barrier Synthesis (`GrandBarrierSynthesis`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨cf91_pspace_eq_three_bit_bottleneck, cf91_pspace_eq_width5_perm_bottleneck,
      fun _ hW L => cf91_pspace_eq_widthW_bottleneck hW L, cf91_tqbf_in_width5_perm_bottleneck⟩,
    ⟨cf91_width2_perm_cannot_compute_and2, s3_derivedSeries_two_eq_bot,
      s4_derivedSeries_three_eq_bot, s5_not_isSolvable, a5_derivedSeries_eq_top, by decide⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨hbar.2.1.1, hbar.2.2.2.1⟩⟩

end PNP.PSPACEThreeBitBottleneckCF91Atlas

