/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import PNP.Krentel88OptPHierarchyAndSharpnessTheorem

/-!
# Krentel (1988) `OptP` Complexity Atlas & Cross-Module Structural Bridges

This atlas connects the four flagship theorems of Mark W. Krentel, *"The complexity of optimization
problems"*, *Journal of Computer and System Sciences* **36**(3):490–509 (June 1988),
`doi:10.1016/0022-0000(88)90039-6`, to five live modules in the repository:

1. **Finite-State Trace Automata vs. Adaptive `k`-Query Trees (`PNP.FiniteAutomata`):**
   compiles the set of length-`k` oracle answer traces yielding any target value `v` in an
   `AdaptiveQueryTree` into a concrete finite-state `DFA` via `FiniteAutomata.compile`, proving
   exact `compile_accepts` and executable `decideWord_iff` agreement and regularity for every
   bounded-query `FPNPMachine`.
2. **Effective Binary-Search Optimization & Primitive-Recursive PA Proof Search
   (`PNP.ComputablePeanoProof`):**
   defines bounded-code maximum PA proof search `maxBoundedPeanoProofCode φ B` over
   `checkProofPeanoNat`, proves exact `B`-query adaptive binary-search recovery, and pairs it with
   `checkProofPeanoNat_primrec`, `checkProofBlueprint_eval_nat`, and `primrecPred_proof_peano`.
3. **Exact Bit-Codec Isomorphism & CKS Alternation / `DSPACE` Bridge
   (`PNP.CKSAPTimeEqPSPACETheorem`):**
   proves the exact bit-level identities `bitsVal = binToNat` and `(bitsOf W i).reverse =
   natToBitsMSB W i`, and compiles any `OptPMachine` threshold query `"k ≤ M.optMax x"` into a
   1-block existential `QPred` decided by `sigmaATM` and `dfsEval` via `sigmaATM_eval` and
   `sigma_in_dspace`.
4. **Bit-by-Bit `MAX-WEIGHT-SAT` Downward Self-Reduction vs. `TQBF` Local Tests
   (`PNP.SelfReduciblePSPACE`):**
   constructs `maxWeightSATFormula` on `FiniteSearch.Formula n` via `Formula.restrict`, proves it
   maximizes `bitsToNatMSB` over all satisfying assignments and matches `evalQBF (replicate n true)`,
   and pairs it with `passesQBFLocalTests_iff_correct` and `encodeQBF_restrict_length_lt`.
5. **Grand Atlas Synthesis (`PNP.GrandBarrierSynthesis`):**
   unites all four Krentel (1988) flagship theorems with
   `unconditional_constructive_separations_choice_free` and
   `four_barrier_and_escape_route_synthesis`, keeping unrelativized `P vs NP` strictly open.
-/

set_option autoImplicit false

namespace PNP.Krentel88

open PNP.SATCertificate (Word)
open PNP.FiniteSearch (Formula Assignment extend)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` — Trace Languages of Adaptive `k`-Query Trees -/

/-- Explicit list of all length-`k` oracle answer vectors along which `T.evalAlong h = v`. -/
def adaptiveTreeAcceptingTraces {Q : Type*} (T : AdaptiveQueryTree Q) (k v : ℕ) : List Word :=
  (wordsOfLenList k).filter fun h => T.evalAlong h == v

/-- Concrete compiled finite-state DFA recognizing the length-`k` oracle traces of `T` that
produce output `v`, built directly via `PNP.FiniteAutomata.compile`. -/
def adaptiveTreeTraceDFA {Q : Type*} (T : AdaptiveQueryTree Q) (k v : ℕ) :
    DFA Bool (PNP.FiniteAutomata.ListState (adaptiveTreeAcceptingTraces T k v)) :=
  PNP.FiniteAutomata.compile (adaptiveTreeAcceptingTraces T k v)

/-- **Bridge Theorem 1A (`adaptiveTreeTraceDFA_accepts`):**
for every `h : Word`, the compiled DFA `adaptiveTreeTraceDFA T k v` (and executable decider
`FiniteAutomata.decideWord`) accepts `h` iff `h.length = k` and `T.evalAlong h = v`. -/
theorem adaptiveTreeTraceDFA_accepts {Q : Type*} (T : AdaptiveQueryTree Q) (k v : ℕ) (h : Word) :
    (h ∈ (adaptiveTreeTraceDFA T k v).accepts ↔ h.length = k ∧ T.evalAlong h = v) ∧
    (PNP.FiniteAutomata.decideWord (adaptiveTreeAcceptingTraces T k v) h = true ↔
      h.length = k ∧ T.evalAlong h = v) := by
  have hmem : h ∈ adaptiveTreeAcceptingTraces T k v ↔ h.length = k ∧ T.evalAlong h = v := by
    simp only [adaptiveTreeAcceptingTraces, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨hh, hev⟩
      have hlen : ∀ k' (w : Word), w ∈ wordsOfLenList k' → w.length = k' := by
        intro k'; induction k' with
        | zero => intro w hw; simp [wordsOfLenList] at hw; subst hw; rfl
        | succ k' ih =>
          intro w hw; simp only [wordsOfLenList, List.mem_append, List.mem_map] at hw
          rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih u hu]
      exact ⟨hlen k h hh, hev⟩
    · rintro ⟨hlen, hev⟩
      exact ⟨(wordsOfLenList_spec k).2 h hlen, hev⟩
  exact ⟨(PNP.FiniteAutomata.compile_accepts _ h).trans hmem,
    (PNP.FiniteAutomata.decideWord_iff _ h).trans hmem⟩

/-- **Bridge Theorem 1B (`fpNPMachine_trace_language_regular`):**
for every `FPNPMachine M`, input `x`, and target output `v`, the set of exact-length oracle traces
yielding `v` is regular (recognized by `adaptiveTreeTraceDFA (M.toTree x) (M.qBound x.length) v`),
and the actual execution trace `M.runTrace x` is accepted iff `M.eval x = v`. -/
theorem fpNPMachine_trace_language_regular (M : FPNPMachine) (x : Word) (v : ℕ) :
    Language.IsRegular
      ({h : Word | h.length = M.qBound x.length ∧ M.finish x h = v} : Language Bool) ∧
    (M.runTrace x ∈ (adaptiveTreeTraceDFA (M.toTree x) (M.qBound x.length) v).accepts ↔
      M.eval x = v) := by
  set k := M.qBound x.length
  constructor
  · have hreg := PNP.FiniteAutomata.list_language_regular
      (adaptiveTreeAcceptingTraces (M.toTree x) k v)
    have heq :
        ({h : Word | h.length = k ∧ M.finish x h = v} : Language Bool) =
        {input | input ∈ adaptiveTreeAcceptingTraces (M.toTree x) k v} := by
      ext h
      have hacc := (adaptiveTreeTraceDFA_accepts (M.toTree x) k v h).1
      rw [adaptiveTreeTraceDFA, PNP.FiniteAutomata.compile_accepts] at hacc
      change h.length = k ∧ M.finish x h = v ↔ h ∈ adaptiveTreeAcceptingTraces (M.toTree x) k v
      rw [hacc]
      constructor
      · rintro ⟨hlen, hfin⟩; exact ⟨hlen, by rw [M.toTree_evalAlong x h hlen]; exact hfin⟩
      · rintro ⟨hlen, hev⟩; exact ⟨hlen, by rw [← M.toTree_evalAlong x h hlen]; exact hev⟩
    rw [heq]; exact hreg
  · rw [(adaptiveTreeTraceDFA_accepts (M.toTree x) k v (M.runTrace x)).1,
      M.toTree_evalAlong x (M.runTrace x) (M.runTrace_length x)]
    simp [k, FPNPMachine.eval]

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` — Bounded PA Proof Optimization -/

/-- Maximum valid Peano Arithmetic proof code `< 2 ^ B` for sentence code `φ` (or `0` if none
exists below `2 ^ B`), computed over the primitive-recursive checker `checkProofPeanoNat`. -/
def maxBoundedPeanoProofCode (φ B : ℕ) : ℕ :=
  ((Finset.range (2 ^ B)).filter fun d =>
    PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true).sup id

/-- `maxBoundedPeanoProofCode φ B` is strictly less than `2 ^ B`. -/
theorem maxBoundedPeanoProofCode_lt (φ B : ℕ) : maxBoundedPeanoProofCode φ B < 2 ^ B := by
  unfold maxBoundedPeanoProofCode
  by_cases hne : ((Finset.range (2 ^ B)).filter fun d =>
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true).Nonempty
  · obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [hsup]; exact Finset.mem_range.mp (Finset.mem_filter.mp hd).1
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.sup_empty, Nat.bot_eq_zero]
    exact Nat.two_pow_pos B

/-- **Bridge Theorem 2 (`peanoProofSearch_krentel_bridge`):**
exact `B`-query adaptive binary search recovers `maxBoundedPeanoProofCode φ B` for every sentence
code `φ` and bit-budget `B`, deciding bounded PA provability (`∃ d < 2 ^ B, Proof Peano d φ`),
paired with primitive-recursiveness (`checkProofPeanoNat_primrec`), `PR.Blueprint` soundness
(`checkProofBlueprint_eval_nat`), and `PrimrecPred` (`primrecPred_proof_peano`). -/
theorem peanoProofSearch_krentel_bridge (φ B : ℕ) :
    binarySearchRun (fun k => decide (k ≤ maxBoundedPeanoProofCode φ B)) B =
      maxBoundedPeanoProofCode φ B ∧
    ((∃ d < 2 ^ B, Proof Peano d φ) ↔
      (PNP.ComputablePeanoProof.checkProofPeanoNat 0 φ = true ∨
        0 < maxBoundedPeanoProofCode φ B)) ∧
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ d, PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
      Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) := by
  refine ⟨optP_binarySearch_exact (maxBoundedPeanoProofCode_lt φ B), ?_,
    PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    fun d => PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat d φ,
    PNP.ComputablePeanoProof.primrecPred_proof_peano⟩
  constructor
  · rintro ⟨d, hd_lt, hd_pf⟩
    have hchk : PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true :=
      (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hd_pf
    by_cases hd0 : d = 0
    · subst hd0; exact Or.inl hchk
    · right
      have hle : d ≤ maxBoundedPeanoProofCode φ B :=
        Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, hchk⟩)
      omega
  · rintro (h0 | hpos)
    · exact ⟨0, Nat.two_pow_pos B, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff 0 φ).mp h0⟩
    · by_cases hne : ((Finset.range (2 ^ B)).filter fun d =>
          PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true).Nonempty
      · obtain ⟨d, hd⟩ := hne
        obtain ⟨hd_r, hd_chk⟩ := Finset.mem_filter.mp hd
        exact ⟨d, Finset.mem_range.mp hd_r,
          (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp hd_chk⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [maxBoundedPeanoProofCode, hne] at hpos

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` — Codecs & `APTIME = PSPACE` -/

/-- Exact LSB-first codec equality between `CKSAPTimeEqPSPACETheorem.bitsVal` and `Krentel88.binToNat`. -/
theorem bitsVal_eq_binToNat (w : Word) :
    PNP.CKSAPTimeEqPSPACETheorem.bitsVal w = binToNat w := by
  induction w with
  | nil => rfl
  | cons b tl ih => simp [PNP.CKSAPTimeEqPSPACETheorem.bitsVal, binToNat, ih]

/-- Exact fixed-width reversal isomorphism between `CKSAPTimeEqPSPACETheorem.bitsOf` (LSB-first)
and `Krentel88.natToBitsMSB` (MSB-first). -/
theorem bitsOf_reverse_eq_natToBitsMSB (W i : ℕ) :
    (PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i).reverse = natToBitsMSB W i := by
  apply bitsToNatMSB_inj_of_length_eq (by simp)
  rw [bitsToNatMSB_natToBitsMSB_mod, ← binToNat_reverse, List.reverse_reverse,
    ← bitsVal_eq_binToNat, PNP.CKSAPTimeEqPSPACETheorem.bitsVal_bitsOf]

/-- **Bridge Theorem 3 (`krentel_cks_alternation_and_dspace_bridge`):**
for every `OptPMachine M`, input `x`, and threshold `k`, the threshold query `"k ≤ M.optMax x"`
is an exact 1-block existential `QPred` over `m := M.witLen x` bits decided both by
`sigmaATM m V` (in `m + 1` alternating steps) and by `dfsEval` (with stack depth `≤ m + 1`),
paired directly with the exact `bitsVal = binToNat` codec bridge and `2^q` leaf-bound. -/
theorem krentel_cks_alternation_and_dspace_bridge (M : OptPMachine) (x : Word) (k : ℕ) :
    let m := M.witLen x
    let V : List Word → Bool := fun ys =>
      match ys with
      | [w] => M.valid x w && decide (k ≤ M.val x w)
      | _ => false
    ((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (1 * (m + 1)) ⟨1, true, [], []⟩ = true ↔
      k ≤ M.optMax x) ∧
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, true, [], []⟩ (1 * (m + 1)) [] = true ↔
      k ≤ M.optMax x) ∧
    (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, true, [], []⟩ (1 * (m + 1)) [] t' q →
      q.length ≤ m + 1 ∧ ∀ i ∈ q, i < 2) := by
  intro m V
  have hqpred : PNP.CKSAPTimeEqPSPACETheorem.QPred m V 1 true [] ↔ k ≤ M.optMax x := by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, V, Bool.and_eq_true,
      decide_eq_true_eq]
    exact (M.le_optMax_iff x k).symm
  obtain ⟨hdfs, hcalls⟩ := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 1 true
  refine ⟨(PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval m V 1 true []).trans hqpred,
    hdfs.trans hqpred, fun t' q hc => by simpa [Nat.one_mul] using hcalls t' q hc⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` — Downward Self-Reducible `MAX-WEIGHT-SAT` -/

/-- Purely existential `evalQBF` over `n` variables, casting `Formula n` along `List.length_replicate`. -/
def evalQBFExists {n : ℕ} (f : Formula n) : Bool :=
  PNP.SelfReduciblePSPACE.evalQBF (List.replicate n true) (List.length_replicate.symm ▸ f)

/-- Exact bit-by-bit downward self-reduction computing `MAX-WEIGHT-SAT` directly on
`PNP.FiniteSearch.Formula n` via `Formula.restrict` and `evalQBFExists`. -/
def maxWeightSATFormula : {n : ℕ} → Formula n → ℕ
  | 0, _ => 0
  | n + 1, f =>
    if evalQBFExists (f.restrict true) then
      2 ^ n + maxWeightSATFormula (f.restrict true)
    else
      maxWeightSATFormula (f.restrict false)

/-- `maxWeightSATFormula f < 2 ^ n` for every `f : Formula n`. -/
theorem maxWeightSATFormula_lt : ∀ {n : ℕ} (f : Formula n), maxWeightSATFormula f < 2 ^ n
  | 0, _ => by simp [maxWeightSATFormula]
  | n + 1, f => by
    simp only [maxWeightSATFormula]
    have h1 := maxWeightSATFormula_lt (f.restrict true)
    have h2 := maxWeightSATFormula_lt (f.restrict false)
    rw [pow_succ']
    split_ifs <;> omega

/-- Purely existential `evalQBF (List.replicate n true) f` agrees with `FiniteSearch.sat f`. -/
theorem evalQBF_replicate_true_eq_sat : ∀ {n : ℕ} (f : Formula (List.replicate n true).length),
    PNP.SelfReduciblePSPACE.evalQBF (List.replicate n true) f = PNP.FiniteSearch.sat f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [List.replicate_succ, PNP.SelfReduciblePSPACE.evalQBF, PNP.FiniteSearch.sat]
    rw [evalQBF_replicate_true_eq_sat (f.restrict false),
      evalQBF_replicate_true_eq_sat (f.restrict true)]

/-- Uncast corollary: `evalQBFExists f = FiniteSearch.sat f` for every `f : Formula n`. -/
theorem evalQBFExists_eq_sat {n : ℕ} (f : Formula n) :
    evalQBFExists f = PNP.FiniteSearch.sat f := by
  have hgen : ∀ {m : ℕ} (h : m = (List.replicate n true).length) (g : Formula m),
      PNP.SelfReduciblePSPACE.evalQBF (List.replicate n true) (h ▸ g) = PNP.FiniteSearch.sat g := by
    intro m h g; subst h; exact evalQBF_replicate_true_eq_sat g
  exact hgen List.length_replicate.symm f

private theorem bitsToNatMSB_ofFn_extend (b : Bool) {n : ℕ} (a : Assignment n) :
    bitsToNatMSB (List.ofFn (extend b a)) =
      (if b then 2 ^ n else 0) + bitsToNatMSB (List.ofFn a) := by
  have hcons : List.ofFn (extend b a) = b :: List.ofFn a := by
    rw [List.ofFn_succ]; rfl
  rw [hcons, bitsToNatMSB_cons, List.length_ofFn]
  cases b <;> simp

/-- **Bridge Theorem 4 (`maxWeightSATFormula_selfReducible_bridge`):**
for every `f : Formula n`, `maxWeightSATFormula f`:
1. maximizes `bitsToNatMSB (List.ofFn a)` over all satisfying assignments `a : Assignment n`,
2. attains its maximum at `a* := fun i => (natToBitsMSB n (maxWeightSATFormula f)).getD i.val false`
   whenever `evalQBFExists f = true`, and
3. pairs directly with `SelfReduciblePSPACE.passesQBFLocalTests_iff_correct` and strict bit-length
   shrinkage `encodeQBF_restrict_length_lt` at each variable restriction step. -/
theorem maxWeightSATFormula_selfReducible_bridge {n : ℕ} (f : Formula n) :
    (∀ a : Assignment n, f.eval a = true → bitsToNatMSB (List.ofFn a) ≤ maxWeightSATFormula f) ∧
    (evalQBFExists f = true →
      f.eval (fun i => (natToBitsMSB n (maxWeightSATFormula f)).getD i.val false) = true) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs g, PNP.SelfReduciblePSPACE.qbfLocalTest run qs g = true) ↔
        ∀ qs g, run qs g = some (PNP.SelfReduciblePSPACE.evalQBF qs g)) ∧
    (∀ (q : Bool) (qs : List Bool) (g : Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (g.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) g).length) := by
  have hcore : ∀ {m : ℕ} (g : Formula m),
      (∀ a : Assignment m, g.eval a = true → bitsToNatMSB (List.ofFn a) ≤ maxWeightSATFormula g) ∧
      (evalQBFExists g = true →
        g.eval (fun i => (natToBitsMSB m (maxWeightSATFormula g)).getD i.val false) = true) := by
    intro m; induction m with
    | zero =>
      intro g
      refine ⟨fun a _ => by simp [maxWeightSATFormula], fun hq => ?_⟩
      rw [evalQBFExists_eq_sat] at hq
      have h1 : (fun i : Fin 0 => (natToBitsMSB 0 (maxWeightSATFormula g)).getD i.val false) =
          Fin.elim0 := funext fun i => i.elim0
      rw [h1]; exact hq
    | succ m ih =>
      intro g
      obtain ⟨hmaxT, hattT⟩ := ih (g.restrict true)
      obtain ⟨hmaxF, hattF⟩ := ih (g.restrict false)
      have hsat_iff_T : evalQBFExists (g.restrict true) = true ↔
          PNP.FiniteSearch.Satisfiable (g.restrict true) := by
        rw [evalQBFExists_eq_sat, PNP.FiniteSearch.sat_iff_satisfiable]
      constructor
      · intro a ha
        have hext : extend (a 0) (fun i => a i.succ) = a := funext (Fin.cases rfl fun _ => rfl)
        have hres : (g.restrict (a 0)).eval (fun i => a i.succ) = true := by
          rw [Formula.eval_restrict, hext]; exact ha
        rw [← hext, bitsToNatMSB_ofFn_extend]
        simp only [maxWeightSATFormula]
        cases ha0 : a 0 with
        | true =>
          rw [ha0] at hres
          have hT : evalQBFExists (g.restrict true) = true := hsat_iff_T.mpr ⟨_, hres⟩
          simp only [hT, ↓reduceIte]
          have := hmaxT (fun i => a i.succ) hres; omega
        | false =>
          rw [ha0] at hres
          have hlt := bitsToNatMSB_lt_two_pow (List.ofFn (fun i : Fin m => a i.succ))
          rw [List.length_ofFn] at hlt
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          split_ifs with hT
          · omega
          · exact hmaxF (fun i => a i.succ) hres
      · intro hq
        have hget : ∀ (b : Bool) (v : ℕ), v < 2 ^ m →
            (fun i : Fin (m + 1) =>
              (natToBitsMSB (m + 1) ((if b then 2 ^ m else 0) + v)).getD i.val false) =
            extend b (fun j : Fin m => (natToBitsMSB m v).getD j.val false) := by
          intro b v hv
          have hword : natToBitsMSB (m + 1) ((if b then 2 ^ m else 0) + v) =
              b :: natToBitsMSB m v := by
            apply bitsToNatMSB_inj_of_length_eq (by simp)
            rw [bitsToNatMSB_natToBitsMSB (by cases b <;> (simp; rw [pow_succ']; omega)),
              bitsToNatMSB_cons, natToBitsMSB_length, bitsToNatMSB_natToBitsMSB hv]
            cases b <;> simp
          rw [hword]; funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        simp only [maxWeightSATFormula]
        by_cases hT : evalQBFExists (g.restrict true) = true
        · simp only [hT, ↓reduceIte]
          have h1 := hget true (maxWeightSATFormula (g.restrict true)) (maxWeightSATFormula_lt _)
          simp only [↓reduceIte] at h1
          rw [h1, ← Formula.eval_restrict]; exact hattT hT
        · have hTf : evalQBFExists (g.restrict true) = false := Bool.eq_false_iff.mpr hT
          simp only [hTf, Bool.false_eq_true, ↓reduceIte]
          have hF : evalQBFExists (g.restrict false) = true := by
            rw [evalQBFExists_eq_sat] at hq hTf ⊢
            simp only [PNP.FiniteSearch.sat, hTf, Bool.or_false] at hq
            exact hq
          have h1 := hget false (maxWeightSATFormula (g.restrict false)) (maxWeightSATFormula_lt _)
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
          rw [h1, ← Formula.eval_restrict]; exact hattF hF
  exact ⟨(hcore f).1, (hcore f).2,
    fun run => PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run,
    fun q qs g b => PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs g b⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` — Grand Krentel (1988) Atlas -/

/-- **Grand Krentel (1988) `OptP` Complexity Atlas (`krentel88_optP_complexity_grand_atlas`):**
unites all four flagship theorems of Krentel (1988) —
1. Exact `OptP[z]` ↔ `FP^{NP[z]}` binary-search and oracle-answer-vector characterization
   (`fpNPConst_iff_optPClosure_const`, `fpNPLog_iff_optPLogClosure`, `fpNP_iff_optPPolyClosure`),
2. Concrete `MAX-WEIGHT-SAT` `≤ₘ`-completeness for `OptP` (`maxWeightSat_optP_complete`) together
   with `MAX-CLAUSE-SAT ∈ OptP[O(log n)]` and `MAX-CLIQUE ∈ OptP[O(log n)]`,
3. Constant-query collapse `FP^{NP[k+1]} ⊆ FP^{NP[k]} → P = NP` (`krentel88_query_collapse_implies_P_eq_NP`),
   logarithmic collapse `OptP ⊆ OptP[O(log n)] → P = NP`, and exact `FP = OptP ↔ P = NP`,
4. Unconditional `2^k < 2^{k+1}` leaf-bound sharpness and concrete kernel-checked witnesses —
with the repository's unconditional constructive separation core
(`unconditional_constructive_separations_choice_free`) and four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`), keeping unrelativized `P vs NP` strictly open. -/
theorem krentel88_optP_complexity_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Flagship Theorem 1: exact `OptP[z]` ↔ `FP^{NP[z]}` characterizations:
    ((∀ k f, InFPNPConst k f ↔ OptPClosure (fun _ => k) f) ∧
     (∀ f, InFPNPLog f ↔ OptPLogClosure f) ∧
     (∀ f, InFPNP f ↔ OptPPolyClosure f)) ∧
    -- (2) Flagship Theorem 2: concrete `MAX-WEIGHT-SAT` completeness + `O(log n)` problems:
    ((OptP maxWeightSatWord ∧ ∀ f, OptP f → MetricRed f maxWeightSatWord) ∧
     OptPLog maxClauseSatWord ∧ OptPLog maxCliqueWord) ∧
    -- (3) Flagship Theorem 3: query-hierarchy collapse, logarithmic collapse, & `FP = OptP ↔ P = NP`:
    ((∀ k, (∀ f, InFPNPConst (k + 1) f → InFPNPConst k f) →
        SATCertificate.InP SATCertificate.satWord ∧
        ∀ L, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L) ∧
     ((∀ f, OptP f → OptPLog f) →
        ∀ L, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L) ∧
     ((∀ f, OptP f → InFP f) ↔
        ∀ L, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L)) ∧
    -- (4) Flagship Theorem 4: unconditional leaf-bound sharpness & kernel-checked witnesses:
    ((∀ (T : AdaptiveQueryTree Word) (k : ℕ), T.depth ≤ k →
        ¬ (Finset.range (2 ^ (k + 1)) ⊆ T.leafValues)) ∧
     maxWeightSatCNF 4 witnessCNF4 = 13 ∧
     binarySearchRun (fun k => decide (k ≤ maxWeightSatCNF 4 witnessCNF4)) 4 = 13 ∧
     witnessTree3.eval witnessOracle3 = 42 ∧
     maxWeightSatCNF 3 witnessUnsatCNF3 = 0 ∧
     maxClauseSatCNF 3 witnessUnsatCNF3 = 3) ∧
    -- (5) Structural bridge to `GrandBarrierSynthesis` (choice-free core & 4-barrier panorama):
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬PNP.OracleCounterexample.RelativizedQ4)) := by
  refine ⟨⟨fpNPConst_iff_optPClosure_const, fpNPLog_iff_optPLogClosure, fpNP_iff_optPPolyClosure⟩,
    ⟨maxWeightSat_optP_complete, maxClauseSat_in_optPLog, maxClique_in_optPLog⟩,
    ⟨fun k h => ⟨(krentel88_query_collapse_implies_P_eq_NP k h).2.1,
        (krentel88_query_collapse_implies_P_eq_NP k h).2.2⟩,
      krentel88_optP_subset_optPLog_implies_P_eq_NP,
      krentel88_fp_eq_optP_iff_P_eq_NP⟩,
    ⟨fun T k hk => adaptiveTree_cannot_compute_k_plus_one_independent_bits T k hk,
      witness_binarySearch_maxWeightSat4.1,
      witness_binarySearch_maxWeightSat4.2.2.2,
      witness_lexMax_adaptiveTrace3.2.1,
      witness_maxClauseSat_vs_maxWeightSat3.1,
      witness_maxClauseSat_vs_maxWeightSat3.2.1⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      let h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1
      ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1⟩⟩⟩

end PNP.Krentel88
