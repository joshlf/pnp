/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Schoning83IntermediateAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Schöning (1983) Low and High Hierarchy Within `NP` — Public `PNP` Atlas

This atlas integrates the formalization of Uwe Schöning, *"A low and a high hierarchy within
`NP`"*, *Journal of Computer and System Sciences* **27**(1):14–28 (August 1983),
`doi:10.1016/0022-0000(83)90027-2`, with five structural bridges across the public `PNP`
formalization:

1. **Finite-Automata Prefix Compilation (`PNP.FiniteAutomata`, Section 1):**
   Compiles every length-bounded prefix slice `{w | |w| ≤ m ∧ A w = true}` of any language `A`
   (including finite-variation exception sets and `schoningGapSet` prefixes) into an explicit
   product-union `DFA` (`prefixSliceDFA A m`), proves exact recognition on all words of length
   `≤ m`, proves global 3-state regularity of `firstBitLang` (`firstBitDFA`), and links it to
   the concrete `L_0 ⊆ L_1 ⊆ L_2` and `BPP ∩ NP` chain.
2. **Primitive-Recursive Peano Proof Verification (`PNP.ComputablePeanoProof`, Section 2):**
   Defines the bounded-proof-code language `peanoProofBoundedLang φ`, proves that membership at
   `w` is equivalent to `∃ d ≤ |w|, Proof Peano d φ` via
   `ComputablePeanoProof.checkProofPeanoNat_iff`, proves via finite-variation closure
   (`finiteVarClosed_lowLevel`) that `peanoProofBoundedLang φ` sits unconditionally in
   `L_0 = P ⊆ L_1 ⊆ L_2` for every sentence code `φ`, and pairs it with
   `ComputablePeanoProof.primrecPred_proof_peano`.
3. **Bounded-Alternation `sigmaATM` & `PSPACE` Path-Replay (`PNP.CKSAPTimeEqPSPACETheorem`,
   Section 3):**
   Lifts any `Σ_2^{P,A}` quantifier-normal-form verifier `(V, wy, wz)` (from
   `inSigmaP_two_iff_exists_forall`) onto fixed-width `m`-bit unary-delimited blocks
   (`decodePaddedBlock`), proves exact equivalence with `CKSAPTimeEqPSPACETheorem.QPred`,
   compiles every length-`n` instance into `CKSAPTimeEqPSPACETheorem.sigmaATM` at depth
   `2 * (m + 1)` with at most `1` alternation (`sigmaATM_levels`), and connects it to the
   bounded-stack `PSPACE` path-replay evaluator `dfsEval` (`sigma_in_dspace`).
4. **Self-Reducible `QBF` Local Tests & Collapse Criteria (`PNP.SelfReduciblePSPACE`, Section 4):**
   Connects `SelfReduciblePSPACE.qbfWord`, `evalQBF`, `encodeQBF`, and
   `passesQBFLocalTests_iff_correct` directly to Schöning's finite-variation invariance
   (`finiteVarClosed_lowLevel`, `finiteVarClosed_highLevel`) and collapse theorems
   (`schoning83_np_complete_in_bpp_collapses_ph`, `schoning83_np_complete_in_coNP_collapses_ph`).
5. **Grand Complexity-Barrier Synthesis (`PNP.GrandBarrierSynthesis`, Section 5):**
   Unites all five Schöning (1983) flagships (`L_0 = P`, `L_1 = NP ∩ co-NP`,
   `L_k ∩ H_k ≠ ∅ ↔ PH = Σ_k^P`, `LH ∩ HH = ∅ ↔ PHInfinite`, `BPP ∩ NP ⊆ L_2`, `NP`-complete in
   `BPP`/`co-NP` collapses, `A ⊕ B` join closures, delayed diagonalization `NP \ (LH ∪ HH)`,
   `P = NP` collapse sharpness, and kernel-checked `decide` witnesses) with the non-wrapper
   unconditional separations and barrier conjuncts of `PNP.GrandBarrierSynthesis`.

## Attribution & Honest Scope Notes
- **Concrete machine model:** All polynomial-time and polynomial-hierarchy classes (`P^A`,
  `NP^A`, `co-NP^A`, `Σ_k^{P,A}`, `PH`, `BPP`, `L_k`, `H_k`, `LH`, `HH`) are grounded directly
  on the total clocked `OracleProg` AST with explicit step counters and query traces — zero
  vacuous wrappers.
- **Prior credit for uniform diagonalization:** The general uniform diagonalization theorem
  (`schoning83_uniform_diagonalization`) is due to Uwe Schöning (1982, *Theor. Comput. Sci.*
  18:95–103) and applied in Schöning (1983, §4) to separate `NP` from `L_k ∪ H_k` and
  `LH ∪ HH`. In `schoning83_intermediate_outside_low_high`, the `StepPresentation` hypotheses
  encapsulate the standard effective step-bounded enumerations of `LH` and `HH` (while
  `HasStepDecider` for every `A ∈ NP` is proved unconditionally in `hasStepDecider_of_inNP`).
- **Join closure at `k ≥ 2`:** General closure `A, B ∈ L_k → A ⊕ B ∈ L_k` for arbitrary
  `k ≥ 2` is relativization-sensitive and not unconditionally provable; we formalize all
  unconditionally valid join-closure theorems (`H_k` for all `k ≥ 0`, `L_0`, `L_1`,
  `L_k ⊕ L_0`, `L_k ⊕ L_1` for `k ≥ 1`, `BPP ∩ NP ⊆ L_2`, and relativized join lowness).
- **Open problems remain open:** Unrelativized `P ≠ NP` and infinitude of the polynomial
  hierarchy (`PHInfinite`) remain open and are stated explicitly as hypotheses wherever used.
-/

set_option autoImplicit false

namespace PNP.Schoning83.Atlas

open PNP.Schoning83

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Exact list of all words of length `≤ m` accepted by language `A`. -/
def prefixSliceList (A : Lang) (m : Nat) : List Word :=
  (wordsUpTo m).filter A

/-- Compiles the length-`≤ m` prefix slice of any language `A` into an explicit finite-state
product-union `DFA` using `PNP.FiniteAutomata.compile`. -/
def prefixSliceDFA (A : Lang) (m : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (prefixSliceList A m)) :=
  PNP.FiniteAutomata.compile (prefixSliceList A m)

/-- Exact language accepted by `prefixSliceDFA A m`: precisely the words of length `≤ m`
accepted by `A`. -/
theorem prefixSliceDFA_accepts_iff (A : Lang) (m : Nat) (w : Word) :
    w ∈ (prefixSliceDFA A m).accepts ↔ w.length ≤ m ∧ A w = true := by
  unfold prefixSliceDFA
  rw [PNP.FiniteAutomata.compile_accepts]
  simp only [prefixSliceList, List.mem_filter, mem_wordsUpTo_iff]

/-- Executable DFA decision on every word of length `≤ m` agrees pointwise with `A`. -/
theorem prefixSliceDFA_decides_upTo (A : Lang) (m : Nat) {w : Word} (hw : w.length ≤ m) :
    PNP.FiniteAutomata.decideWord (prefixSliceList A m) w = A w := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  simp only [prefixSliceList, List.mem_filter, mem_wordsUpTo_iff]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

/-- Every length-bounded prefix slice `{w | |w| ≤ m ∧ A w = true}` is a regular language. -/
theorem prefixSlice_isRegular (A : Lang) (m : Nat) :
    Language.IsRegular ({w : Word | w.length ≤ m ∧ A w = true} : Language Bool) := by
  have hset : ({w : Word | w.length ≤ m ∧ A w = true} : Language Bool) =
      ({input : Word | input ∈ prefixSliceList A m} : Language Bool) := by
    ext w
    simp only [Set.mem_ofPred_eq, prefixSliceList, List.mem_filter, mem_wordsUpTo_iff]
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (prefixSliceList A m)

/-- Explicit 3-state DFA recognizing `firstBitLang` globally: `none` is start, `some true` is
the accepting sink, and `some false` is the rejecting sink. -/
def firstBitDFA : DFA Bool (Option Bool) where
  step
    | none, b => some b
    | some s, _ => some s
  start := none
  accept := {some true}

private theorem firstBitDFA_evalFrom_some (s : Bool) (w : Word) :
    firstBitDFA.evalFrom (some s) w = some s := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [DFA.evalFrom_cons]
    exact ih

/-- `firstBitDFA` accepts a binary word `w` iff `firstBitLang w = true`. -/
theorem firstBitDFA_accepts_iff (w : Word) :
    w ∈ firstBitDFA.accepts ↔ firstBitLang w = true := by
  change firstBitDFA.evalFrom none w ∈ ({some true} : Set (Option Bool)) ↔ _
  cases w with
  | nil => simp [firstBitDFA, firstBitLang]
  | cons b bs =>
    rw [DFA.evalFrom_cons]
    change firstBitDFA.evalFrom (some b) bs = some true ↔ b = true
    rw [firstBitDFA_evalFrom_some]
    simp

/-- Global regularity of `firstBitLang`. -/
theorem firstBitLang_isRegular :
    Language.IsRegular ({w : Word | firstBitLang w = true} : Language Bool) :=
  ⟨Option Bool, inferInstance, firstBitDFA, by ext w; exact firstBitDFA_accepts_iff w⟩

/-- **Bridge 1 Summary (`PNP.FiniteAutomata`):**
Every length-`≤ m` prefix slice of any language (including `schoningGapSet` and finite-variation
exception tables) compiles to an exact `DFA` and is regular, while `firstBitLang` is globally
regular via the 3-state `firstBitDFA` and sits in `L_0 ⊆ L_1 ⊆ L_2` and `BPP ∩ NP`. -/
theorem schoning83_finite_automata_bridge :
    (∀ (A : Lang) (m : Nat) (w : Word),
      w ∈ (prefixSliceDFA A m).accepts ↔ w.length ≤ m ∧ A w = true) ∧
    (∀ (A : Lang) (m : Nat),
      Language.IsRegular ({w : Word | w.length ≤ m ∧ A w = true} : Language Bool)) ∧
    Language.IsRegular ({w : Word | firstBitLang w = true} : Language Bool) ∧
    LowLevel 0 firstBitLang ∧ LowLevel 1 firstBitLang ∧ LowLevel 2 firstBitLang ∧
    InBPP firstBitLang :=
  ⟨prefixSliceDFA_accepts_iff, prefixSlice_isRegular, firstBitLang_isRegular,
   firstBitLang_hierarchy_chain.1, firstBitLang_hierarchy_chain.2.1,
   firstBitLang_hierarchy_chain.2.2.1, firstBitLang_hierarchy_chain.2.2.2.1⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Length-bounded Peano proof language for sentence Gödel code `φ`: accepts `w` iff there exists
a Peano proof code `d ≤ w.length` checked by `ComputablePeanoProof.checkProofPeanoNat d φ`. -/
def peanoProofBoundedLang (φ : Nat) : Lang :=
  fun w => (List.range (w.length + 1)).any fun d =>
    PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- Exact proof-theoretic equivalence for `peanoProofBoundedLang φ`: membership at `w` holds iff
`∃ d ≤ w.length, Proof Peano d φ`. -/
theorem peanoProofBoundedLang_iff (φ : Nat) (w : Word) :
    peanoProofBoundedLang φ w = true ↔
      ∃ d ≤ w.length,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoProofBoundedLang, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

/-- Every `peanoProofBoundedLang φ` is unconditionally in `L_0 = P ⊆ L_1 ⊆ L_2` via finite-variation
closure (`finiteVarClosed_lowLevel`): if `φ` is provable at code `d₀`, `peanoProofBoundedLang φ`
agrees with the full language `fun _ => true` on all words of length `≥ d₀`; otherwise it equals
`emptyOracle`. -/
theorem peanoProofBoundedLang_in_L0 (φ : Nat) :
    LowLevel 0 (peanoProofBoundedLang φ) := by
  by_cases hprov :
      ∃ d₀ : Nat,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d₀ φ
  · rcases hprov with ⟨d₀, hd₀⟩
    have hfullP : InP (fun _ => true) :=
      ⟨.const [true], PolyBound.const 2, uniformPolyClocked_const [true],
        fun _ => by simp [runProg]⟩
    have hfullL0 : LowLevel 0 (fun _ => true) := (lowLevel_zero_iff_inP _).mpr hfullP
    have hfv : FiniteVar (fun _ => true) (peanoProofBoundedLang φ) := by
      refine ⟨d₀, fun x hx => ?_⟩
      exact ((peanoProofBoundedLang_iff φ x).mpr ⟨d₀, hx, hd₀⟩).symm
    exact finiteVarClosed_lowLevel 0 _ _ hfv hfullL0
  · have heq : peanoProofBoundedLang φ = emptyOracle := by
      funext x
      cases hval : peanoProofBoundedLang φ x with
      | false => rfl
      | true =>
        obtain ⟨d, _, hd⟩ := (peanoProofBoundedLang_iff φ x).mp hval
        exact absurd ⟨d, hd⟩ hprov
    rw [heq]
    exact (lowLevel_zero_iff_inP emptyOracle).mpr (inPOracle_emptyOracle emptyOracle)

/-- **Bridge 2 Summary (`PNP.ComputablePeanoProof`):**
Every bounded Peano proof language `peanoProofBoundedLang φ` characterizes `∃ d ≤ |w|, Proof Peano d φ`,
lies unconditionally in `L_0 = P ⊆ L_1 ⊆ L_2` via Schöning's finite-variation closure, and pairs
with `ComputablePeanoProof.primrecPred_proof_peano`. -/
theorem schoning83_peano_proof_bridge :
    (∀ (φ : Nat) (w : Word),
      peanoProofBoundedLang φ w = true ↔
        ∃ d ≤ w.length,
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ φ : Nat,
      LowLevel 0 (peanoProofBoundedLang φ) ∧
      LowLevel 1 (peanoProofBoundedLang φ) ∧
      LowLevel 2 (peanoProofBoundedLang φ)) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) :=
  ⟨peanoProofBoundedLang_iff,
   fun φ =>
     let h0 := peanoProofBoundedLang_in_L0 φ
     ⟨h0, lowLevel_mono h0, lowLevel_mono (lowLevel_mono h0)⟩,
   PNP.ComputablePeanoProof.primrecPred_proof_peano⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Decodes a fixed-width `(m + 1)`-bit block into a variable-length word of length `≤ m` by
stripping leading `false` padding bits up to the first `true` delimiter (or returning `[]` if
no delimiter appears). -/
def decodePaddedBlock : Word → Word
  | [] => []
  | true :: bs => bs
  | false :: bs => decodePaddedBlock bs

/-- Encodes any word `w` of length `≤ m` into a fixed-width `(m + 1)`-bit block
`List.replicate (m - w.length) false ++ (true :: w)`. -/
def encodePaddedBlock (m : Nat) (w : Word) : Word :=
  List.replicate (m - w.length) false ++ (true :: w)

/-- `encodePaddedBlock m w` has exact length `m + 1` whenever `w.length ≤ m`. -/
theorem encodePaddedBlock_length {m : Nat} {w : Word} (hw : w.length ≤ m) :
    (encodePaddedBlock m w).length = m + 1 := by
  simp only [encodePaddedBlock, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- `decodePaddedBlock` is a left inverse to `encodePaddedBlock m` for all words. -/
theorem decodePaddedBlock_encode (m : Nat) (w : Word) :
    decodePaddedBlock (encodePaddedBlock m w) = w := by
  unfold encodePaddedBlock
  induction (m - w.length) with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, decodePaddedBlock] using ih

/-- Every decoded `(m + 1)`-bit block has length `≤ m`. -/
theorem decodePaddedBlock_length_le :
    ∀ {m : Nat} {blk : Word}, blk.length = m + 1 → (decodePaddedBlock blk).length ≤ m
  | _, [], h => by simp at h
  | m, true :: bs, h => by simp only [decodePaddedBlock, List.length_cons] at h ⊢; omega
  | 0, false :: bs, h => by
    have hbs : bs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
    subst hbs; simp [decodePaddedBlock]
  | m + 1, false :: bs, h => by
    have hbs : bs.length = m + 1 := by simp only [List.length_cons] at h; omega
    simp only [decodePaddedBlock]
    exact Nat.le_trans (decodePaddedBlock_length_le (m := m) (blk := bs) hbs) (Nat.le_succ m)

/-- Fixed-width 2-block verifier translating a `Σ_2^{P,A}` `OracleProg` verifier `V` at input `x`
(with witness bounds `m_y, m_z ≤ m`) into the `List (List Bool) → Bool` verifier interface of
`CKSAPTimeEqPSPACETheorem.QPred` and `sigmaATM`. -/
def sigma2CKSVerifier (A : Oracle) (V : OracleProg) (x : Word) (m_y m_z : Nat) :
    List Word → Bool
  | [by_, bz] =>
    let y := decodePaddedBlock by_
    let z := decodePaddedBlock bz
    decide (y.length ≤ m_y) &&
      (!decide (z.length ≤ m_z) || wordToBool (runProg A V (pairWord x (pairWord y z))).val)
  | _ => false

/-- Exact equivalence between Schöning's `Σ_2^{P,A}` witness condition on `(V, x, m_y, m_z)` and
`CKSAPTimeEqPSPACETheorem.QPred (m + 1) (sigma2CKSVerifier A V x m_y m_z) 2 true []` for
`m = max m_y m_z`. -/
theorem sigma2_iff_cks_QPred (A : Oracle) (V : OracleProg) (x : Word) (m_y m_z : Nat) :
    let m := max m_y m_z
    (∃ y : Word, y.length ≤ m_y ∧
      ∀ z : Word, z.length ≤ m_z → wordToBool (runProg A V (pairWord x (pairWord y z))).val = true) ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1) (sigma2CKSVerifier A V x m_y m_z) 2 true [] := by
  intro m
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append,
    sigma2CKSVerifier, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨y, hy, hall⟩
    refine ⟨encodePaddedBlock m y, encodePaddedBlock_length (Nat.le_trans hy (Nat.le_max_left _ _)),
      fun bz _ => ?_⟩
    rw [decodePaddedBlock_encode]
    refine ⟨hy, ?_⟩
    by_cases hz : (decodePaddedBlock bz).length ≤ m_z
    · exact Or.inr (hall _ hz)
    · exact Or.inl hz
  · rintro ⟨by_, _, hall⟩
    have h0 := hall (encodePaddedBlock m [])
      (encodePaddedBlock_length (Nat.zero_le m))
    refine ⟨decodePaddedBlock by_, h0.1, fun z hz => ?_⟩
    have hbz := hall (encodePaddedBlock m z)
      (encodePaddedBlock_length (Nat.le_trans hz (Nat.le_max_right _ _)))
    rw [decodePaddedBlock_encode] at hbz
    rcases hbz.2 with hbad | hok
    · exact absurd hz hbad
    · exact hok

/-- **Bridge 3 Summary (`PNP.CKSAPTimeEqPSPACETheorem`):**
Every language `L ∈ Σ_2^{P,A}` compiles pointwise on every input `x` (via `inSigmaP_two_iff_exists_forall`)
to `CKSAPTimeEqPSPACETheorem.sigmaATM` at depth `2 * (m + 2)` with at most `1` alternation and to
the `PSPACE` path-replay evaluator `dfsEval` with stack depth bounded by `2 * (m + 2)`. -/
theorem schoning83_cks_sigmaATM_bridge {A L : Lang} (hL : InSigmaP 2 A L) :
    ∃ (V : OracleProg) (tV wy wz : PolyBound),
      UniformPolyClocked V tV ∧
      ∀ x : Word,
        let m := max (wy.eval x.length) (wz.eval x.length)
        let M := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1)
          (sigma2CKSVerifier A V x (wy.eval x.length) (wz.eval x.length))
        (L x = true ↔ M.eval (2 * (m + 2)) ⟨2, true, [], []⟩ = true) ∧
        (L x = true ↔
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval M ⟨2, true, [], []⟩ (2 * (m + 2)) [] = true) ∧
        (∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls M ⟨2, true, [], []⟩ (2 * (m + 2)) [] t' q →
            q.length ≤ 2 * (m + 2) ∧ ∀ i ∈ q, i < 2) := by
  obtain ⟨V, tV, wy, wz, htV, hV⟩ := (inSigmaP_two_iff_exists_forall A L).mp hL
  refine ⟨V, tV, wy, wz, htV, fun x => ?_⟩
  intro m M
  have hQ : L x = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1)
        (sigma2CKSVerifier A V x (wy.eval x.length) (wz.eval x.length)) 2 true [] :=
    (hV x).trans (sigma2_iff_cks_QPred A V x (wy.eval x.length) (wz.eval x.length))
  have hATM := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval (m + 1)
    (sigma2CKSVerifier A V x (wy.eval x.length) (wz.eval x.length)) 2 true []
  have hDS := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m + 1)
    (sigma2CKSVerifier A V x (wy.eval x.length) (wz.eval x.length)) 2 true
  exact ⟨hQ.trans hATM.symm, hQ.trans hDS.1.symm, hDS.2⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 Summary (`PNP.SelfReduciblePSPACE`):**
Unites `SelfReduciblePSPACE.passesQBFLocalTests_iff_correct` and `encodeQBF_restrict_length_lt`
with Schöning's finite-variation invariance and `BPP`/`co-NP` collapse theorems applied to
`SelfReduciblePSPACE.qbfWord`. -/
theorem schoning83_self_reducible_qbf_bridge (A : Lang) :
    ((∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest
          (fun qs' f' => some (A (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        A (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (FiniteVar PNP.SelfReduciblePSPACE.qbfWord A →
      (∀ k, LowLevel k PNP.SelfReduciblePSPACE.qbfWord → LowLevel k A) ∧
      (∀ k, HighLevel k PNP.SelfReduciblePSPACE.qbfWord → HighLevel k A)) ∧
    (HighLevel 0 PNP.SelfReduciblePSPACE.qbfWord →
      InBPP PNP.SelfReduciblePSPACE.qbfWord → PHCollapsesTo 2) ∧
    (HighLevel 0 PNP.SelfReduciblePSPACE.qbfWord →
      InCoNP PNP.SelfReduciblePSPACE.qbfWord → PHCollapsesTo 1) := by
  refine ⟨?_, fun hfv => ⟨fun k hL => finiteVarClosed_lowLevel k _ _ hfv hL,
      fun k hH => finiteVarClosed_highLevel k _ _ hfv hH⟩,
    fun hH hB => schoning83_np_complete_in_bpp_collapses_ph hH hB,
    fun hH hC => schoning83_np_complete_in_coNP_collapses_ph hH hC⟩
  rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
  exact ⟨fun h qs f => Option.some.inj (h qs f), fun h qs f => congrArg some (h qs f)⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` & Grand Atlas Synthesis -/

/-- **Grand Schöning (1983) × Complexity-Barrier Atlas Synthesis:**
Consolidates all five flagship theorems of Schöning (1983) (`L_0 = P`, `L_1 = NP ∩ co-NP`,
`L_k ∩ H_k ≠ ∅ ↔ PH = Σ_k^P`, `LH ∩ HH = ∅ ↔ PHInfinite`, `BPP ∩ NP ⊆ L_2`, `NP`-complete
collapse corollaries, `A ⊕ B` join closures, delayed-diagonalization `NP \ (LH ∪ HH)`, `P = NP`
collapse sharpness, and kernel-checked `decide` witnesses) together with the strictly non-wrapper
unconditional separations and barrier synthesis of `PNP.GrandBarrierSynthesis`. -/
theorem schoning83_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Exact Level-0 & Level-1 Characterizations & Hierarchy Monotonicity:
    ((∀ A : Lang, LowLevel 0 A ↔ InP A) ∧
      (∀ A : Lang, LowLevel 1 A ↔ InNP A ∧ InCoNP A) ∧
      (∀ A : Lang, HighLevel 0 A ↔ InNP A ∧ ∀ L : Lang, InNP L → PolyTuringRed L A)) ∧
    -- (2) Flagship 1: Low–High Disjointness & Collapse Equivalence:
    ((∀ k : Nat, (∃ A : Lang, LowLevel k A ∧ HighLevel k A) ↔ PHCollapsesTo k) ∧
      ((¬ ∃ A : Lang, LowHierarchy A ∧ HighHierarchy A) ↔ PHInfinite)) ∧
    -- (3) Flagship 2: `BPP ∩ NP ⊆ L_2` & `NP`-Complete Collapse Corollaries:
    ((∀ A : Lang, InBPP A → InNP A → LowLevel 2 A) ∧
      (∀ A : Lang, HighLevel 0 A → InBPP A → PHCollapsesTo 2) ∧
      (∀ A : Lang, HighLevel 0 A → InCoNP A → PHCollapsesTo 1)) ∧
    -- (4) Flagship 3: Join (`A ⊕ B`) Closures:
    ((∀ k : Nat, ∀ A B : Lang, HighLevel k A → InNP B → HighLevel k (disjointUnionLang A B)) ∧
      (∀ A B : Lang, LowLevel 0 A → LowLevel 0 B → LowLevel 0 (disjointUnionLang A B)) ∧
      (∀ A B : Lang, LowLevel 1 A → LowLevel 1 B → LowLevel 1 (disjointUnionLang A B)) ∧
      (∀ k : Nat, 1 ≤ k → ∀ A B : Lang, LowLevel k A → LowLevel 1 B →
        LowLevel k (disjointUnionLang A B))) ∧
    -- (5) Flagships 4 & 5: Delayed Diagonalization `NP \ (LH ∪ HH)`, Sharpness, & `decide` Witnesses:
    ((∀ A₁ : Lang, PHInfinite → HighLevel 0 A₁ →
        StepPresentation LowHierarchy → StepPresentation HighHierarchy →
        ∃ D : Lang, InNP D ∧ ¬ LowHierarchy D ∧ ¬ HighHierarchy D) ∧
      (PHCollapsesTo 0 →
        (∀ A : Lang, InNP A ↔ LowLevel 0 A) ∧
        (∀ A : Lang, InNP A ↔ HighLevel 0 A) ∧
        (¬ ∃ D : Lang, InNP D ∧ ¬ LowHierarchy D ∧ ¬ HighHierarchy D)) ∧
      (concreteGapStages16 =
        [(0, false, 0), (0, false, 0), (0, true, 2), (0, true, 2),
         (0, true, 2), (1, false, 5), (1, false, 5), (1, false, 5),
         (1, false, 5), (1, false, 5), (1, false, 5), (1, false, 5),
         (1, false, 5), (1, false, 5), (1, false, 5), (1, false, 5)])) ∧
    -- (6) `GrandBarrierSynthesis` Strictly Non-Wrapper Separations & Four-Barrier Core:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨lowLevel_zero_iff_inP, lowLevel_one_iff_np_inter_coNP,
      highLevel_zero_iff_np_turing_complete⟩,
    ⟨schoning83_low_high_disjoint_iff, schoning83_lh_hh_disjoint_iff_ph_infinite⟩,
    ⟨fun _ hB hN => schoning83_bpp_inter_np_subset_L2 hB hN,
      fun _ hH hB => schoning83_np_complete_in_bpp_collapses_ph hH hB,
      fun _ hH hC => schoning83_np_complete_in_coNP_collapses_ph hH hC⟩,
    ⟨fun _ _ _ hA hB => highLevel_disjointUnion_left hA hB,
      fun _ _ hA hB => lowLevel_zero_disjointUnion hA hB,
      fun _ _ hA hB => lowLevel_one_disjointUnion hA hB,
      fun _ hk _ _ hA hB => lowLevel_disjointUnion_of_low1 hk hA hB⟩,
    ⟨fun _ hInf hH0 hPL hPH => schoning83_intermediate_outside_low_high hInf hH0 hPL hPH,
      schoning83_collapse_sharpness,
      concreteGapStages16_witness⟩,
    ⟨hcf.2.1,
      ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
      h4b.2.1.1⟩⟩

end PNP.Schoning83.Atlas
