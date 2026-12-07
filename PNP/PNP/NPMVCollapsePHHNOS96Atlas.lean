/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HNOS96FullPHCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Multivalued Function Refinement and Polynomial Hierarchy Collapse (HNOS 1996): Atlas

This capstone module connects the formalization of
Lane A. Hemaspaandra, Ashish V. Naik, Mitsunori Ogiwara, and Alan L. Selman,
*"P-Selective Sets and Reducing Search to Decision vs. Self-Reducibility"*,
*Journal of Computer and System Sciences* **53**(2):194–209 (1996),
`doi:10.1006/jcss.1996.0061` (preliminary version: A. V. Naik, M. Ogiwara, and A. L. Selman,
*8th IEEE Structure in Complexity Theory Conference (SCT '93)*, pp. 52–64,
`doi:10.1109/sct.1993.336541`), developed in `PNP.HNOS96MultivaluedAndTournamentCore`,
`PNP.HNOS96SelfCheckingCoNPAndSigma2CollapseCore`, and
`PNP.HNOS96FullPHCollapseAndSharpnessTheorem`, to five published modules of this repository and
collects the flagship theorems in one grand synthesis.

## Bridges

1. **`PNP.FiniteAutomata` (Section 1).** Every finite word-list language compiled by
   `PNP.FiniteAutomata.compile` and every fixed-length slice of a `WordProg` recognizer is
   regular (`Language.IsRegular`), lies in `InP`, and is trivially `P`-selective and
   `NPSV`-selective (`hnos96_finite_automata_bridge`).
2. **`PNP.ComputablePeanoProof` (Section 2).** Every length-bounded Peano proof language
   `peanoProofBoundedLang φ` lies in `InP`, is `P`-selective and `NPSV`-selective, and the
   associated minimal-proof-code partial function `minPeanoProofFun φ` lies in `InNPSV`,
   paired with `ComputablePeanoProof.primrecPred_proof_peano` (`hnos96_peano_proof_bridge`).
3. **`PNP.CKSAPTimeEqPSPACETheorem` (Section 3).** Under `NPMV ⊆_c NPSV` (or `NP ⊆ NPSV-sel`),
   every language in `PH` collapses to `Σ_2^P` and compiles pointwise to Chandra–Kozen–
   Stockmeyer's two-block alternating machine `sigmaATM` at depth `2 * (m + 2)` and its
   space-bounded path-replay evaluator `dfsEval` (`hnos96_cks_sigmaATM_bridge`).
4. **`PNP.SelfReduciblePSPACE` (Section 4).** Pairs the local self-reduction characterization of
   quantified Boolean formulas `SelfReduciblePSPACE.qbfWord` with HNOS's `Σ_2^P` collapse: if
   `NPMV ⊆_c NPSV` and `qbfWord ∈ PH`, then `qbfWord ∈ Σ_2^P ∩ Π_2^P`, and if
   `qbfWord ∈ co-NP`, then `qbfWord ∈ NP/poly` (`hnos96_self_reducible_qbf_bridge`).
5. **`PNP.GrandBarrierSynthesis` (Section 5).** `hnos96_grand_barrier_atlas_synthesis` unites
   all flagship HNOS collapse theorems, sharpness theorems, executable witnesses, and bridges
   with unconditional separations and barrier theorems of `PNP.GrandBarrierSynthesis`.

## Scope Notes

- **Machine model.** All HNOS classes (`InP`, `InNP`, `InCoNP`, `InNPPoly`, `InSigmaP`, `InPiP`,
  `InPH`, `InNPMV`, `InNPSV`, `InPSelective`, `InNPSVSelective`) are defined over the concrete
  clocked word-program algebra `WordProg` with explicit `PolyBound` clocks. Cobham's equivalence
  with multitape Turing machines is not mechanized here.
- **Open complexity questions.** Whether `NPMV ⊆_c NPSV`, whether `PH` collapses to `Σ_2^P`,
  and whether `qbfWord ∈ PH` remain open and appear strictly as hypotheses.
-/

set_option autoImplicit false

namespace PNP.HNOS96.Atlas

open PNP.HNOS96

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- The list of all binary words of length `m`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | m + 1 => (wordsOfLen m).map (List.cons false) ++ (wordsOfLen m).map (List.cons true)

/-- A word belongs to `wordsOfLen m` exactly when it has length `m`. -/
theorem mem_wordsOfLen : ∀ (m : Nat) (w : Word), w ∈ wordsOfLen m ↔ w.length = m
  | 0, w => by simp [wordsOfLen]
  | m + 1, [] => by simp [wordsOfLen]
  | m + 1, b :: w => by
    have ih := mem_wordsOfLen m w
    cases b <;> simp [wordsOfLen, ih]

/-- Finite-list membership program in `WordProg`: accepts `x` iff `x ∈ words`. -/
def inListProg : List Word → WordProg
  | [] => .const [false]
  | w :: ws => (WordProg.eqW .id (.const w)).orB (inListProg ws)

/-- `inListProg words` decides membership in `words`, agreeing pointwise with
`PNP.FiniteAutomata.decideWord words`. -/
theorem accepts_inListProg : ∀ (words : List Word) (x : Word),
    (inListProg words).accepts x = PNP.FiniteAutomata.decideWord words x
  | [], x => by
    have hfalse : PNP.FiniteAutomata.decideWord ([] : List Word) x = false := by
      rw [Bool.eq_false_iff]
      intro h
      have hmem := (PNP.FiniteAutomata.decideWord_iff [] x).mp h
      cases hmem
    rw [hfalse]
    rfl
  | w :: ws, x => by
    have ih := accepts_inListProg ws x
    simp only [inListProg, WordProg.accepts_orB, WordProg.accepts_eqW, WordProg.eval, ih]
    apply Bool.eq_iff_iff.mpr
    by_cases hxw : x = w
    · subst hxw
      simp [PNP.FiniteAutomata.decideWord_iff]
    · simp [hxw, PNP.FiniteAutomata.decideWord_iff]

/-- Every finite word-list automaton language lies in `P`. -/
theorem decideWord_inP (words : List Word) : InP (PNP.FiniteAutomata.decideWord words) := by
  obtain ⟨T, hT⟩ := (inListProg words).exists_clock
  exact ⟨inListProg words, T, hT, accepts_inListProg words⟩

/-- The list of words of length `m` accepted by the recognizer `R`. -/
def sliceList (R : WordProg) (m : Nat) : List Word :=
  (wordsOfLen m).filter (fun w => R.accepts w)

/-- The explicit product-union `DFA` for the length-`m` slice of `R`, compiled by
`PNP.FiniteAutomata.compile`. -/
def sliceDFA (R : WordProg) (m : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (sliceList R m)) :=
  PNP.FiniteAutomata.compile (sliceList R m)

/-- The slice automaton accepts exactly the words of length `m` accepted by `R`. -/
theorem sliceDFA_accepts_iff (R : WordProg) (m : Nat) (w : Word) :
    w ∈ (sliceDFA R m).accepts ↔ w.length = m ∧ R.accepts w = true := by
  unfold sliceDFA
  rw [PNP.FiniteAutomata.compile_accepts]
  simp only [sliceList, List.mem_filter, mem_wordsOfLen]

/-- Every fixed-length slice of a recognizer is a regular language. -/
theorem slice_isRegular (R : WordProg) (m : Nat) :
    Language.IsRegular ({w : Word | w.length = m ∧ R.accepts w = true} : Language Bool) := by
  have hset : ({w : Word | w.length = m ∧ R.accepts w = true} : Language Bool) =
      ({input : Word | input ∈ sliceList R m} : Language Bool) := by
    ext w
    simp only [Set.mem_ofPred_eq, sliceList, List.mem_filter, mem_wordsOfLen]
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (sliceList R m)

/-- **Bridge 1 Summary (`PNP.FiniteAutomata`).** Every finite-list language compiled by
`FiniteAutomata.compile` lies in `P`, is `P`-selective, and is `NPSV`-selective; in particular,
every fixed-length slice of a `WordProg` recognizer compiles to a regular `DFA` whose indicator
language is both `P`-selective and `NPSV`-selective. -/
theorem hnos96_finite_automata_bridge :
    (∀ words : List Word,
      Language.IsRegular ({input : Word | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InPSelective (PNP.FiniteAutomata.decideWord words) ∧
      InNPSVSelective (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (R : WordProg) (m : Nat),
      (∀ w : Word, w ∈ (sliceDFA R m).accepts ↔ w.length = m ∧ R.accepts w = true) ∧
      Language.IsRegular ({w : Word | w.length = m ∧ R.accepts w = true} : Language Bool) ∧
      InPSelective (PNP.FiniteAutomata.decideWord (sliceList R m)) ∧
      InNPSVSelective (PNP.FiniteAutomata.decideWord (sliceList R m))) := by
  refine ⟨fun words => ?_, fun R m => ?_⟩
  · have hP := decideWord_inP words
    exact ⟨PNP.FiniteAutomata.list_language_regular words, hP,
      inP_implies_inPSelective hP, inP_implies_inNPSVSelective hP⟩
  · have hP := decideWord_inP (sliceList R m)
    exact ⟨sliceDFA_accepts_iff R m, slice_isRegular R m,
      inP_implies_inPSelective hP, inP_implies_inNPSVSelective hP⟩

/-- **Executable `decide` Witness (Slice Automaton).** For the leading-bit recognizer `.id` at
length `2`, the compiled slice automaton accepts `[true, false]` and rejects `[false, true]`. -/
theorem witness_sliceDFA_hnos96 :
    PNP.FiniteAutomata.decideWord (sliceList .id 2) [true, false] = true ∧
      PNP.FiniteAutomata.decideWord (sliceList .id 2) [false, true] = false := by
  decide

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Length-bounded Peano proof language for the sentence code `φ`: accepts `w` when some Peano
proof code `d ≤ |w|` is verified by `ComputablePeanoProof.checkProofPeanoNat d φ`. -/
def peanoProofBoundedLang (φ : Nat) : Lang :=
  fun w => (List.range (w.length + 1)).any fun d =>
    PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- Membership in `peanoProofBoundedLang φ` holds iff a Peano proof of `φ` with code at most
`|w|` exists. -/
theorem peanoProofBoundedLang_iff (φ : Nat) (w : Word) :
    peanoProofBoundedLang φ w = true ↔
      ∃ d ≤ w.length,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoProofBoundedLang, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

/-- Word program accepting all words of length at least `d`. -/
def lenGeProg (d : Nat) : WordProg :=
  lenLeProg (.const (unary d)) .id

/-- `lenGeProg d` accepts `w` iff `d ≤ w.length`. -/
theorem accepts_lenGeProg (d : Nat) (w : Word) :
    (lenGeProg d).accepts w = decide (d ≤ w.length) := by
  simp [lenGeProg, WordProg.eval]

/-- Every length-bounded Peano proof language lies in `P`. -/
theorem peanoProofBoundedLang_inP (φ : Nat) : InP (peanoProofBoundedLang φ) := by
  classical
  by_cases hprov : ∃ d₀ : Nat,
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d₀ φ
  · obtain ⟨T, hT⟩ := (lenGeProg (Nat.find hprov)).exists_clock
    refine ⟨lenGeProg (Nat.find hprov), T, hT, fun w => ?_⟩
    rw [accepts_lenGeProg]
    apply Bool.eq_iff_iff.mpr
    rw [peanoProofBoundedLang_iff, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨Nat.find hprov, h, Nat.find_spec hprov⟩
    · rintro ⟨d, hd, hpf⟩
      exact (Nat.find_min' hprov hpf).trans hd
  · obtain ⟨T, hT⟩ := (WordProg.const []).exists_clock
    refine ⟨.const [], T, hT, fun w => ?_⟩
    have hfalse : peanoProofBoundedLang φ w = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨d, _, hd⟩ := (peanoProofBoundedLang_iff φ w).mp h
      exact hprov ⟨d, hd⟩
    rw [hfalse]
    rfl

/-- Single-valued partial function selecting the unary encoding of the least Peano proof code
`d ≤ |w|` of `φ`, when one exists. -/
def minPeanoProofFun (φ : Nat) : MVFun :=
  fun w z =>
    ∃ d ≤ w.length,
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ ∧
      (∀ d' < d, ¬ FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d' φ) ∧
      z = unary d

/-- `minPeanoProofFun φ` is single-valued and lies in `NPSV`. -/
theorem minPeanoProofFun_inNPSV (φ : Nat) : InNPSV (minPeanoProofFun φ) := by
  classical
  have hSV : SingleValued (minPeanoProofFun φ) := by
    rintro w z₁ z₂ ⟨d₁, _, hp1, hmin1, rfl⟩ ⟨d₂, _, hp2, hmin2, rfl⟩
    have hd : d₁ = d₂ := by
      rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
      · exact absurd hp1 (hmin2 d₁ hlt)
      · exact heq
      · exact absurd hp2 (hmin1 d₂ hgt)
    rw [hd]
  refine ⟨?_, hSV⟩
  by_cases hprov : ∃ d₀ : Nat,
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d₀ φ
  · let d₀ := Nat.find hprov
    let G : WordProg :=
      .ite (lenLeProg (.const (unary d₀)) .fst)
        (.const (true :: unary d₀))
        (.const [])
    obtain ⟨tG, htG⟩ := G.exists_clock
    refine ⟨G, tG, PolyBound.const 0, htG, fun w z => ?_⟩
    have hG_eval : ∀ wit : Word,
        G.eval (pairWord w wit) = if d₀ ≤ w.length then true :: unary d₀ else [] := by
      intro wit
      have hcond : (lenLeProg (.const (unary d₀)) .fst).accepts (pairWord w wit) =
          decide (d₀ ≤ w.length) := by
        simp [WordProg.eval]
      change (if (lenLeProg (.const (unary d₀)) .fst).accepts (pairWord w wit) = true
        then true :: unary d₀ else []) = _
      rw [hcond]
      simp
    constructor
    · rintro ⟨d, hd, hpf, hmin, rfl⟩
      have hd_eq : d = d₀ := by
        rcases lt_trichotomy d d₀ with hlt | heq | hgt
        · exact absurd hpf (Nat.find_min hprov hlt)
        · exact heq
        · exact absurd (Nat.find_spec hprov) (hmin d₀ hgt)
      refine ⟨[], Nat.zero_le _, ?_⟩
      rw [hG_eval [], hd_eq]
      have hd₀ : d₀ ≤ w.length := hd_eq ▸ hd
      simp [hd₀]
    · rintro ⟨wit, _, hdec⟩
      rw [hG_eval wit] at hdec
      split at hdec
      · rename_i hd₀
        simp only [decodeOption_cons_true, Option.some.injEq] at hdec
        exact ⟨d₀, hd₀, Nat.find_spec hprov, fun d' hlt => Nat.find_min hprov hlt, hdec.symm⟩
      · simp at hdec
  · obtain ⟨tG, htG⟩ := (WordProg.const []).exists_clock
    refine ⟨.const [], tG, PolyBound.const 0, htG, fun w z => ?_⟩
    constructor
    · rintro ⟨d, _, hpf, _, _⟩
      exact absurd ⟨d, hpf⟩ hprov
    · rintro ⟨_, _, hdec⟩
      simp [WordProg.eval] at hdec

/-- **Bridge 2 Summary (`PNP.ComputablePeanoProof`).** Every bounded Peano proof language lies
in `P`, is `P`-selective and `NPSV`-selective, its minimal-proof selector `minPeanoProofFun φ`
lies in `NPSV`, and the underlying Peano proof relation is primitive recursive
(`ComputablePeanoProof.primrecPred_proof_peano`). -/
theorem hnos96_peano_proof_bridge :
    (∀ (φ : Nat) (w : Word),
      peanoProofBoundedLang φ w = true ↔
        ∃ d ≤ w.length,
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ φ : Nat,
      InP (peanoProofBoundedLang φ) ∧
      InPSelective (peanoProofBoundedLang φ) ∧
      InNPSVSelective (peanoProofBoundedLang φ) ∧
      InNPSV (minPeanoProofFun φ)) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) :=
  ⟨peanoProofBoundedLang_iff,
   fun φ =>
     let hP := peanoProofBoundedLang_inP φ
     ⟨hP, inP_implies_inPSelective hP, inP_implies_inNPSVSelective hP, minPeanoProofFun_inNPSV φ⟩,
   PNP.ComputablePeanoProof.primrecPred_proof_peano⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Two-block verifier translating an explicit `Σ_2^P` matrix `V` at input `x`, with witness
length bounds `m_u` and `m_v`, into the `List Word → Bool` interface of
`CKSAPTimeEqPSPACETheorem.QPred` and `sigmaATM`. -/
def sigma2CKSVerifier (V : WordProg) (x : Word) (m_u m_v : Nat) : List Word → Bool
  | [blockU, blockV] =>
    decide ((unpadWord blockU).length ≤ m_u) &&
      (!decide ((unpadWord blockV).length ≤ m_v) ||
        V.accepts (pairWord x (pairWord (unpadWord blockU) (unpadWord blockV))))
  | _ => false

/-- The `∃ u ∀ v` condition of a `Σ_2^P` matrix over length-bounded words is exactly the
two-block quantifier predicate `QPred` of `sigma2CKSVerifier`. -/
theorem sigma2_iff_cks_QPred (V : WordProg) (x : Word) (m_u m_v : Nat) :
    (∃ u : Word, u.length ≤ m_u ∧
      ∀ v : Word, v.length ≤ m_v → V.accepts (pairWord x (pairWord u v)) = true) ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (max m_u m_v + 1) (sigma2CKSVerifier V x m_u m_v)
        2 true [] := by
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append,
    sigma2CKSVerifier, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨u, hu, hall⟩
    refine ⟨padWord (max m_u m_v) u,
      padWord_length (Nat.le_trans hu (Nat.le_max_left _ _)), fun bv _ => ?_⟩
    rw [unpadWord_padWord]
    refine ⟨hu, ?_⟩
    by_cases hv : (unpadWord bv).length ≤ m_v
    · exact Or.inr (hall _ hv)
    · exact Or.inl hv
  · rintro ⟨blockU, _, hall⟩
    have h0 := hall (padWord (max m_u m_v) []) (padWord_length (Nat.zero_le _))
    refine ⟨unpadWord blockU, h0.1, fun v hv => ?_⟩
    have hbv := hall (padWord (max m_u m_v) v)
      (padWord_length (Nat.le_trans hv (Nat.le_max_right _ _)))
    rw [unpadWord_padWord] at hbv
    rcases hbv.2 with hbad | hok
    · exact absurd hv hbad
    · exact hok

/-- **Bridge 3 Summary (`PNP.CKSAPTimeEqPSPACETheorem`).** Under `NPMV ⊆_c NPSV`, every
language `L ∈ PH` collapses to `Σ_2^P` and therefore compiles pointwise to the two-block
alternating machine `sigmaATM` at depth `2 * (m + 2)` and its path-replay deterministic
evaluator `dfsEval` with stack depth bounded by `2 * (m + 2)`. -/
theorem hnos96_cks_sigmaATM_bridge
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f)
    {L : Lang} (hL : InPH L) :
    ∃ (V : WordProg) (tV pu pv : PolyBound),
      Clocked V tV ∧
      ∀ x : Word,
        let m := max (pu.eval x.length) (pv.eval x.length)
        let M := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1)
          (sigma2CKSVerifier V x (pu.eval x.length) (pv.eval x.length))
        (L x = true ↔ M.eval (2 * (m + 2)) ⟨2, true, [], []⟩ = true) ∧
        (L x = true ↔
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval M ⟨2, true, [], []⟩ (2 * (m + 2)) [] = true) ∧
        (∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls M ⟨2, true, [], []⟩ (2 * (m + 2)) [] t' q →
            q.length ≤ 2 * (m + 2) ∧ ∀ i ∈ q, i < 2) := by
  have hSig2 : InSigmaP 2 L := (hnos96_npmv_refines_npsv_ph_in_sigma2_inter_pi2 hRef hL).1
  obtain ⟨V, tV, pu, pv, htV, hV⟩ := (inSigmaP2_iff_explicit L).mp hSig2
  refine ⟨V, tV, pu, pv, htV, fun x => ?_⟩
  intro m M
  have hQ : L x = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1)
        (sigma2CKSVerifier V x (pu.eval x.length) (pv.eval x.length)) 2 true [] :=
    (hV x).trans (sigma2_iff_cks_QPred V x (pu.eval x.length) (pv.eval x.length))
  have hATM := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval (m + 1)
    (sigma2CKSVerifier V x (pu.eval x.length) (pv.eval x.length)) 2 true []
  have hDS := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m + 1)
    (sigma2CKSVerifier V x (pu.eval x.length) (pv.eval x.length)) 2 true
  exact ⟨hQ.trans hATM.symm, hQ.trans hDS.1.symm, hDS.2⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 Summary (`PNP.SelfReduciblePSPACE`).** Contrasts `QBF` downward self-reducibility
with the HNOS `Σ_2^P` collapse:
1. a language passes all local `QBF` self-reduction tests iff it agrees with `evalQBF`;
2. `qbfWord` itself passes all local self-reduction tests;
3. restricting the leading quantifier strictly shortens the `QBF` encoding;
4. if `NPMV ⊆_c NPSV` and `qbfWord ∈ PH`, then `qbfWord ∈ Σ_2^P ∩ Π_2^P`; and
5. if `NPMV ⊆_c NPSV` and `qbfWord ∈ co-NP`, then `qbfWord ∈ NP/poly`. -/
theorem hnos96_self_reducible_qbf_bridge :
    (∀ A : Lang,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest
          (fun qs' f' => some (A (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        A (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest
        (fun qs' f' => some (PNP.SelfReduciblePSPACE.qbfWord
          (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    ((∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) →
      InPH PNP.SelfReduciblePSPACE.qbfWord →
        InSigmaP 2 PNP.SelfReduciblePSPACE.qbfWord ∧ InPiP 2 PNP.SelfReduciblePSPACE.qbfWord) ∧
    ((∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) →
      InCoNP PNP.SelfReduciblePSPACE.qbfWord →
        InNPPoly PNP.SelfReduciblePSPACE.qbfWord) := by
  have hiff : ∀ A : Lang,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest
          (fun qs' f' => some (A (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        A (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f) := by
    intro A
    rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
    exact ⟨fun h qs f => Option.some.inj (h qs f), fun h qs f => congrArg some (h qs f)⟩
  exact ⟨hiff,
    (hiff PNP.SelfReduciblePSPACE.qbfWord).mpr
      (fun qs f => PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF qs f),
    fun q qs f b => PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs f b,
    fun hRef hPH => hnos96_npmv_refines_npsv_ph_in_sigma2_inter_pi2 hRef hPH,
    fun hRef hCoNP => hnos96_npmv_refines_npsv_implies_coNP_in_npPoly hRef _ hCoNP⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Grand Atlas Synthesis -/

/-- **Grand HNOS (1996) × Complexity-Barrier Atlas Synthesis.** Collects all flagship theorems
of this formalization — `NPMV ⊆_c NPSV → NP ⊆ NPSV-sel`, the finite tournament dominating-set
lemma, `co-NP ⊆ NP/poly`, the full Polynomial Hierarchy collapse `PH = Σ_2^P = Π_2^P`, sharpness
theorems and executable `decide` witnesses, and the four repository bridges — alongside
unconditional separations and barrier theorems of `PNP.GrandBarrierSynthesis`. -/
theorem hnos96_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Multivalued refinement, `NPSV`-selectivity, `NPMV_t`, and tournament domination:
    (((∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) →
        (∀ L : Lang, InNP L → InNPSVSelective L) ∧
        (∀ f : MVFun, InNPMVt f → ∃ g : MVFun, InNPSVt g ∧ Refines g f)) ∧
      (∀ (m : Nat) (S : Finset Word), (∀ w ∈ S, w.length = m) →
        ∀ sel : Word → Word → Word,
          (∀ x ∈ S, ∀ y ∈ S, (sel x y = x ∨ sel x y = y) ∧ sel x y = sel y x) →
          ∃ D : Finset Word, D ⊆ S ∧ D.card ≤ m + 1 ∧
            ∀ x ∈ S, x ∈ D ∨ ∃ d ∈ D, sel x d = x)) ∧
    -- (2) Flagship collapses (`NPMV ⊆_c NPSV`, `NP ⊆ NPSV-sel`, and `NP ⊆ P-sel`):
    (((∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) →
        (∀ L : Lang, InCoNP L → InNPPoly L) ∧
        (∀ k : Nat, ∀ L : Lang, InSigmaP k L → InSigmaP 2 L) ∧
        (∀ k : Nat, ∀ L : Lang, InPiP k L → InSigmaP 2 L) ∧
        (∀ L : Lang, InPH L ↔ InSigmaP 2 L) ∧
        (∀ L : Lang, InSigmaP 2 L ↔ InPiP 2 L)) ∧
      ((∀ L : Lang, InNP L → InNPSVSelective L) →
        (∀ L : Lang, InCoNP L → InNPPoly L) ∧
        (∀ k : Nat, ∀ L : Lang, InSigmaP k L → InSigmaP 2 L) ∧
        (∀ k : Nat, ∀ L : Lang, InPiP k L → InSigmaP 2 L) ∧
        (∀ L : Lang, InPH L ↔ InSigmaP 2 L) ∧
        (∀ L : Lang, InSigmaP 2 L ↔ InPiP 2 L)) ∧
      ((∀ L : Lang, InNP L → InPSelective L) →
        (∀ L : Lang, InCoNP L → InNPPoly L) ∧
        (∀ k : Nat, ∀ L : Lang, InSigmaP k L → InSigmaP 2 L) ∧
        (∀ k : Nat, ∀ L : Lang, InPiP k L → InSigmaP 2 L) ∧
        (∀ L : Lang, InPH L ↔ InSigmaP 2 L) ∧
        (∀ L : Lang, InSigmaP 2 L ↔ InPiP 2 L))) ∧
    -- (3) Sharpness theorems and executable `decide` witnesses:
    ((∀ D : Finset (Fin 3), D.card ≤ 1 →
        ¬ ∀ x : Fin 3, x ∈ D ∨ ∃ d ∈ D, rpsSel x d = x) ∧
      (∀ D : Finset (Fin 7), D.card ≤ 2 →
        ¬ ∀ x : Fin 7, x ∈ D ∨ ∃ d ∈ D, paley7Sel x d = x) ∧
      (∀ (M : Nat) (z : Word), z.length = M →
        let L_all : Lang := fun _ => true
        ∃ (G : WordProg) (tG pG : PolyBound), Clocked G tG ∧
          WeakenedRejectionPred L_all G pG M z ∧
          ¬ SelfCheckingRejectionPred L_all G pG M z) ∧
      (toySelfCheckingDom [1, 2] = true ∧ toyRejectionCheck [1, 2] 0 = true ∧
        toySelfCheckingDom [] = false ∧ toyRejectionCheck [] 1 = true)) ∧
    -- (4) Bridges to regular slices, bounded Peano proofs, and `QBF`:
    ((∀ words : List Word, InNPSVSelective (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ φ : Nat, InNPSVSelective (peanoProofBoundedLang φ) ∧ InNPSV (minPeanoProofFun φ)) ∧
      ((∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) →
        InPH PNP.SelfReduciblePSPACE.qbfWord →
          InSigmaP 2 PNP.SelfReduciblePSPACE.qbfWord ∧ InPiP 2 PNP.SelfReduciblePSPACE.qbfWord)) ∧
    -- (5) `GrandBarrierSynthesis`: unconditional diagonal separation, relativization, natural proofs:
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
  exact ⟨⟨fun hRef =>
        ⟨hnos96_npmv_refines_npsv_implies_all_np_npsv_selective hRef,
         hnos96_npmv_refines_npsv_implies_npmvt_refines_npsvt hRef⟩,
      fun m S hSlice sel hsel => tournament_word_slice_dominating_set m S hSlice sel hsel⟩,
    ⟨hnos96_npmv_refines_npsv_implies_ph_eq_sigma2,
      hnos96_all_np_npsv_selective_implies_ph_eq_sigma2,
      hnos96_all_np_p_selective_implies_ph_eq_sigma2⟩,
    ⟨tournament_bound_tight_fin3.1,
      tournament_bound_tight_fin7.1,
      domination_check_essential_for_rejection,
      ⟨witness_hnos_self_checking_2bit.1.1, witness_hnos_self_checking_2bit.1.2,
       witness_hnos_self_checking_2bit.2.2.2.1, witness_hnos_self_checking_2bit.2.2.2.2⟩⟩,
    ⟨fun words => (hnos96_finite_automata_bridge.1 words).2.2.2,
      fun φ => ⟨(hnos96_peano_proof_bridge.2.1 φ).2.2.1, (hnos96_peano_proof_bridge.2.1 φ).2.2.2⟩,
      hnos96_self_reducible_qbf_bridge.2.2.2.1⟩,
    ⟨hcf.2.1,
      ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
      h4b.2.1.1⟩⟩

end PNP.HNOS96.Atlas
