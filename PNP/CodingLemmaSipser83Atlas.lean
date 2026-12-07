/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sipser83KolmogorovCDAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Sipser (1983) Coding Lemma Atlas: Five Bridges and Grand Synthesis

This module connects the formalization of Michael Sipser,
*"A complexity theoretic approach to randomness"*, *Proceedings of the Fifteenth Annual ACM
Symposium on Theory of Computing (STOC '83)*, pp. 330–335 (April 1983),
`doi:10.1145/800061.808762`, to five existing modules of this library and collects the flagship
theorems in one statement.

## Bridges

1. **`PNP.FiniteAutomata` (Section 1).** Every fixed-length slice of a recognizer compiles to an
   explicit `DFA` (`sliceDFA`), and Sipser's Coding Lemma supplies linear hash maps whose values
   identify each word accepted by that automaton (`sipser83_finite_automata_bridge`).
2. **`PNP.ComputablePeanoProof` (Section 2).** The bounded Peano proof language
   `peanoProofBoundedLang φ` is decided by a clocked word program, hence lies in
   `P ⊆ BPP ⊆ Σ_2^P ∩ Π_2^P` (`sipser83_peano_proof_bridge`).
3. **`PNP.CKSAPTimeEqPSPACETheorem` (Section 3).** Every `BPP` language compiles, through the
   concrete `Σ_2^P` verifier, to the two-block alternating machine `sigmaATM` and its
   space-bounded path-replay evaluator (`sipser83_cks_sigmaATM_bridge`).
4. **`PNP.SelfReduciblePSPACE` (Section 4).** The quantified Boolean formula language `qbfWord`
   passes the local self-reduction tests, and if it were in `BPP` it would lie in
   `Σ_2^P ∩ Π_2^P` (`sipser83_self_reducible_qbf_bridge`).
5. **`PNP.GrandBarrierSynthesis` (Section 5).** `sipser83_grand_barrier_atlas_synthesis` unites
   the flagship theorems with unconditional separations and barrier results of the library.

## Scope Notes

- **Machine model.** `InP`, `InBPP`, `InSigmaP2`, and `InPiP2` are defined over the clocked word
  programs `WordProg` of `PNP.Sipser83BPPInSigma2Core` with explicit `PolyBound` clocks; hash maps
  are concrete Boolean matrices `BinMat k m` acting on `GF(2)^m`. Every `WordProg` is
  polynomially clocked, but it is not proved here that every polynomial-time Turing machine is
  simulated by some `WordProg` (Cobham's theorem is not mechanized), so the inclusions are
  statements about the classes of this programming system.
- **Coding Lemma versus shift covering.** The isolation condition `∃ H ∀ w ∃ i ∀ w'` obtained
  directly from the Coding Lemma has four quantifier blocks; Sipser's paper credits Gács
  with the improvement to `Σ_2^P ∩ Π_2^P`, and Lautemann (1983) gave the now-standard proof by
  covering `{0,1}^m` with polynomially many XOR-shifts of the accepting set. Both arguments
  decide whether a set is "small" or "large": shift covering certifies largeness by a covering
  family, whereas the Coding Lemma certifies smallness by an isolating hash family and uses the
  pigeonhole bound against large sets. Here the `Σ_2^P` bound is derived from the Coding Lemma
  itself, by distributing the inner universal quantifier over the polynomially many hash
  indices `i`. Shift covering is not formalized in these modules.
- **`CD^t` versus `C^t`.** Generation complexity `C^t` asks for a short program that prints `x`;
  distinguishing complexity `CD^t` only asks for a short program that recognizes `x`. The
  inequality `CD ≤ C + O(1)` is proved with explicit constants; the Coding Lemma bounds `CD` of
  every element of a polynomial-time recognizable set by essentially the logarithm of the set
  size, relative to a hash-family advice string. No comparable bound for `C^t` is claimed.
- **Open problems.** No unrelativized separation is claimed; whether `BPP = P`, and whether the
  quantified Boolean formula language lies in `BPP`, remain open and appear only as hypotheses.
-/

set_option autoImplicit false

namespace PNP.Sipser83.Atlas

open PNP.Sipser83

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

/-- The list of words of length `m` accepted by the recognizer `R`. -/
def sliceList (R : WordProg) (m : Nat) : List Word :=
  (wordsOfLen m).filter (fun w => R.accepts w)

/-- The explicit product-union `DFA` for the length-`m` slice of the recognizer `R`, compiled by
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

/-- The slice automaton accepts exactly the word encodings of the vectors in `sliceSet R m`. -/
theorem sliceDFA_accepts_iff_sliceSet (R : WordProg) (m : Nat) (w : Word) :
    w ∈ (sliceDFA R m).accepts ↔ ∃ xf ∈ sliceSet R m, w = List.ofFn xf := by
  rw [sliceDFA_accepts_iff]
  constructor
  · rintro ⟨hlen, hacc⟩
    obtain ⟨xf, rfl⟩ := exists_ofFn_of_length hlen
    exact ⟨xf, by simpa [sliceSet] using hacc, rfl⟩
  · rintro ⟨xf, hx, rfl⟩
    exact ⟨by simp, by simpa [sliceSet] using hx⟩

/-- Every fixed-length slice of a recognizer is a regular language. -/
theorem slice_isRegular (R : WordProg) (m : Nat) :
    Language.IsRegular ({w : Word | w.length = m ∧ R.accepts w = true} : Language Bool) := by
  have hset : ({w : Word | w.length = m ∧ R.accepts w = true} : Language Bool) =
      ({input : Word | input ∈ sliceList R m} : Language Bool) := by
    ext w
    simp only [Set.mem_ofPred_eq, sliceList, List.mem_filter, mem_wordsOfLen]
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (sliceList R m)

/-- **Bridge 1 Summary (`PNP.FiniteAutomata`).** For every recognizer `R` and length `m`, the
slice automaton `sliceDFA R m` accepts exactly the encodings of `sliceSet R m`, the slice is
regular, and whenever the slice has at most `2 ^ (k - 1)` words, Sipser's Coding Lemma yields
`k` linear hash maps such that every word accepted by the automaton is the only accepted word
with its hash value under some map of the family. -/
theorem sipser83_finite_automata_bridge (R : WordProg) (m k : Nat)
    (hS : 2 * (sliceSet R m).card ≤ 2 ^ k) :
    (∀ w : Word, w ∈ (sliceDFA R m).accepts ↔ ∃ xf ∈ sliceSet R m, w = List.ofFn xf) ∧
    Language.IsRegular ({w : Word | w.length = m ∧ R.accepts w = true} : Language Bool) ∧
    (∃ Hs : Fin k → BinMat k m, ∀ w : Word, w ∈ (sliceDFA R m).accepts →
      ∃ (i : Fin k) (xf : BinVec m), w = List.ofFn xf ∧
        ∀ yf : BinVec m, List.ofFn yf ∈ (sliceDFA R m).accepts →
          applyBinMat (Hs i) yf = applyBinMat (Hs i) xf → yf = xf) := by
  refine ⟨sliceDFA_accepts_iff_sliceSet R m, slice_isRegular R m, ?_⟩
  obtain ⟨Hs, hHs⟩ := sipser83_coding_lemma (sliceSet R m) hS
  refine ⟨Hs, fun w hw => ?_⟩
  obtain ⟨xf, hx, rfl⟩ := (sliceDFA_accepts_iff_sliceSet R m w).mp hw
  obtain ⟨i, hi⟩ := hHs xf hx
  refine ⟨i, xf, rfl, fun yf hy heq => ?_⟩
  obtain ⟨yf', hy', hyeq⟩ := (sliceDFA_accepts_iff_sliceSet R m _).mp hy
  have hyy : yf = yf' := List.ofFn_injective hyeq
  rw [← hyy] at hy'
  exact hi.eq_of_apply_eq hy' heq

/-- **Kernel-checked slice automaton run.** For the recognizer that accepts words with leading
bit `true`, the compiled automaton for length `2` accepts `10` and rejects `01`. -/
theorem witness_sliceDFA :
    PNP.FiniteAutomata.decideWord (sliceList .id 2) [true, false] = true ∧
      PNP.FiniteAutomata.decideWord (sliceList .id 2) [false, true] = false := by
  decide

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Length-bounded Peano proof language for the sentence code `φ`: accepts `w` when some Peano
proof code `d ≤ |w|` is accepted by `ComputablePeanoProof.checkProofPeanoNat d φ`. -/
def peanoProofBoundedLang (φ : Nat) : Lang :=
  fun w => (List.range (w.length + 1)).any fun d =>
    PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- Membership in `peanoProofBoundedLang φ` holds exactly when a Peano proof of `φ` with code at
most `|w|` exists. -/
theorem peanoProofBoundedLang_iff (φ : Nat) (w : Word) :
    peanoProofBoundedLang φ w = true ↔
      ∃ d ≤ w.length,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoProofBoundedLang, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

/-- The word program accepting exactly the words of length at least `d`. -/
def lenGeProg (d : Nat) : WordProg := .notB (.lenLt .id (.const (unary d)))

/-- `lenGeProg d` accepts `w` exactly when `d ≤ |w|`. -/
theorem accepts_lenGeProg (d : Nat) (w : Word) :
    (lenGeProg d).accepts w = decide (d ≤ w.length) := by
  have h : (lenGeProg d).accepts w = !decide (w.length < d) := by simp [lenGeProg]
  rw [h]
  by_cases hd : d ≤ w.length
  · simp [hd, Nat.not_lt.mpr hd]
  · simp [hd, Nat.lt_of_not_le hd]

/-- Every bounded Peano proof language is in `P`: if `φ` is provable with least proof code `d₁`,
the language is `{w | d₁ ≤ |w|}`; otherwise it is empty. The case distinction is classical. -/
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

/-- **Bridge 2 Summary (`PNP.ComputablePeanoProof`).** Every bounded Peano proof language is
characterized by bounded provability, lies in `P ⊆ BPP ⊆ Σ_2^P ∩ Π_2^P` on clocked word programs,
and the underlying proof predicate is primitive recursive
(`ComputablePeanoProof.primrecPred_proof_peano`). -/
theorem sipser83_peano_proof_bridge :
    (∀ (φ : Nat) (w : Word),
      peanoProofBoundedLang φ w = true ↔
        ∃ d ≤ w.length,
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ φ : Nat,
      InP (peanoProofBoundedLang φ) ∧ InBPP (peanoProofBoundedLang φ) ∧
      InSigmaP2 (peanoProofBoundedLang φ) ∧ InPiP2 (peanoProofBoundedLang φ)) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) :=
  ⟨peanoProofBoundedLang_iff,
   fun φ =>
     let hP := peanoProofBoundedLang_inP φ
     let hB := inP_subset_inBPP hP
     ⟨hP, hB, sipser83_bpp_subset_sigmaP2 hB, sipser83_bpp_subset_piP2 hB⟩,
   PNP.ComputablePeanoProof.primrecPred_proof_peano⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Decodes a fixed-width block into a variable-length word by stripping leading `false` padding
bits up to the first `true` delimiter (returning `[]` if no delimiter appears). -/
def decodePaddedBlock : Word → Word
  | [] => []
  | true :: bs => bs
  | false :: bs => decodePaddedBlock bs

/-- Encodes a word `w` of length at most `m` as the fixed-width `(m + 1)`-bit block
`0^{m - |w|} 1 w`. -/
def encodePaddedBlock (m : Nat) (w : Word) : Word :=
  List.replicate (m - w.length) false ++ (true :: w)

/-- A padded block has length exactly `m + 1` whenever `|w| ≤ m`. -/
theorem encodePaddedBlock_length {m : Nat} {w : Word} (hw : w.length ≤ m) :
    (encodePaddedBlock m w).length = m + 1 := by
  simp only [encodePaddedBlock, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Decoding inverts padding. -/
theorem decodePaddedBlock_encode (m : Nat) (w : Word) :
    decodePaddedBlock (encodePaddedBlock m w) = w := by
  unfold encodePaddedBlock
  induction (m - w.length) with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, decodePaddedBlock] using ih

/-- Two-block verifier translating a `Σ_2^P` matrix `V` at input `x`, with word bounds `m_y` and
`m_z`, into the `List (List Bool) → Bool` interface of `CKSAPTimeEqPSPACETheorem.QPred` and
`sigmaATM`. -/
def sigma2CKSVerifier (V : WordProg) (x : Word) (m_y m_z : Nat) : List Word → Bool
  | [blockY, blockZ] =>
    decide ((decodePaddedBlock blockY).length ≤ m_y) &&
      (!decide ((decodePaddedBlock blockZ).length ≤ m_z) ||
        V.accepts (pairWord x (pairWord (decodePaddedBlock blockY) (decodePaddedBlock blockZ))))
  | _ => false

/-- The `∃ y ∀ z` condition of a `Σ_2^P` matrix over length-bounded words is exactly the
two-block quantifier predicate `QPred` of the fixed-width verifier. -/
theorem sigma2_iff_cks_QPred (V : WordProg) (x : Word) (m_y m_z : Nat) :
    (∃ y : Word, y.length ≤ m_y ∧
      ∀ z : Word, z.length ≤ m_z → V.accepts (pairWord x (pairWord y z)) = true) ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (max m_y m_z + 1) (sigma2CKSVerifier V x m_y m_z)
        2 true [] := by
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append,
    sigma2CKSVerifier, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨y, hy, hall⟩
    refine ⟨encodePaddedBlock (max m_y m_z) y,
      encodePaddedBlock_length (Nat.le_trans hy (Nat.le_max_left _ _)), fun bz _ => ?_⟩
    rw [decodePaddedBlock_encode]
    refine ⟨hy, ?_⟩
    by_cases hz : (decodePaddedBlock bz).length ≤ m_z
    · exact Or.inr (hall _ hz)
    · exact Or.inl hz
  · rintro ⟨blockY, _, hall⟩
    have h0 := hall (encodePaddedBlock (max m_y m_z) [])
      (encodePaddedBlock_length (Nat.zero_le _))
    refine ⟨decodePaddedBlock blockY, h0.1, fun z hz => ?_⟩
    have hbz := hall (encodePaddedBlock (max m_y m_z) z)
      (encodePaddedBlock_length (Nat.le_trans hz (Nat.le_max_right _ _)))
    rw [decodePaddedBlock_encode] at hbz
    rcases hbz.2 with hbad | hok
    · exact absurd hz hbad
    · exact hok

/-- **Bridge 3 Summary (`PNP.CKSAPTimeEqPSPACETheorem`).** Every `BPP` language compiles
pointwise, through the `Σ_2^P` inclusion proved from the Coding Lemma, to the alternating machine
`sigmaATM` with two quantifier blocks at depth `2 * (m + 2)`, and to the path-replay evaluator
`dfsEval` whose stack depth is bounded by `2 * (m + 2)`. -/
theorem sipser83_cks_sigmaATM_bridge {L : Lang} (hL : InBPP L) :
    ∃ (V : WordProg) (tV wy wz : PolyBound),
      Clocked V tV ∧
      ∀ x : Word,
        let m := max (wy.eval x.length) (wz.eval x.length)
        let M := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1)
          (sigma2CKSVerifier V x (wy.eval x.length) (wz.eval x.length))
        (L x = true ↔ M.eval (2 * (m + 2)) ⟨2, true, [], []⟩ = true) ∧
        (L x = true ↔
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval M ⟨2, true, [], []⟩ (2 * (m + 2)) [] = true) ∧
        (∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls M ⟨2, true, [], []⟩ (2 * (m + 2)) [] t' q →
            q.length ≤ 2 * (m + 2) ∧ ∀ i ∈ q, i < 2) := by
  obtain ⟨V, tV, wy, wz, htV, hV⟩ := sipser83_bpp_subset_sigmaP2 hL
  refine ⟨V, tV, wy, wz, htV, fun x => ?_⟩
  intro m M
  have hQ : L x = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1)
        (sigma2CKSVerifier V x (wy.eval x.length) (wz.eval x.length)) 2 true [] :=
    (hV x).trans (sigma2_iff_cks_QPred V x (wy.eval x.length) (wz.eval x.length))
  have hATM := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval (m + 1)
    (sigma2CKSVerifier V x (wy.eval x.length) (wz.eval x.length)) 2 true []
  have hDS := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m + 1)
    (sigma2CKSVerifier V x (wy.eval x.length) (wz.eval x.length)) 2 true
  exact ⟨hQ.trans hATM.symm, hQ.trans hDS.1.symm, hDS.2⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 Summary (`PNP.SelfReduciblePSPACE`).** (1) A language passes all local
self-reduction tests for quantified Boolean formulas exactly when it agrees with `evalQBF` on
every encoded instance; (2) the language `qbfWord` itself passes all of them; (3) restriction of
the leading variable strictly shortens the encoding; and (4) if `qbfWord` were in `BPP`, Sipser's
theorem would place it in `Σ_2^P ∩ Π_2^P`. -/
theorem sipser83_self_reducible_qbf_bridge :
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
    (InBPP PNP.SelfReduciblePSPACE.qbfWord →
      InSigmaP2 PNP.SelfReduciblePSPACE.qbfWord ∧ InPiP2 PNP.SelfReduciblePSPACE.qbfWord) := by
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
    fun hB => sipser83_bpp_subset_sigmaP2_inter_piP2 hB⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Grand Atlas Synthesis -/

/-- **Grand Sipser (1983) × Complexity-Barrier Atlas Synthesis.** Collects the flagship theorems
of this formalization — the Coding Lemma and its converse, the approximate set-size protocol,
`BPP ⊆ Σ_2^P ∩ Π_2^P`, the theory of `CD^t` and `C^t`, and the sharpness results — together with
unconditional separations and barrier theorems of `PNP.GrandBarrierSynthesis`. -/
theorem sipser83_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship 1A/1B: exact collision counting, Coding Lemma, and converse pigeonhole bound:
    ((∀ (k m : Nat) (x y : BinVec m), x ≠ y → (collideSet k x y).card = 2 ^ (k * m - k)) ∧
      (∀ (m k : Nat) (S : Finset (BinVec m)), 2 * S.card ≤ 2 ^ k →
        ∃ Hs : Fin k → BinMat k m, FamilyIsolates Hs S) ∧
      (∀ (m k : Nat) (S : Finset (BinVec m)), k * 2 ^ k < S.card →
        ∀ Hs : Fin k → BinMat k m, ¬ FamilyIsolates Hs S)) ∧
    -- (2) Universal polynomial clock, quantifier collapse, and `BPP ⊆ Σ_2^P ∩ Π_2^P`:
    ((∀ p : WordProg, ∃ T : PolyBound, Clocked p T) ∧
      (∀ (M k : Nat) (Acc : Finset (BinVec M)), IsolationSigma4 Acc k ↔ IsolationSigma2 Acc k) ∧
      (∀ L : Lang, InBPP L → InSigmaP2 L ∧ InPiP2 L) ∧
      (∀ L : Lang, InP L → InBPP L)) ∧
    -- (3) Flagship 2: `CD ≤ C + O(1)`, incompressibility, and the Coding Lemma bound on `CD`:
    ((∀ (t : Nat) (x y : Word) (s : Nat), CLe t x y s →
        CDLe (fun l => t + 6 * l + 8 * s + 16) x y (s + 52)) ∧
      (∀ (t : Nat → Nat) (y : Word) (n : Nat),
        ∃ x : Word, x.length = n ∧ ∀ s : Nat, s < n → ¬ CDLe t x y s) ∧
      (∀ R : WordProg, ∃ (T : PolyBound) (c₀ : Nat), ∀ m k : Nat,
        2 * (sliceSet R m).card ≤ 2 ^ k →
          ∃ Hs : Fin k → BinMat k m, FamilyIsolates Hs (sliceSet R m) ∧
            ∀ xf ∈ sliceSet R m,
              CDLe (fun l => T.eval l) (List.ofFn xf) (adviceWord Hs)
                (k + Nat.clog 2 k + c₀))) ∧
    -- (4) Flagship 3: sharpness and kernel-checked witnesses:
    ((∀ (m k : Nat) (S : Finset (BinVec m)), S.card = 2 ^ k + 1 →
        ∀ H : BinMat k m, ¬ ∀ x ∈ S, Isolates H S x) ∧
      FamilyIsolates witnessHs witnessS3 ∧
      (∀ Hs : Fin 2 → BinMat 2 4, ¬ FamilyIsolates Hs witnessS9)) ∧
    -- (5) Bridges: regular slices, bounded Peano proofs, and the quantified formula language:
    ((∀ (R : WordProg) (m : Nat),
        Language.IsRegular ({w : Word | w.length = m ∧ R.accepts w = true} : Language Bool)) ∧
      (∀ φ : Nat, InSigmaP2 (peanoProofBoundedLang φ) ∧ InPiP2 (peanoProofBoundedLang φ)) ∧
      (InBPP PNP.SelfReduciblePSPACE.qbfWord →
        InSigmaP2 PNP.SelfReduciblePSPACE.qbfWord ∧ InPiP2 PNP.SelfReduciblePSPACE.qbfWord)) ∧
    -- (6) `GrandBarrierSynthesis`: unconditional separation, relativization, natural proofs:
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
  exact ⟨⟨fun _ _ _ _ hxy => card_binMat_collide hxy,
      fun _ _ S hS => sipser83_coding_lemma S hS,
      fun _ _ S hS Hs => sipser83_large_set_collision S hS Hs⟩,
    ⟨fun p => p.exists_clock,
      fun _ k Acc => isolationSigma4_iff_sigma2 Acc k,
      fun _ hB => sipser83_bpp_subset_sigmaP2_inter_piP2 hB,
      fun _ hP => inP_subset_inBPP hP⟩,
    ⟨fun _ _ _ _ hC => sipser83_cd_le_c_plus_const hC,
      sipser83_cd_incompressible_exists,
      sipser83_coding_lemma_cd_upper_bound⟩,
    ⟨fun m k => (single_hash_and_k_hash_sharpness m k).1,
      witness_three_isolated,
      witness_nine_not_isolated.1⟩,
    ⟨slice_isRegular,
      fun φ => ⟨(sipser83_peano_proof_bridge.2.1 φ).2.2.1, (sipser83_peano_proof_bridge.2.1 φ).2.2.2⟩,
      fun hB => sipser83_bpp_subset_sigmaP2_inter_piP2 hB⟩,
    ⟨hcf.2.1,
      ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
      h4b.2.1.1⟩⟩

end PNP.Sipser83.Atlas
