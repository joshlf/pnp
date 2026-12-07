/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GS88PEqUPIffNoOneWayCore

/-!
# Grollmann–Selman (1988): General `P ≠ NP`, `NP ∩ co-NP` Public-Key Cracking, & Sharpness

This module completes the core Grollmann–Selman (1988) complexity-theoretic cryptography
characterizations (*SIAM J. Comput.* 17(2):309–335, `doi:10.1137/0217018`) and establishes
tightness of every structural hypothesis with unconditional counterexamples and kernel-checked
computational witnesses:

1. **General `P ≠ NP` Equivalence (Section 1):**
   Proves `gs88_P_ne_NP_iff_oneWay_func`: `(∃ L, InNP L ∧ ¬ InP L) ↔ (∃ f, IsWorstCaseOneWay f)`,
   and its contrapositive `gs88_P_eq_NP_iff_all_honest_funcs_invertible`, showing that dropping
   injectivity shifts the exact complexity characterization from `UP` to `NP`.
2. **Disjoint `UP`/`NP` Pairs and `P = NP ∩ co-NP` Public-Key Cracking (Section 2):**
   - Defines `DisjointNPPair`, `DisjointUPPair`, `IsTotalPartition`, and `IsPSeparable`, proving
     `gs88_P_eq_NP_inter_coNP_separates_total_pairs`.
   - Defines total-range deterministic public-key cryptosystems (`TotalRangePKE`) with verifiable
     ciphertexts and unique decryption, proving that `pkPrefixLang S ∈ UP ∩ co-UP ⊆ NP ∩ co-NP`
     and that `P = NP ∩ co-NP` yields full polynomial-time plaintext recovery
     (`gs88_P_eq_NP_inter_coNP_cracks_pke`).
   - Defines verifiable 1-bit total-range public-key systems (`BitPKESystem`), proving the exact
     equivalence `gs88_P_ne_NP_inter_coNP_iff_uncrackable_bit_pke`.
3. **Sharpness Counterexamples and Kernel-Checked `rfl`/`decide` Witnesses (Section 3):**
   - **Honesty is strictly necessary (`dishonest_oneWay_exists_unconditionally`):** constructs an
     explicit polynomial-time **injective** function `fDishonestInj` (and simpler `fShrink`) that
     is dishonest and unconditionally NOT polynomial-time invertible because exponential preimage
     length `2 ^ k` beats every polynomial inverter output-length bound.
   - **Injectivity is strictly necessary for `UP` (`nonInjective_breaks_UP_uniqueness`):**
     exhibits the honest 2-to-1 polynomial-time function `fDropHead (b :: x) := x` whose
     preimage verifier has two distinct witnesses `false :: y` and `true :: y` for every `y`.
   - **Kernel-checked `rfl`/`decide` witnesses:** verifies `invertByPrefixSteps` end-to-end on all
     16 four-bit inputs of an explicit bijective 4-bit toy cipher (`toyCipher4`) and verifies
     `gs88Func` injectivity and prefix recovery on concrete 3-bit inputs of an unambiguous verifier.
-/

set_option autoImplicit false

namespace PNP.GS88PublicKeyAndSharpnessTheorem

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le pairWord_inj bitsToNat bitsToNat_natToBits)
open PNP.WindowCollapseAndMetaComplexity (natToBits)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_tailW bmPolyTimeFn_consBit
  core_id core_const core_headBit core_fst core_snd core_comp core_consBit_of core_tailW_of
  core_isNil_of core_fst_of core_snd_of core_pair core_append core_eq core_ite
  core_iteBool core_loopBits_bounded core_polyBudget)
open PNP.GS88HonestOneWayAndUPCore
open PNP.GS88PEqUPIffNoOneWayCore

/-! ## Section 1: Flagship Theorem 2A — General `P ≠ NP` One-Way Equivalence -/

/-- **Flagship Theorem 2A (General Worst-Case One-Way Functions vs. `P ≠ NP`):**
`P ≠ NP` holds if and only if there exists a (not necessarily injective) polynomial-time honest
worst-case one-way function. -/
theorem gs88_P_ne_NP_iff_oneWay_func :
    (∃ L : Word → Bool, InNP L ∧ ¬ InP L) ↔ ∃ f : Word → Word, IsWorstCaseOneWay f :=
  ⟨P_ne_NP_implies_worstCaseOneWay,
   fun ⟨f, hf⟩ => ⟨prefLang f, worstCaseOneWay_implies_P_ne_NP hf⟩⟩

/-- **Contrapositive General Equivalence:** `NP = P` holds if and only if every honest
polynomial-time computable function is polynomial-time invertible on its range. -/
theorem gs88_P_eq_NP_iff_all_honest_funcs_invertible :
    (∀ L : Word → Bool, InNP L → InP L) ↔
      ∀ f : Word → Word, BMPolyTimeFn f → IsHonest f → IsPolyInvertible f := by
  constructor
  · intro hEq f hbm hhon
    by_contra hnotInv
    have ⟨hNP, hNotP⟩ := worstCaseOneWay_implies_P_ne_NP ⟨hbm, hhon, hnotInv⟩
    exact hNotP (hEq _ hNP)
  · intro hAll L hNP
    by_contra hNotP
    obtain ⟨f, hbm, hhon, hnotInv⟩ := P_ne_NP_implies_worstCaseOneWay ⟨L, hNP, hNotP⟩
    exact hnotInv (hAll f hbm hhon)

/-- Existence of a one-way injection implies `P ≠ NP` via `UP ⊆ NP`. -/
theorem oneWayInjection_implies_P_ne_NP :
    (∃ f : Word → Word, IsOneWayInjection f) → ∃ L : Word → Bool, InNP L ∧ ¬ InP L := by
  rintro ⟨f, hf⟩
  have ⟨hUP, hNotP⟩ := oneWayInjection_implies_P_ne_UP hf
  exact ⟨prefLang f, inUP_subset_inNP hUP, hNotP⟩

/-! ## Section 2: Disjoint `UP`/`NP` Pairs and `P = NP ∩ co-NP` Public-Key Cracking -/

/-- A disjoint `NP` pair `(A, B)`: two `NP` languages with empty intersection. -/
def DisjointNPPair (A B : Word → Bool) : Prop :=
  InNP A ∧ InNP B ∧ ∀ x : Word, ¬ (A x = true ∧ B x = true)

/-- A disjoint `UP` pair `(A, B)`: two `UP` languages with empty intersection. -/
def DisjointUPPair (A B : Word → Bool) : Prop :=
  InUP A ∧ InUP B ∧ ∀ x : Word, ¬ (A x = true ∧ B x = true)

/-- Total partition predicate: every binary word belongs to at least one of `A` or `B`. -/
def IsTotalPartition (A B : Word → Bool) : Prop :=
  ∀ x : Word, A x = true ∨ B x = true

/-- Polynomial-time separability of a disjoint pair `(A, B)`: some `S ∈ P` accepts all of `A`
and rejects all of `B`. -/
def IsPSeparable (A B : Word → Bool) : Prop :=
  ∃ S : Word → Bool, InP S ∧ (∀ x : Word, A x = true → S x = true) ∧
    (∀ x : Word, B x = true → S x = false)

/-- Every disjoint `UP` pair is a disjoint `NP` pair. -/
theorem disjointUPPair_to_NP {A B : Word → Bool} (h : DisjointUPPair A B) : DisjointNPPair A B :=
  ⟨inUP_subset_inNP h.1, inUP_subset_inNP h.2.1, h.2.2⟩

/-- Every total-partition disjoint `NP` pair consists of complementary `NP ∩ co-NP` languages. -/
theorem totalPartition_disjointNPPair_mem_NPInterCoNP {A B : Word → Bool}
    (hdisj : DisjointNPPair A B) (htot : IsTotalPartition A B) :
    InNPInterCoNP A ∧ InNPInterCoNP B := by
  have hB_eq : ∀ x, B x = !A x := by
    intro x
    cases hA : A x <;> cases hB : B x
    · rcases htot x with h1 | h2
      · rw [hA] at h1; exact absurd h1 (by decide)
      · rw [hB] at h2; exact absurd h2 (by decide)
    · rfl
    · rfl
    · exact absurd ⟨hA, hB⟩ (hdisj.2.2 x)
  have hA_eq : ∀ x, A x = !B x := by
    intro x
    rw [hB_eq x, Bool.not_not]
  refine ⟨⟨hdisj.1, inNP_of_eq hdisj.2.1 hB_eq⟩, ⟨hdisj.2.1, inNP_of_eq hdisj.1 hA_eq⟩⟩

/-- If `P = NP ∩ co-NP`, then every total-partition disjoint `NP` pair is `P`-separable. -/
theorem gs88_P_eq_NP_inter_coNP_separates_total_pairs
    (hEq : ∀ L : Word → Bool, InNPInterCoNP L → InP L)
    {A B : Word → Bool} (hdisj : DisjointNPPair A B) (htot : IsTotalPartition A B) :
    IsPSeparable A B := by
  have hA_npconp : InNPInterCoNP A := (totalPartition_disjointNPPair_mem_NPInterCoNP hdisj htot).1
  refine ⟨A, hEq A hA_npconp, fun _ hx => hx, fun x hB => ?_⟩
  cases hA : A x with
  | false => rfl
  | true => exact absurd ⟨hA, hB⟩ (hdisj.2.2 x)

/-- Concrete total-range deterministic public-key cryptosystem with verifiable ciphertext pairs
`(pk, c)`, polynomial-time encryption `enc pk m`, polynomial plaintext honesty, unique decryption,
and total range over valid ciphertexts. -/
structure TotalRangePKE where
  -- Verifiable predicate recognizing valid `(pk, c)` pairs.
  validCtxt : Word → Word → Bool
  -- `validCtxt` is decidable in polynomial time.
  validCtxt_poly : PolyTimeVerifier validCtxt
  -- Deterministic polynomial-time encryption `(pk, m) ↦ c`.
  enc : Word → Word → Word
  -- `enc` is computable by a concrete clocked `BinaryMachine` transducer.
  enc_poly : BMPolyTimeFn (fun z => enc (fstWord z) (sndWord z))
  -- Polynomial honesty coefficient bounding plaintext length in terms of `|(pk, c)|`.
  cw : Nat
  -- Polynomial honesty degree bounding plaintext length in terms of `|(pk, c)|`.
  kw : Nat
  -- Plaintext honesty bound.
  msg_honest : ∀ pk m : Word, m.length ≤ cw * ((pairWord pk (enc pk m)).length + 1) ^ kw
  -- Unique decryption: for each public key `pk`, `enc pk` is injective on plaintexts.
  enc_injective : ∀ pk m₁ m₂ : Word, enc pk m₁ = enc pk m₂ → m₁ = m₂
  -- Total range on valid `(pk, c)`: every valid ciphertext admits a plaintext preimage.
  total_range : ∀ pk c : Word, validCtxt pk c = true → ∃ m : Word, enc pk m = c

/-- Prefix-cracking language for a `TotalRangePKE`: accepts `⟨⟨pk, c⟩, u⟩` iff `(pk, c)` is a valid
ciphertext pair whose unique plaintext `m` has prefix `u`. -/
noncomputable def pkPrefixLang (S : TotalRangePKE) (z : Word) : Bool := by
  classical
  exact decide (isPairWord z = true ∧ isPairWord (fstWord z) = true ∧
    S.validCtxt (fstWord (fstWord z)) (sndWord (fstWord z)) = true ∧
    ∃ m : Word, S.enc (fstWord (fstWord z)) m = sndWord (fstWord z) ∧ sndWord z <+: m)

/-- Specification of `pkPrefixLang S` on canonical nested pairs `pairWord (pairWord pk c) u`. -/
theorem pkPrefixLang_pair_iff (S : TotalRangePKE) (pk c u : Word) :
    pkPrefixLang S (pairWord (pairWord pk c) u) = true ↔
      S.validCtxt pk c = true ∧ ∃ m : Word, S.enc pk m = c ∧ u <+: m := by
  classical
  simp [pkPrefixLang, isPairWord_pairWord]

/-- For every `TotalRangePKE`, the prefix-cracking language `pkPrefixLang S` belongs to `UP`. -/
theorem pkPrefixLang_mem_UP (S : TotalRangePKE) : InUP (pkPrefixLang S) := by
  let V : Word → Word → Bool := fun z m =>
    isPairWord z && isPairWord (fstWord z) &&
      S.validCtxt (fstWord (fstWord z)) (sndWord (fstWord z)) &&
      (S.enc (fstWord (fstWord z)) m == sndWord (fstWord z)) &&
      isPrefix (sndWord z) m
  have hvalCore : CorePolyTimeFn (fun p => [S.validCtxt (fstWord p) (sndWord p)]) :=
    (polyTimeVerifier_iff_core S.validCtxt).mp S.validCtxt_poly
  have hencCore : CorePolyTimeFn (fun p => S.enc (fstWord p) (sndWord p)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr S.enc_poly
  have hV : PolyTimeVerifier V := by
    refine (polyTimeVerifier_iff_core V).mpr ?_
    have hz := core_fst
    have hm := core_snd
    have hpc := core_fst_of hz
    have hpk := core_fst_of hpc
    have hc := core_snd_of hpc
    have hu := core_snd_of hz
    have hp1 := core_comp core_isPairWord hz
    have hp2 := core_comp core_isPairWord hpc
    have hp3 : CorePolyTimeFn (fun p =>
        [S.validCtxt (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p)))]) :=
      (core_comp hvalCore hpc).of_eq fun p => rfl
    have henc : CorePolyTimeFn (fun p => S.enc (fstWord (fstWord (fstWord p))) (sndWord p)) :=
      (core_comp hencCore (core_pair hpk hm)).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hp4 := core_eq henc hc
    have hp5 : CorePolyTimeFn (fun p => [isPrefix (sndWord (fstWord p)) (sndWord p)]) :=
      (core_comp core_isPrefix (core_pair hu hm)).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact core_andBool (core_andBool (core_andBool (core_andBool hp1 hp2) hp3) hp4) hp5
  refine ⟨V, S.cw, S.kw, hV, fun z => ?_, fun z m₁ m₂ h1 h2 => ?_⟩
  · classical
    simp only [pkPrefixLang, decide_eq_true_eq]
    constructor
    · rintro ⟨hp1, hp2, hval, m, henc, hpre⟩
      refine ⟨m, ?_, ?_⟩
      · have hpcEq : pairWord (fstWord (fstWord z)) (sndWord (fstWord z)) = fstWord z :=
          pairWord_of_isPairWord hp2
        have hhon := S.msg_honest (fstWord (fstWord z)) m
        rw [henc, hpcEq] at hhon
        exact le_trans hhon (Nat.mul_le_mul_left S.cw
          (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le z)) S.kw))
      · simp [V, hp1, hp2, hval, henc, (isPrefix_iff _ _).mpr hpre]
    · rintro ⟨m, _, hm⟩
      simp only [V, Bool.and_eq_true, beq_iff_eq, isPrefix_iff] at hm
      exact ⟨hm.1.1.1.1, hm.1.1.1.2, hm.1.1.2, m, hm.1.2, hm.2⟩
  · simp only [V, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact S.enc_injective _ m₁ m₂ (h1.1.2.trans h2.1.2.symm)

/-- For every `TotalRangePKE`, the complement of `pkPrefixLang S` belongs to `NP` (in fact `UP`):
total ciphertext range guarantees that every valid ciphertext has a decryption witness either
matching or failing prefix `u`. -/
theorem pkPrefixLang_mem_coNP (S : TotalRangePKE) : InCoNP (pkPrefixLang S) := by
  let isValid : Word → Bool := fun z =>
    isPairWord z && isPairWord (fstWord z) &&
      S.validCtxt (fstWord (fstWord z)) (sndWord (fstWord z))
  let V : Word → Word → Bool := fun z w =>
    match w with
    | [] => !isValid z
    | true :: m =>
        isValid z &&
          (S.enc (fstWord (fstWord z)) m == sndWord (fstWord z)) &&
          !isPrefix (sndWord z) m
    | false :: _ => false
  have hvalCore : CorePolyTimeFn (fun p => [S.validCtxt (fstWord p) (sndWord p)]) :=
    (polyTimeVerifier_iff_core S.validCtxt).mp S.validCtxt_poly
  have hencCore : CorePolyTimeFn (fun p => S.enc (fstWord p) (sndWord p)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr S.enc_poly
  have hisVal : CorePolyTimeFn (fun p => [isValid (fstWord p)]) := by
    have hz := core_fst
    have hpc := core_fst_of hz
    have hp1 := core_comp core_isPairWord hz
    have hp2 := core_comp core_isPairWord hpc
    have hp3 : CorePolyTimeFn (fun p =>
        [S.validCtxt (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p)))]) :=
      (core_comp hvalCore hpc).of_eq fun p => rfl
    exact core_andBool (core_andBool hp1 hp2) hp3
  have hV : PolyTimeVerifier V := by
    refine (polyTimeVerifier_iff_core V).mpr ?_
    have hz := core_fst
    have hpc := core_fst_of hz
    have hpk := core_fst_of hpc
    have hc := core_snd_of hpc
    have hu := core_snd_of hz
    have hm := core_tailW_of core_snd
    have henc : CorePolyTimeFn (fun p => S.enc (fstWord (fstWord (fstWord p))) (sndWord p).tail) :=
      (core_comp hencCore (core_pair hpk hm)).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hpre : CorePolyTimeFn (fun p => [isPrefix (sndWord (fstWord p)) (sndWord p).tail]) :=
      (core_comp core_isPrefix (core_pair hu hm)).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have htrueBranch := core_andBool (core_andBool hisVal (core_eq henc hc)) (core_notBool hpre)
    exact (core_ite (core_isNil_of core_snd) (core_notBool hisVal)
      (core_ite (core_comp core_headBit core_snd) htrueBranch (core_const [false]))).of_eq fun p => by
        dsimp only [V]
        cases sndWord p with
        | nil => rfl
        | cons b m => cases b <;> rfl
  refine ⟨V, S.cw + 1, S.kw, hV, fun z => ?_⟩
  classical
  simp only [pkPrefixLang, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro hnot
    by_cases hv : isValid z = true
    · have hv' := hv
      simp only [isValid, Bool.and_eq_true] at hv'
      obtain ⟨m, hm⟩ := S.total_range _ _ hv'.2
      have hnotPre : ¬ (sndWord z <+: m) := fun hpre => hnot ⟨hv'.1.1, hv'.1.2, hv'.2, m, hm, hpre⟩
      have hpreFalse : isPrefix (sndWord z) m = false := by
        cases hp : isPrefix (sndWord z) m with
        | false => rfl
        | true => exact absurd ((isPrefix_iff _ _).mp hp) hnotPre
      refine ⟨true :: m, ?_, by simp [V, hv, hm, hpreFalse]⟩
      have hpcEq : pairWord (fstWord (fstWord z)) (sndWord (fstWord z)) = fstWord z :=
        pairWord_of_isPairWord hv'.1.2
      have hhon := S.msg_honest (fstWord (fstWord z)) m
      rw [hm, hpcEq] at hhon
      have hpow : m.length ≤ S.cw * (z.length + 1) ^ S.kw :=
        le_trans hhon (Nat.mul_le_mul_left S.cw
          (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le z)) S.kw))
      have h1 : 1 ≤ (z.length + 1) ^ S.kw := Nat.one_le_pow S.kw _ (Nat.succ_pos _)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · have hvFalse : isValid z = false := Bool.eq_false_iff.mpr hv
      exact ⟨[], Nat.zero_le _, by simp [V, hvFalse]⟩
  · rintro ⟨w, _, hw⟩ ⟨hp1, hp2, hval, m₀, hm₀, hpre₀⟩
    have hvTrue : isValid z = true := by simp [isValid, hp1, hp2, hval]
    cases w with
    | nil => simp [V, hvTrue] at hw
    | cons b m =>
        cases b with
        | false => simp [V] at hw
        | true =>
            simp only [V, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hw
            have hmeq : m = m₀ := S.enc_injective _ m m₀ (hw.1.2.trans hm₀.symm)
            rw [hmeq, (isPrefix_iff _ _).mpr hpre₀] at hw
            exact Bool.false_ne_true hw.2.symm

/-- Therefore `pkPrefixLang S ∈ NP ∩ co-NP` for every `TotalRangePKE`. -/
theorem pkPrefixLang_mem_NPInterCoNP (S : TotalRangePKE) : InNPInterCoNP (pkPrefixLang S) :=
  ⟨inUP_subset_inNP (pkPrefixLang_mem_UP S), pkPrefixLang_mem_coNP S⟩

/-- Polynomial-time full plaintext recovery for a `TotalRangePKE`: a clocked polynomial-time
transducer `crack` recovering the exact plaintext `m` from every valid `(pk, enc pk m)`. -/
def IsPolyCrackablePKE (S : TotalRangePKE) : Prop :=
  ∃ crack : Word → Word, BMPolyTimeFn crack ∧
    ∀ pk m : Word, S.validCtxt pk (S.enc pk m) = true → crack (pairWord pk (S.enc pk m)) = m

/-- One bit-extension step of the polynomial-time PKE cracker given a `pkPrefixLang S` decider. -/
def pkCrackStep (S : TotalRangePKE) (dec : Word → Bool) (u pc : Word) : Word :=
  if S.enc (fstWord pc) u == sndWord pc then u
  else if dec (pairWord pc (u ++ [false])) then u ++ [false]
  else if dec (pairWord pc (u ++ [true])) then u ++ [true]
  else u

private def pkCrackLoopStep (S : TotalRangePKE) (dec : Word → Bool)
    (_ : Bool) (acc pc : Word) : Word :=
  let rem := fstWord acc
  let u := sndWord acc
  if rem.isEmpty then acc
  else pairWord rem.tail (pkCrackStep S dec u pc)

/-- Full plaintext cracker executing `S.cw * (|pc| + 1) ^ S.kw` bit-extension steps. -/
def pkCrack (S : TotalRangePKE) (dec : Word → Bool) (pc : Word) : Word :=
  (List.replicate (S.cw * (pc.length + 1) ^ S.kw) true).foldl
    (fun u _ => pkCrackStep S dec u pc) []

private theorem pkCrackStep_length_le (S : TotalRangePKE) (dec : Word → Bool) (u pc : Word) :
    (pkCrackStep S dec u pc).length ≤ u.length + 1 := by
  unfold pkCrackStep
  split_ifs <;> simp

private theorem foldl_pkCrackLoopStep (S : TotalRangePKE) (dec : Word → Bool) (pc : Word) :
    ∀ (m : Nat) (u : Word),
      (List.replicate m true).foldl (fun a b => pkCrackLoopStep S dec b a pc)
        (pairWord (List.replicate m true) u) =
        pairWord [] ((List.replicate m true).foldl (fun a _ => pkCrackStep S dec a pc) u)
  | 0, _ => rfl
  | m + 1, u => by
      simp only [List.replicate_succ, List.foldl_cons, pkCrackLoopStep, fstWord_pairWord,
        sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      exact foldl_pkCrackLoopStep S dec pc m (pkCrackStep S dec u pc)

private theorem pkCrack_bmPolyTimeFn (S : TotalRangePKE) {dec : Word → Bool} (hdec : InP dec) :
    BMPolyTimeFn (pkCrack S dec) := by
  have hencCore : CorePolyTimeFn (fun p => S.enc (fstWord p) (sndWord p)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr S.enc_poly
  have hdcore : CorePolyTimeFn (fun z => [dec z]) := (inP_iff_corePolyTimeBool dec).mp hdec
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hu := core_snd_of hacc
  have hpc := core_snd_of core_snd
  have hpk := core_fst_of hpc
  have hc := core_snd_of hpc
  have hu0 := core_append hu (core_const [false])
  have hu1 := core_append hu (core_const [true])
  have hencU : CorePolyTimeFn (fun p =>
      S.enc (fstWord (sndWord (sndWord p))) (sndWord (fstWord (sndWord p)))) :=
    (core_comp hencCore (core_pair hpk hu)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hcondEq := core_eq hencU hc
  have hcond0 := core_comp hdcore (core_pair hpc hu0)
  have hcond1 := core_comp hdcore (core_pair hpc hu1)
  have hext : CorePolyTimeFn (fun p =>
      pkCrackStep S dec (sndWord (fstWord (sndWord p))) (sndWord (sndWord p))) :=
    (core_iteBool hcondEq hu (core_iteBool hcond0 hu0 (core_iteBool hcond1 hu1 hu))).of_eq
      fun _ => rfl
  have hstep : CorePolyTimeFn (fun p =>
      pkCrackLoopStep S dec ((fstWord p).headD false)
        (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hext)).of_eq fun p => by
      dsimp only [pkCrackLoopStep]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  let Inv : Word → Word → Prop := fun pc acc =>
    ∃ rem u, acc = pairWord rem u ∧ rem.length + u.length ≤ S.cw * (pc.length + 1) ^ S.kw
  have hloop := core_loopBits_bounded (core_polyBudget S.cw S.kw)
    (core_pair (core_polyBudget S.cw S.kw) (core_const [])) hstep Inv (2 * S.cw + 1) S.kw
    (fun pc => ⟨List.replicate (S.cw * (pc.length + 1) ^ S.kw) true, [], rfl, by simp⟩)
    (fun pc _ acc ⟨rem, u, haccEq, hsum⟩ => by
      subst haccEq
      have h1 : 1 ≤ (pc.length + 1) ^ S.kw := Nat.one_le_pow S.kw _ (Nat.succ_pos _)
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      · cases rem with
        | nil => exact ⟨[], u, by simp [pkCrackLoopStep], hsum⟩
        | cons _ rs =>
            refine ⟨rs, pkCrackStep S dec u pc, by simp [pkCrackLoopStep], ?_⟩
            have hle := pkCrackStep_length_le S dec u pc
            simp only [List.length_cons] at hsum
            omega)
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ((core_snd_of hloop).of_eq fun pc => ?_)
  have hf := foldl_pkCrackLoopStep S dec pc (S.cw * (pc.length + 1) ^ S.kw) []
  simpa only [pkCrack, sndWord_pairWord] using congrArg sndWord hf

private theorem pkCrackStep_invariant (S : TotalRangePKE) (pk m : Word)
    (hval : S.validCtxt pk (S.enc pk m) = true) :
    ∀ (k : Nat) (u : Word),
      (u = m ∨ (u.length = k ∧ u <+: m)) →
      let u' := pkCrackStep S (pkPrefixLang S) u (pairWord pk (S.enc pk m))
      u' = m ∨ (u'.length = k + 1 ∧ u' <+: m) := by
  intro k u hinv
  dsimp only [pkCrackStep]
  simp only [fstWord_pairWord, sndWord_pairWord]
  by_cases hum : S.enc pk u = S.enc pk m
  · have hEq : u = m := S.enc_injective pk u m hum
    simp only [hum, beq_self_eq_true, ↓reduceIte]
    exact Or.inl hEq
  · have hbeq : (S.enc pk u == S.enc pk m) = false := beq_false_of_ne hum
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rcases hinv with rfl | ⟨hlen, ⟨r, hr⟩⟩
    · exact absurd rfl hum
    · cases r with
      | nil =>
          rw [List.append_nil] at hr
          exact absurd (congrArg (S.enc pk) hr) hum
      | cons b rs =>
          cases b with
          | false =>
              have hpre0 : u ++ [false] <+: m :=
                ⟨rs, by rw [← hr]; simp only [List.append_assoc, List.singleton_append]⟩
              have hd0 : pkPrefixLang S (pairWord (pairWord pk (S.enc pk m)) (u ++ [false])) = true :=
                (pkPrefixLang_pair_iff S pk (S.enc pk m) (u ++ [false])).mpr ⟨hval, m, rfl, hpre0⟩
              simp only [hd0, ↓reduceIte]
              exact Or.inr ⟨by simp [hlen], hpre0⟩
          | true =>
              have hpre1 : u ++ [true] <+: m :=
                ⟨rs, by rw [← hr]; simp only [List.append_assoc, List.singleton_append]⟩
              have hd0 : pkPrefixLang S (pairWord (pairWord pk (S.enc pk m)) (u ++ [false])) = false := by
                cases h0 : pkPrefixLang S (pairWord (pairWord pk (S.enc pk m)) (u ++ [false])) with
                | false => rfl
                | true =>
                    obtain ⟨_, m', hm', ⟨r', hr'⟩⟩ := (pkPrefixLang_pair_iff S _ _ _).mp h0
                    have hmeq : m' = m := S.enc_injective pk m' m hm'
                    rw [hmeq, ← hr] at hr'
                    simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
                      List.cons.injEq] at hr'
                    exact absurd hr'.1 (by decide)
              have hd1 : pkPrefixLang S (pairWord (pairWord pk (S.enc pk m)) (u ++ [true])) = true :=
                (pkPrefixLang_pair_iff S pk (S.enc pk m) (u ++ [true])).mpr ⟨hval, m, rfl, hpre1⟩
              simp only [hd0, Bool.false_eq_true, ↓reduceIte, hd1]
              exact Or.inr ⟨by simp [hlen], hpre1⟩

private theorem foldl_pkCrackStep_invariant (S : TotalRangePKE) (pk m : Word)
    (hval : S.validCtxt pk (S.enc pk m) = true) :
    ∀ (steps k : Nat) (u : Word),
      (u = m ∨ (u.length = k ∧ u <+: m)) →
      let out := (List.replicate steps true).foldl
        (fun a _ => pkCrackStep S (pkPrefixLang S) a (pairWord pk (S.enc pk m))) u
      out = m ∨ (out.length = k + steps ∧ out <+: m)
  | 0, _, _, hinv => by simpa using hinv
  | steps + 1, k, u, hinv => by
      rw [List.replicate_succ, List.foldl_cons]
      have h1 := pkCrackStep_invariant S pk m hval k u hinv
      have h2 := foldl_pkCrackStep_invariant S pk m hval steps (k + 1) _ h1
      simpa only [Nat.add_assoc, Nat.add_comm 1 steps] using h2

/-- **Flagship Theorem 2B (Grollmann–Selman Public-Key Cracking Collapse):**
If `P = NP ∩ co-NP`, then EVERY total-range deterministic public-key cryptosystem with verifiable
ciphertexts is completely plaintext-crackable in polynomial time. -/
theorem gs88_P_eq_NP_inter_coNP_cracks_pke
    (hEq : ∀ L : Word → Bool, InNPInterCoNP L → InP L) (S : TotalRangePKE) :
    IsPolyCrackablePKE S := by
  have hdecP : InP (pkPrefixLang S) := hEq (pkPrefixLang S) (pkPrefixLang_mem_NPInterCoNP S)
  refine ⟨pkCrack S (pkPrefixLang S), pkCrack_bmPolyTimeFn S hdecP, fun pk m hval => ?_⟩
  set steps := S.cw * ((pairWord pk (S.enc pk m)).length + 1) ^ S.kw
  have hfin := foldl_pkCrackStep_invariant S pk m hval steps 0 [] (Or.inr ⟨rfl, List.nil_prefix⟩)
  simp only [Nat.zero_add] at hfin
  rcases hfin with hok | ⟨hlen, ⟨r, hr⟩⟩
  · exact hok
  · have hmlen : m.length ≤ steps := S.msg_honest pk m
    have hrlen : r.length = 0 := by
      have := congrArg List.length hr
      rw [List.length_append, hlen] at this
      omega
    have hrnil : r = [] := List.eq_nil_of_length_eq_zero hrlen
    rw [hrnil, List.append_nil] at hr
    exact hr

/-- Concrete 1-bit verifiable total-range public-key cryptosystem (`PKCrack`): `(pk, c)` inputs
are partitioned into `NP`-verifiable `m = 0` ciphertexts (`ctxt0`) and `NP`-verifiable `m = 1`
ciphertexts (`ctxt1`). -/
structure BitPKESystem where
  -- Language of `(pk, c)` pairs encrypting message bit `0` (`false`).
  ctxt0 : Word → Bool
  -- Language of `(pk, c)` pairs encrypting message bit `1` (`true`).
  ctxt1 : Word → Bool
  -- `m = 0` ciphertexts have concrete polynomial-time decryption witnesses (`InNP`).
  ctxt0_inNP : InNP ctxt0
  -- `m = 1` ciphertexts have concrete polynomial-time decryption witnesses (`InNP`).
  ctxt1_inNP : InNP ctxt1
  -- Unambiguous decryption: no `(pk, c)` encrypts both `0` and `1`.
  disjoint : ∀ z : Word, ¬ (ctxt0 z = true ∧ ctxt1 z = true)
  -- Total ciphertext range: every `(pk, c)` encrypts either `0` or `1`.
  total : ∀ z : Word, ctxt0 z = true ∨ ctxt1 z = true

/-- Polynomial-time cracking of a `BitPKESystem`: some `dec ∈ InP` recovers the encrypted bit on
every ciphertext. -/
def IsPolyCrackableBitPKE (B : BitPKESystem) : Prop :=
  ∃ dec : Word → Bool, InP dec ∧
    (∀ z : Word, B.ctxt0 z = true → dec z = false) ∧
    (∀ z : Word, B.ctxt1 z = true → dec z = true)

/-- **Exact `P ≠ NP ∩ co-NP` Characterization via Total-Range 1-Bit PKE (`PKCrack`):**
`P ≠ NP ∩ co-NP` holds if and only if there exists a verifiable total-range 1-bit public-key
cryptosystem that is NOT polynomial-time crackable. -/
theorem gs88_P_ne_NP_inter_coNP_iff_uncrackable_bit_pke :
    (∃ L : Word → Bool, InNPInterCoNP L ∧ ¬ InP L) ↔
      ∃ B : BitPKESystem, ¬ IsPolyCrackableBitPKE B := by
  constructor
  · rintro ⟨L, ⟨hNP, hCoNP⟩, hNotP⟩
    let B : BitPKESystem :=
      { ctxt0 := fun z => !L z
        ctxt1 := L
        ctxt0_inNP := hCoNP
        ctxt1_inNP := hNP
        disjoint := fun z ⟨h0, h1⟩ => by simp [h1] at h0
        total := fun z => by cases h : L z <;> simp }
    refine ⟨B, fun ⟨dec, hdecP, h0, h1⟩ => hNotP (inP_of_eq hdecP fun z => ?_)⟩
    cases hL : L z with
    | false => exact h0 z (by simp [B, hL])
    | true => exact h1 z (by simp [B, hL])
  · rintro ⟨B, hnotCrack⟩
    have hpair := totalPartition_disjointNPPair_mem_NPInterCoNP
      ⟨B.ctxt0_inNP, B.ctxt1_inNP, B.disjoint⟩ B.total
    refine ⟨B.ctxt1, hpair.2, fun hP => hnotCrack ⟨B.ctxt1, hP, fun z h0 => ?_, fun _ h1 => h1⟩⟩
    cases h1 : B.ctxt1 z with
    | false => rfl
    | true => exact absurd ⟨h0, h1⟩ (B.disjoint z)

/-! ## Section 3: Sharpness Counterexamples and Kernel-Checked `rfl`/`decide` Witnesses -/

private theorem two_mul_add_one_lt_sq : ∀ n : Nat, 5 ≤ n → 2 * n + 1 < n * n := by
  intro n hn
  have h1 : 3 * n ≤ n * n := Nat.mul_le_mul_right n (by omega : 3 ≤ n)
  omega

private theorem sq_lt_two_pow : ∀ n : Nat, 5 ≤ n → n * n < 2 ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
      intro hm
      by_cases hm5 : m < 5
      · have hEq : m = 4 := by omega
        subst hEq
        decide
      · have hmge : 5 ≤ m := by omega
        have hih := ih hmge
        have h2 := two_mul_add_one_lt_sq m hmge
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
          rw [Nat.pow_succ, Nat.mul_two]
        have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
        omega

/-- Exponential `2 ^ k` strictly overtakes every polynomial `C * (k + 3) ^ D + C` for some
explicit `k`. -/
theorem exists_exp_gt_poly (C D : Nat) : ∃ k : Nat, C * (k + 3) ^ D + C < 2 ^ k := by
  let a := D + 1
  let b := 2 * C + 2 + 2 * D
  let s := a + b + 5
  refine ⟨2 ^ s, ?_⟩
  have hs5 : 5 ≤ s := by dsimp [s]; omega
  have hsq : s * s < 2 ^ s := sq_lt_two_pow s hs5
  have hlin : a * s + b < 2 ^ s := by
    have hle : a * s + b < s * s := by
      have h1 : a + 1 ≤ s := by dsimp [s]; omega
      have h2 : b < s := by dsimp [s]; omega
      have h3 : (a + 1) * s ≤ s * s := Nat.mul_le_mul_right s h1
      rw [Nat.add_mul, Nat.one_mul] at h3
      omega
    exact Nat.lt_trans hle hsq
  have hC : 2 * C + 2 ≤ 2 ^ (2 * C + 2) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hks : 2 ^ s + 3 ≤ 2 ^ (s + 2) := by
    have h4 : 4 ≤ 2 ^ s := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 2 ^ (s + 2) = 4 * 2 ^ s := by
      rw [Nat.pow_add]; ring
    omega
  have hpowD : (2 ^ s + 3) ^ D ≤ 2 ^ (D * (s + 2)) := by
    calc (2 ^ s + 3) ^ D ≤ (2 ^ (s + 2)) ^ D := Nat.pow_le_pow_left hks D
      _ = 2 ^ ((s + 2) * D) := (Nat.pow_mul 2 (s + 2) D).symm
      _ = 2 ^ (D * (s + 2)) := by rw [Nat.mul_comm]
  have hbound : C * (2 ^ s + 3) ^ D + C < 2 ^ (2 * C + 2 + D * (s + 2)) := by
    have h1 : 1 ≤ (2 ^ s + 3) ^ D := Nat.one_le_pow D _ (by omega)
    have hCmul : C ≤ C * (2 ^ s + 3) ^ D := Nat.le_mul_of_pos_right C h1
    have hstep1 : C * (2 ^ s + 3) ^ D + C < (2 * C + 2) * (2 ^ s + 3) ^ D := by
      have hrew : (2 * C + 2) * (2 ^ s + 3) ^ D =
          C * (2 ^ s + 3) ^ D + C * (2 ^ s + 3) ^ D + 2 * (2 ^ s + 3) ^ D := by ring
      omega
    have hstep2 : (2 * C + 2) * (2 ^ s + 3) ^ D ≤ 2 ^ (2 * C + 2) * 2 ^ (D * (s + 2)) :=
      Nat.mul_le_mul hC hpowD
    rw [← Nat.pow_add] at hstep2
    exact Nat.lt_of_lt_of_le hstep1 hstep2
  have hexp : 2 * C + 2 + D * (s + 2) ≤ 2 ^ s := by
    have hrew : 2 * C + 2 + D * (s + 2) = D * s + (2 * C + 2 + 2 * D) := by ring
    have hDle : D * s ≤ a * s := Nat.mul_le_mul_right s (by dsimp [a]; omega)
    dsimp [b] at hlin
    omega
  exact Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by omega) hexp)

/-- Binary length upper bound: every `n < 2 ^ k` has `(natToBits n).length ≤ k`. -/
theorem natToBits_length_le : ∀ k n : Nat, n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
      have h0 : n = 0 := by omega
      subst h0
      simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hn => by
      rw [natToBits, List.length_cons]
      have hhalf : (m + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      exact Nat.succ_le_succ (natToBits_length_le k ((m + 1) / 2) hhalf)

/-- Binary encoding of `2 ^ k` has bit-length at most `k + 1`. -/
theorem natToBits_two_pow_length_le (k : Nat) : (natToBits (2 ^ k)).length ≤ k + 1 :=
  natToBits_length_le (k + 1) (2 ^ k) (by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega)

/-- `natToBits` is injective on natural numbers (left-inverted by `bitsToNat`). -/
theorem natToBits_injective : Function.Injective natToBits := fun m n h => by
  have := congrArg bitsToNat h
  simpa only [bitsToNat_natToBits] using this

/-- Simple dishonest exponential-shrinkage function `x ↦ natToBits |x|`. -/
def fShrink (x : Word) : Word :=
  natToBits x.length

/-- Dishonest **globally injective** exponential-shrinkage function: compresses `0^n ↦ 1 :: bin(n)`
and preserves all non-zero words verbatim under tag `0 :: x`. -/
def fDishonestInj (x : Word) : Word :=
  if isAllFalse x then true :: natToBits x.length else false :: x

/-- `fShrink` is computable in polynomial time (`BMPolyTimeFn`). -/
theorem fShrink_bmPolyTimeFn : BMPolyTimeFn fShrink :=
  bmPolyTimeFn_binLen

/-- `fShrink` is NOT polynomially honest. -/
theorem fShrink_not_honest : ¬ IsHonest fShrink := by
  rintro ⟨c, d, h⟩
  obtain ⟨k, hk⟩ := exists_exp_gt_poly c d
  have hx := h (List.replicate (2 ^ k) false)
  simp only [fShrink, List.length_replicate] at hx
  have hlen : (natToBits (2 ^ k)).length ≤ k + 3 :=
    le_trans (natToBits_two_pow_length_le k) (by omega)
  have hpow : (natToBits (2 ^ k)).length ^ d ≤ (k + 3) ^ d := Nat.pow_le_pow_left hlen d
  have hmul : c * (natToBits (2 ^ k)).length ^ d ≤ c * (k + 3) ^ d := Nat.mul_le_mul_left c hpow
  omega

/-- `fShrink` is **unconditionally** NOT polynomial-time invertible: any inverter would have to
produce length-`2 ^ k` outputs from `(k + 1)`-bit inputs. -/
theorem fShrink_not_polyInvertible : ¬ IsPolyInvertible fShrink := by
  rintro ⟨g, hg, hrinv⟩
  obtain ⟨C, D, hglen⟩ := bmPolyTimeFn_len_le hg
  obtain ⟨k, hk⟩ := exists_exp_gt_poly C D
  let x₀ := List.replicate (2 ^ k) false
  have hinv : fShrink (g (fShrink x₀)) = fShrink x₀ := hrinv x₀
  have hlenEq : (g (fShrink x₀)).length = 2 ^ k := by
    have hinj := natToBits_injective hinv
    simpa [x₀] using hinj
  have hgbound := hglen (fShrink x₀)
  have hfbound : (fShrink x₀).length + 1 ≤ k + 3 := by
    have := natToBits_two_pow_length_le k
    simp only [fShrink, x₀, List.length_replicate]
    omega
  have hpow : ((fShrink x₀).length + 1) ^ D ≤ (k + 3) ^ D := Nat.pow_le_pow_left hfbound D
  have hmul : C * ((fShrink x₀).length + 1) ^ D ≤ C * (k + 3) ^ D := Nat.mul_le_mul_left C hpow
  omega

/-- Bundled sharpness statement for `fShrink`. -/
theorem fShrink_poly_dishonest_not_invertible :
    BMPolyTimeFn fShrink ∧ ¬ IsHonest fShrink ∧ ¬ IsPolyInvertible fShrink :=
  ⟨fShrink_bmPolyTimeFn, fShrink_not_honest, fShrink_not_polyInvertible⟩

/-- `fDishonestInj` is computable in polynomial time (`BMPolyTimeFn`). -/
theorem fDishonestInj_bmPolyTimeFn : BMPolyTimeFn fDishonestInj :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_iteBool core_isAllFalse (core_consBit_of core_binLen true) (core_consBit_of core_id false))

/-- `fDishonestInj` is **globally injective**. -/
theorem fDishonestInj_injective : Function.Injective fDishonestInj := by
  intro x₁ x₂ heq
  unfold fDishonestInj at heq
  by_cases h1 : isAllFalse x₁ = true <;> by_cases h2 : isAllFalse x₂ = true
  · simp only [h1, h2, ↓reduceIte, List.cons.injEq, true_and] at heq
    have hlen : x₁.length = x₂.length := natToBits_injective heq
    rw [(isAllFalse_iff x₁).mp h1, (isAllFalse_iff x₂).mp h2, hlen]
  · simp [h1, h2] at heq
  · simp [h1, h2] at heq
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at heq
    exact heq

/-- `fDishonestInj` is NOT polynomially honest. -/
theorem fDishonestInj_not_honest : ¬ IsHonest fDishonestInj := by
  rintro ⟨c, d, h⟩
  obtain ⟨k, hk⟩ := exists_exp_gt_poly c d
  have hx := h (List.replicate (2 ^ k) false)
  simp only [fDishonestInj, isAllFalse_replicate, ↓reduceIte, List.length_cons,
    List.length_replicate] at hx
  have hlen : (natToBits (2 ^ k)).length + 1 ≤ k + 3 :=
    le_trans (Nat.succ_le_succ (natToBits_two_pow_length_le k)) (by omega)
  have hpow : ((natToBits (2 ^ k)).length + 1) ^ d ≤ (k + 3) ^ d := Nat.pow_le_pow_left hlen d
  have hmul : c * ((natToBits (2 ^ k)).length + 1) ^ d ≤ c * (k + 3) ^ d :=
    Nat.mul_le_mul_left c hpow
  omega

/-- `fDishonestInj` is **unconditionally** NOT polynomial-time invertible. -/
theorem fDishonestInj_not_polyInvertible : ¬ IsPolyInvertible fDishonestInj := by
  rintro ⟨g, hg, hrinv⟩
  obtain ⟨C, D, hglen⟩ := bmPolyTimeFn_len_le hg
  obtain ⟨k, hk⟩ := exists_exp_gt_poly C D
  let x₀ := List.replicate (2 ^ k) false
  have hinv : g (fDishonestInj x₀) = x₀ := fDishonestInj_injective (hrinv x₀)
  have hlenEq : (g (fDishonestInj x₀)).length = 2 ^ k := by
    rw [hinv]; simp [x₀]
  have hgbound := hglen (fDishonestInj x₀)
  have hfbound : (fDishonestInj x₀).length + 1 ≤ k + 3 := by
    have := natToBits_two_pow_length_le k
    simp only [fDishonestInj, x₀, isAllFalse_replicate, ↓reduceIte, List.length_cons,
      List.length_replicate]
    omega
  have hpow : ((fDishonestInj x₀).length + 1) ^ D ≤ (k + 3) ^ D := Nat.pow_le_pow_left hfbound D
  have hmul : C * ((fDishonestInj x₀).length + 1) ^ D ≤ C * (k + 3) ^ D :=
    Nat.mul_le_mul_left C hpow
  omega

/-- **Flagship Sharpness Theorem 3A (Honesty Is Strictly Necessary):**
There exists unconditionally an injective polynomial-time computable function that is NOT
polynomially honest and NOT polynomial-time invertible (without any `P ≠ UP` assumption). -/
theorem dishonest_oneWay_exists_unconditionally :
    ∃ f : Word → Word, BMPolyTimeFn f ∧ Function.Injective f ∧ ¬ IsHonest f ∧ ¬ IsPolyInvertible f :=
  ⟨fDishonestInj, fDishonestInj_bmPolyTimeFn, fDishonestInj_injective,
    fDishonestInj_not_honest, fDishonestInj_not_polyInvertible⟩

/-- Explicit 2-to-1 polynomial-time honest function dropping the leading bit (`b :: x ↦ x`). -/
def fDropHead (x : Word) : Word :=
  x.tail

/-- `fDropHead` is polynomial-time computable, honest, and polynomial-time invertible, yet NOT
injective. -/
theorem fDropHead_properties :
    BMPolyTimeFn fDropHead ∧ IsHonest fDropHead ∧ IsPolyInvertible fDropHead ∧
      ¬ Function.Injective fDropHead := by
  refine ⟨bmPolyTimeFn_tailW, isHonest_of_length_le 1 fun x => by cases x <;> simp [fDropHead],
    ⟨fun y => false :: y, bmPolyTimeFn_consBit false, fun x => by cases x <;> rfl⟩, ?_⟩
  intro hinj
  have h := hinj (show fDropHead [false] = fDropHead [true] from rfl)
  exact Bool.false_ne_true (List.cons.inj h).1

/-- **Flagship Sharpness Theorem 3B (Injectivity Is Strictly Necessary for `UP`):**
For every `y : Word`, the canonical preimage verifier `prefVerifier fDropHead` accepts two
distinct witnesses `false :: y ≠ true :: y`, breaking `UP` uniqueness everywhere. -/
theorem nonInjective_breaks_UP_uniqueness (y : Word) :
    prefVerifier fDropHead (pairWord y []) (false :: y) = true ∧
      prefVerifier fDropHead (pairWord y []) (true :: y) = true ∧
      (false :: y) ≠ (true :: y) := by
  refine ⟨by simp [prefVerifier, fDropHead, isPairWord_pairWord],
    by simp [prefVerifier, fDropHead, isPairWord_pairWord], by simp⟩

/-- Concrete kernel-checked `decide` witness of 2-to-1 `UP` uniqueness violation on `[true, false]`. -/
theorem nonInjective_witness_decide :
    prefVerifier fDropHead (pairWord [true, false] []) [false, true, false] = true ∧
      prefVerifier fDropHead (pairWord [true, false] []) [true, true, false] = true ∧
      ([false, true, false] : Word) ≠ [true, true, false] := by
  decide

/-! ### Concrete Kernel-Checked `rfl`/`decide` Inversion and `f_V` Witnesses -/

/-- Enumerates all binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- Enumerates all binary words of length at most `maxLen`. -/
def allWordsUpTo : Nat → List Word
  | 0 => [[]]
  | n + 1 => allWordsUpTo n ++ allWordsOfLen (n + 1)

/-- Exact membership characterization of `allWordsOfLen`. -/
theorem mem_allWordsOfLen_iff : ∀ (n : Nat) (x : Word), x ∈ allWordsOfLen n ↔ x.length = n
  | 0, [] => by simp [allWordsOfLen]
  | 0, _ :: _ => by simp [allWordsOfLen]
  | n + 1, [] => by simp [allWordsOfLen]
  | n + 1, b :: xs => by
      cases b <;> simp [allWordsOfLen, mem_allWordsOfLen_iff n xs]

/-- Exact membership characterization of `allWordsUpTo`. -/
theorem mem_allWordsUpTo_iff : ∀ (n : Nat) (x : Word), x ∈ allWordsUpTo n ↔ x.length ≤ n
  | 0, [] => by simp [allWordsUpTo]
  | 0, _ :: _ => by simp [allWordsUpTo]
  | n + 1, x => by
      simp only [allWordsUpTo, List.mem_append, mem_allWordsUpTo_iff n x,
        mem_allWordsOfLen_iff (n + 1) x]
      omega

/-- Computable finite-bound prefix oracle agreeing with `prefLang f` whenever all preimages of
`fstWord z` have length at most `maxLen`. -/
def prefLangBounded (f : Word → Word) (maxLen : Nat) (z : Word) : Bool :=
  isPairWord z && (allWordsUpTo maxLen).any (fun x => (f x == fstWord z) && isPrefix (sndWord z) x)

/-- Exact agreement between computable `prefLangBounded f maxLen` and `prefLang f` when all
preimages have length at most `maxLen`. -/
theorem prefLangBounded_eq_prefLang (f : Word → Word) (maxLen : Nat) (z : Word)
    (hbound : ∀ x : Word, f x = fstWord z → x.length ≤ maxLen) :
    prefLangBounded f maxLen z = prefLang f z := by
  apply Bool.eq_iff_iff.mpr
  rw [prefLang_iff]
  simp only [prefLangBounded, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, isPrefix_iff,
    mem_allWordsUpTo_iff]
  constructor
  · rintro ⟨hp, x, _, hfx, hpre⟩
    exact ⟨hp, x, hfx, hpre⟩
  · rintro ⟨hp, x, hfx, hpre⟩
    exact ⟨hp, x, hbound x hfx, hfx, hpre⟩

/-- Concrete bijective 4-bit toy cipher (1-round Feistel / XOR-mask permutation on 4-bit words,
identity on other lengths). -/
def toyCipher4 : Word → Word
  | [b0, b1, b2, b3] => [xor b2 true, xor b3 false, xor b0 (b2 && b3), xor b1 (xor b2 true)]
  | x => x

/-- Explicit inverse of `toyCipher4`. -/
def toyCipher4Inv : Word → Word
  | [c0, c1, c2, c3] =>
      let b2 := xor c0 true
      let b3 := c1
      [xor c2 (b2 && b3), xor c3 c0, b2, b3]
  | x => x

/-- `toyCipher4Inv` is a literal two-sided inverse to `toyCipher4`, so `toyCipher4` is bijective. -/
theorem toyCipher4_leftInverse (x : Word) : toyCipher4Inv (toyCipher4 x) = x := by
  match x with
  | [b0, b1, b2, b3] =>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl

/-- `toyCipher4` is globally injective. -/
theorem toyCipher4_injective : Function.Injective toyCipher4 :=
  fun x y h => by simpa [toyCipher4_leftInverse] using congrArg toyCipher4Inv h

/-- Kernel-checked `rfl` witness: `invertByPrefixSteps` recovers `[true, false, true, true]` from
its 4-bit `toyCipher4` ciphertext using `prefLangBounded`. -/
theorem toyCipher4_invertByPrefix_rfl :
    invertByPrefixSteps toyCipher4 (prefLangBounded toyCipher4 4) 4
      (toyCipher4 [true, false, true, true]) = [true, false, true, true] :=
  rfl

/-- Exhaustive kernel-checked `decide` verification: `invertByPrefixSteps` recovers EVERY ONE of
the 16 four-bit plaintexts of `toyCipher4`. -/
theorem toyCipher4_invertByPrefix_all16_decide :
    (allWordsOfLen 4).all (fun x =>
      invertByPrefixSteps toyCipher4 (prefLangBounded toyCipher4 4) 4 (toyCipher4 x) == x) =
        true := by
  decide

/-- Concrete 3-bit unambiguous (`UP`) verifier: accepts the unique witness `w = x.map (!·)` iff
`x` is a 3-bit word starting with `true`. -/
def toyUPVerifier3 (x w : Word) : Bool :=
  (x.length == 3) && x.headD false && (w == x.map (!·))

/-- `toyUPVerifier3` satisfies global `UP` witness uniqueness. -/
theorem toyUPVerifier3_unique (x w₁ w₂ : Word)
    (h1 : toyUPVerifier3 x w₁ = true) (h2 : toyUPVerifier3 x w₂ = true) : w₁ = w₂ := by
  simp only [toyUPVerifier3, Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact h1.2.trans h2.2.symm

/-- `gs88Func toyUPVerifier3 1 1` is globally injective by `gs88Func_injective`. -/
theorem gs88Func_toyUPVerifier3_injective :
    Function.Injective (gs88Func toyUPVerifier3 1 1) :=
  gs88Func_injective toyUPVerifier3_unique

/-- Concrete kernel-checked `rfl`/`decide` witnesses exercising `gs88Func toyUPVerifier3 1 1` and
prefix recovery on concrete 3-bit accepting and rejecting inputs. -/
theorem gs88Func_toyUPVerifier3_witness_decide :
    gs88Func toyUPVerifier3 1 1 (pairWord [true, false, true] [false, true, false]) =
        [true, true, false, true] ∧
      gs88Func toyUPVerifier3 1 1 (pairWord [false, true, false] [true, false, true]) =
        false :: pairWord [false, true, false] [true, false, true] ∧
      prefVerifier (gs88Func toyUPVerifier3 1 1)
        (pairWord [true, true, false, true] [true, true, true])
        (pairWord [true, false, true] [false, true, false]) = true := by
  decide

end PNP.GS88PublicKeyAndSharpnessTheorem
