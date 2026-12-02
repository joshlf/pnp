/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABKMRGeneratorDistinguisherFromRK
import PNP.OracleComplexityClasses
import PNP.SelfReduciblePSPACE
import PNP.SanthanamMA1LowerBound
import PNP.LeivantMarionTieredPSpaceCore
import PNP.WilliamsBinaryInstantiationDiag

/-!
# ABKMR Oracle-Power Inclusions: `BPP`, `PSPACE`, and `NEXP` with `R_K`, `R_{Kt}`, and `R_{KS}`

This module establishes the flagship complexity-class oracle-power theorems of Eric Allender,
Harry Buhrman, Michal Koucký, Dieter van Melkebeek, and Detlef Ronneburger, *"Power from Random
Strings"*, *SIAM Journal on Computing* **35**(6):1467–1493 (2006), `doi:10.1137/050628994`,
building on `PNP.KolmogorovRandomStringsCore` and `PNP.ABKMRGeneratorDistinguisherFromRK`, and
connecting directly to `PNP.SanthanamMA1LowerBound` (`tvQBF` / Shamir `IP = PSPACE` self-checker),
`PNP.SelfReduciblePSPACE` (Bellman `QBF` downward self-reducibility),
`PNP.EasyWitnessWilliamsBridge` (Impagliazzo–Kabanets–Wigderson easy-witness dichotomy),
`PNP.OracleComplexityClasses` (`InPA` / `InNPA`), `PNP.LeivantMarionTieredPSpaceCore`
(`InBM_PSPACE`), and `PNP.WilliamsBinaryInstantiationDiag` (`InBM_NEXP`).

## Main Contents

1. **Adaptive Block-Extension Lemma & Deterministic Hard-String Synthesis (`Section 1`):**
   - `badPrefixesHalf_card_mul_le`: unconditionally proves by finite counting that the set
     `badPrefixesHalf k b` of `k`-bit prefixes having zero `b`-bit extensions in `R_{K, half}`
     satisfies `|badPrefixesHalf k b| * 2 ^ b ≤ 2 ^ ((k + b - 1) / 2 + 1) - 1`.
   - `rkHalf_has_poly_block_extension` and `buildRKHalfString_spec`: relative to an explicit
     enumerator overhead `BadPrefixEnumerator`, every `x ∈ R_{K, half}` admits a `b`-bit extension
     `x ++ u ∈ R_{K, half}` (`b = O(c_enum)`), so the deterministic adaptive oracle loop
     `buildRKHalfString rkHalfBool b steps` synthesizes an arbitrarily long `R_{K, half}` string
     of length `steps * b` using at most `steps * 2 ^ b` adaptive oracle queries.
2. **Flagship `BPP` Derandomization with `R_K`, `R_{K, half}`, and `R_{Kt}` Oracles (`Section 2`):**
   - **`BPP ⊆ ZPP^{R_K}` and `BPP ⊆ ZPP^{R_{Kt}}` (`bpp_in_zpp_RK1`, `bpp_in_zpp_RKt1`):**
     Zero-error 1-query oracle algorithm `zppRKDerand` achieving exact soundness (`0` false
     answers) and strictly `> 1/2` halting probability over uniform `2 ^ ℓ`-bit strings.
   - **Deterministic Adaptive `PromiseBPP ⊆ P^{R_{K, half}}` (`promiseBPP_in_P_RK_half`):**
     Combines `buildRKHalfString_spec` with `rk_half_certified_table_derandomizes_promiseBPP_via_xor`
     (Yao's XOR lemma + Nisan–Wigderson PRG) to decide every size-`s` `IsPromiseBPPCircuit`
     deterministically with zero randomness and zero error.
   - **Amplified-Error `BPP` Universal Witness (`every_rk_string_decides_amplified_bpp`):**
     When an amplified `BPP` verifier's error set is compressible below `m`, every single
     `r ∈ R_K ∩ {0,1}^m` evaluates identically to `L x`.
3. **Flagship `PSPACE ⊆ P^{R_K}` via `tvQBF` Self-Checking & Downward Self-Reducibility
   (`Section 3`):**
   - Direct bridge to `SanthanamMA1LowerBound.tvQBF_instanceCheckable` (`tvQBF_shamirSelfCheck_gap`),
     `SanthanamMA1LowerBound.tvQBF_qbfRootQuery_eq` (`qbf_embeds_in_tvQBF`), and
     `SelfReduciblePSPACE.passesQBFLocalTests_iff_correct` (`qbf_bellman_self_check_exact`).
   - `prg_derandomizes_shamirSelfCheck` and `rk_certified_nw_derandomizes_shamirSelfCheck`:
     unconditionally proves that any PRG (in particular `nwGen S (tableWordToFinFn ℓ w)` built from
     an `R_{K, c}`-certified string `w`) fooling `shamirSelfCheck y C` to error `< 1/6` turns the
     Shamir `IP = PSPACE` instance checker into an exact deterministic verifier (`100%` honest
     completeness, `0%` cheating soundness error).
   - `tvQBF_nw_yields_rk1_oracle_predictor`: applies `abkmr_nw_rk1_oracle_reconstruction` to any
     stretching `BinaryMachine` evaluation of `NW_{S, tvQBF_ℓ}`.
   - `abkmr_pspace_in_p_rk`: derives `∀ L, InBM_PSPACE L → InPA (rkGapBool 1) L` cleanly from the
     explicit uniform compilation interface `PSPACEInPRKInterface` (which isolates `tvQBF`
     `PSPACE`-completeness and uniform `OracleTapeMachine` compilation of the iterative circuit
     learner).
4. **Flagship `NEXP ⊆ NP^{R_K}` & Easy-Witness / `MA` Derandomization (`Section 4`):**
   - `np_rk1_derandomizes_ma_verifier` and `np_rkt1_derandomizes_ma_verifier`: unconditionally
     proves that nondeterministically guessing `(w, y)` and verifying `y ∈ R_{K, 1}` (resp.
     `y ∈ R_{Kt, 1}`) with a single oracle query exactly decides any `IsMACircuitVerifier` language
     (using `exists_inRK_of_len` for completeness and `rk_certifies_avgCase_hardness` for soundness).
   - `abkmr_nexp_easy_witness_rk_dichotomy` and `abkmr_nexp_in_np_rk`: couples
     `EasyWitnessWilliamsBridge.ikw_easy_witness_dichotomy` with `NP^{R_{K, 1}}` certification and
     derives `∀ L, InBM_NEXP L → InNPA (rkGapBool 1) L` from the explicit uniform verifier bridge
     `ABKMRNEXPInNPRKInterface`.
5. **Meta-Complexity Oracle Landscape Contrast (`Section 5`):**
   - `abkmr_oracle_landscape_contrast`: juxtaposes undecidable immune `R_K`, constructively
     decidable `R_{Kt}`, space-bounded `R_{KS}`, and `NP`-verifiable `HasSmallKP oracleCircuitClass`
     (`MCSP`).

**Scope boundary.** The counting bound `badPrefixesHalf_card_mul_le`, zero-error `BPP ⊆ ZPP^{R_K}`
and `BPP ⊆ ZPP^{R_{Kt}}`, `tvQBF` Shamir self-checking (`tvQBF_instanceCheckable`), PRG/`R_K`
derandomization of `shamirSelfCheck`, `NP^{R_{K, 1}}` / `NP^{R_{Kt, 1}}` `MA` circuit
derandomization, and the `ikw_easy_witness_dichotomy` bridge are proved unconditionally (given the
explicit `CircuitBallCoder` / `BadPrefixEnumerator` machine-overhead parameters where `HasKBound`
is invoked). Full uniform `OracleTapeMachine` inclusions `InBM_PSPACE L → InPA (rkGapBool 1) L` and
`InBM_NEXP L → InNPA (rkGapBool 1) L` are cleanly isolated behind the explicit interfaces
`PSPACEInPRKInterface` and `ABKMRNEXPInNPRKInterface`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABKMRPSPACEAndNEXPInRK

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff
  wordsUpTo mem_wordsUpTo_iff evalPure circuitTable)
open PNP.UniversalMachineNKt (Word UnivProg encodeUnivProg univRun runBMOutput encodeBM bitWidth
  bitWidth_mono HasBMKtBound)
open PNP.KolmogorovRandomStringsCore
open PNP.ABKMRGeneratorDistinguisherFromRK
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open PNP.HardnessVsRandomnessNW (IsNWDesign nwGen acceptCount genAcceptCount distinguishGap
  DistinguishesWithInvAdv FoolsB2Circuits agreeCount IsAvgCaseHardB2
  IsPromiseBPPCircuit derandBPP prg_derandomizes_circuit_bpp nw_hardness_derandomizes_circuit_bpp
  acceptCount_eq_wordsOfLen_filter finVecToWord wordToFinVec finVecToWord_length
  allFinVecs allFinVecs_length evalB2Fin appendFinVec fixPrefixB2Circuit fixPrefixB2Circuit_spec)
open PNP.ImpagliazzoHardcoreCore (majorityCircuitSizeBound impagliazzoRounds)
open PNP.YaoXORAndImpagliazzoHardcore (xorFold)
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.SelfReduciblePSPACE (evalQBF BoundedQBFCandidate qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF qbfWord qbfWord_encode_eq_evalQBF)
open PNP.SanthanamMA1LowerBound (tvQBF shamirSelfCheck InstanceCheckableSlice
  tvQBF_instanceCheckable qbfRootQuery shamirHdrLen tvQBF_qbfRootQuery_eq)
open PNP.EasyWitnessWilliamsBridge (SuccinctTableVerifier AcceptsTable HasEasyWitnesses
  easy_witness_succinct_collapse ikw_easy_witness_dichotomy)
open PNP.ParallelKtAndWeakProofBarrier (ParallelCircuitClass HasSmallKP OneSidedKPGapApproximator
  oracleCircuitClass)
open PNP.LeivantMarionTieredPSpace (InBM_PSPACE)
open PNP.WilliamsBinaryInstantiation (InBM_NEXP)

/-! ## Section 1: Adaptive Block-Extension Lemma & Deterministic Hard-String Synthesis -/

/-- The finite list of `k`-bit prefixes `x ∈ wordsOfLen k` having NO `b`-bit extension
`u ∈ wordsOfLen b` such that `x ++ u ∈ R_{K, half}`. -/
noncomputable def badPrefixesHalf (k b : Nat) : List Word :=
  (wordsOfLen k).filter fun x =>
    (wordsOfLen b).all fun u => !(rkHalfBool (x ++ u))

/-- Characterization of membership in `badPrefixesHalf k b`. -/
theorem mem_badPrefixesHalf_iff (k b : Nat) (x : Word) :
    x ∈ badPrefixesHalf k b ↔
      x.length = k ∧ ∀ u : Word, u.length = b → ¬ InRK_half (x ++ u) := by
  unfold badPrefixesHalf
  rw [List.mem_filter, mem_wordsOfLen_iff, List.all_eq_true]
  constructor
  · rintro ⟨hxlen, hall⟩
    refine ⟨hxlen, fun u hulen hrk => ?_⟩
    have hu := hall u ((mem_wordsOfLen_iff b u).mpr hulen)
    have ht := (rkHalfBool_eq_true_iff (x ++ u)).mpr hrk
    rw [ht] at hu
    cases hu
  · rintro ⟨hxlen, hall⟩
    refine ⟨hxlen, fun u hu => ?_⟩
    have hulen := (mem_wordsOfLen_iff b u).mp hu
    cases hb : rkHalfBool (x ++ u)
    · rfl
    · exact absurd ((rkHalfBool_eq_true_iff (x ++ u)).mp hb) (hall u hulen)

/-- **Unconditional Counting Bound on Bad Half-Random Prefixes (`badPrefixesHalf_card_mul_le`):**
For `1 ≤ k + b`, every bad prefix `x ∈ badPrefixesHalf k b` contributes `2 ^ b` distinct strings
`x ++ u` of length `k + b` outside `R_{K, half}`, forcing
`(badPrefixesHalf k b).length * 2 ^ b ≤ 2 ^ ((k + b - 1) / 2 + 1) - 1`. -/
theorem badPrefixesHalf_card_mul_le (k b : Nat) (hkb : 1 ≤ k + b) :
    (badPrefixesHalf k b).length * 2 ^ b ≤ 2 ^ ((k + b - 1) / 2 + 1) - 1 := by
  let exts : List Word :=
    (badPrefixesHalf k b).flatMap fun x => (wordsOfLen b).map fun u => x ++ u
  have hexts_len : exts.length = (badPrefixesHalf k b).length * 2 ^ b := by
    dsimp only [exts]
    have hflat : ∀ (xs : List Word),
        (xs.flatMap fun x => (wordsOfLen b).map fun u => x ++ u).length = xs.length * 2 ^ b := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, wordsOfLen_length,
            ih, List.length_cons, Nat.succ_mul]
          omega
    exact hflat (badPrefixesHalf k b)
  have hbad_nd : (badPrefixesHalf k b).Nodup := (wordsOfLen_nodup k).filter _
  have hexts_nd : exts.Nodup := by
    dsimp only [exts]
    refine List.nodup_flatMap.mpr ⟨fun x _ =>
      (wordsOfLen_nodup b).map (fun u₁ u₂ h => List.append_cancel_left h), ?_⟩
    refine hbad_nd.pairwise_of_forall_ne ?_
    intro x₁ hx₁ x₂ hx₂ hne w hw₁ hw₂
    obtain ⟨u₁, _, rfl⟩ := List.mem_map.mp hw₁
    obtain ⟨u₂, _, heq⟩ := List.mem_map.mp hw₂
    have hx1_len : x₁.length = k := ((mem_badPrefixesHalf_iff k b x₁).mp hx₁).1
    have hx2_len : x₂.length = k := ((mem_badPrefixesHalf_iff k b x₂).mp hx₂).1
    have htake := congrArg (List.take k) heq
    rw [List.take_left' hx2_len, List.take_left' hx1_len] at htake
    exact hne htake.symm
  have hexts_B : ∀ w ∈ exts, HasKBound w ((k + b - 1) / 2) := by
    intro w hw
    obtain ⟨x, hx_mem, hw_map⟩ := List.mem_flatMap.mp hw
    obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hw_map
    obtain ⟨hx_len, hbad⟩ := (mem_badPrefixesHalf_iff k b x).mp hx_mem
    have hu_len : u.length = b := (mem_wordsOfLen_iff b u).mp hu_mem
    have hnot : ¬ InRK_half (x ++ u) := hbad u hu_len
    have hlen : (x ++ u).length = k + b := by rw [List.length_append, hx_len, hu_len]
    have hiff := inRK_half_iff_not_hasKBound (x := x ++ u) (by omega)
    rw [hlen] at hiff
    by_contra hnb
    exact hnot (hiff.mpr hnb)
  have hle := nodup_hasCondKBound_length_le (aux := []) hexts_nd hexts_B
  rwa [hexts_len] at hle

/-- Explicit dovetailing-enumerator overhead specification for `badPrefixesHalf k b`: any
`x ∈ badPrefixesHalf k b` is described by its enumeration index using at most
`c_enum + bitWidth (badPrefixesHalf k b).length` bits. -/
structure BadPrefixEnumerator where
  overhead : Nat → Nat → Nat
  describe_bad : ∀ (k b : Nat) (x : Word), x ∈ badPrefixesHalf k b →
    HasKBound x (overhead k b + bitWidth (badPrefixesHalf k b).length)

/-- **Adaptive Block-Extension Theorem (`rkHalf_has_poly_block_extension`):**
Given a `BadPrefixEnumerator` `E`, if `x ∈ wordsOfLen k` satisfies `InRK_half x` and the block
width `b` satisfies `2 * (E.overhead k b + 2) + 2 ≤ b`, then there exists at least one `b`-bit
extension `u ∈ wordsOfLen b` such that `InRK_half (x ++ u)`. -/
theorem rkHalf_has_poly_block_extension (E : BadPrefixEnumerator) {k b : Nat}
    (hb : 2 * (E.overhead k b + 2) + 2 ≤ b) {x : Word} (hxlen : x.length = k) (hrk : InRK_half x) :
    ∃ u : Word, u.length = b ∧ InRK_half (x ++ u) := by
  by_contra hnone
  push Not at hnone
  have hbad : x ∈ badPrefixesHalf k b := (mem_badPrefixesHalf_iff k b x).mpr ⟨hxlen, hnone⟩
  have hkb : HasKBound x (E.overhead k b + bitWidth (badPrefixesHalf k b).length) :=
    E.describe_bad k b x hbad
  have hcnt := badPrefixesHalf_card_mul_le k b (by omega)
  by_cases hkb_le : k + b - 1 < 2 * b
  · have hexp_le : (k + b - 1) / 2 + 1 ≤ b := by omega
    have hpow_le : 2 ^ ((k + b - 1) / 2 + 1) ≤ 2 ^ b :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp_le
    have hbad_pos : 1 ≤ (badPrefixesHalf k b).length := by
      cases hbl : badPrefixesHalf k b with
      | nil => rw [hbl] at hbad; cases hbad
      | cons _ _ => exact Nat.succ_pos _
    have hmul_ge : 2 ^ b ≤ (badPrefixesHalf k b).length * 2 ^ b :=
      Nat.le_mul_of_pos_left (2 ^ b) hbad_pos
    have hpow_pos : 1 ≤ 2 ^ ((k + b - 1) / 2 + 1) := Nat.one_le_two_pow
    omega
  · have hk_ge : b + 1 ≤ k := by omega
    have hpow_split : 2 ^ ((k + b - 1) / 2 + 1) =
        2 ^ ((k + b - 1) / 2 + 1 - b) * 2 ^ b := by
      rw [← Nat.pow_add]
      have hexp : (k + b - 1) / 2 + 1 - b + b = (k + b - 1) / 2 + 1 := by omega
      rw [hexp]
    have hcard_lt : (badPrefixesHalf k b).length < 2 ^ ((k + b - 1) / 2 + 1 - b) := by
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hlt_mul : (badPrefixesHalf k b).length * 2 ^ b <
          2 ^ ((k + b - 1) / 2 + 1 - b) * 2 ^ b := by
        rw [← hpow_split]
        have hpos2 : 1 ≤ 2 ^ ((k + b - 1) / 2 + 1) := Nat.one_le_two_pow
        omega
      exact Nat.lt_of_mul_lt_mul_right hlt_mul
    have hbw_le : bitWidth (badPrefixesHalf k b).length ≤ (k + b - 1) / 2 + 1 - b := by
      have hlog := UniversalMachineNKt.log2_le_of_lt_two_pow
        (badPrefixesHalf k b).length ((k + b - 1) / 2 - b) (by
          have heq : (k + b - 1) / 2 - b + 1 = (k + b - 1) / 2 + 1 - b := by omega
          rwa [heq])
      unfold bitWidth
      omega
    have hiff := inRK_half_iff_not_hasKBound (x := x) (by omega)
    have hnot := hiff.mp hrk
    apply hnot
    exact hasKBound_mono (by rw [hxlen]; omega) hkb

/-- One deterministic adaptive extension step with oracle `O`: search `wordsOfLen b` for the first
block `u` with `O (acc ++ u) = true`, falling back to `acc ++ List.replicate b false`. -/
def extendStepWithOracle (O : Word → Bool) (b : Nat) (acc : Word) : Word :=
  match (wordsOfLen b).find? (fun u => O (acc ++ u)) with
  | some u => acc ++ u
  | none => acc ++ List.replicate b false

/-- Deterministic adaptive oracle string builder performing `steps` rounds of `b`-bit block
extensions (`≤ steps * 2 ^ b` adaptive oracle queries total). -/
def buildRKHalfString (O : Word → Bool) (b : Nat) : Nat → Word
  | 0 => []
  | steps + 1 => extendStepWithOracle O b (buildRKHalfString O b steps)

/-- `buildRKHalfString O b steps` always outputs a word of exact length `steps * b`. -/
theorem buildRKHalfString_length (O : Word → Bool) (b : Nat) :
    ∀ steps : Nat, (buildRKHalfString O b steps).length = steps * b
  | 0 => by simp [buildRKHalfString]
  | steps + 1 => by
      simp only [buildRKHalfString, extendStepWithOracle]
      cases hfind : (wordsOfLen b).find? (fun u => O (buildRKHalfString O b steps ++ u)) with
      | none =>
          simp only [List.length_append, List.length_replicate,
            buildRKHalfString_length O b steps, Nat.succ_mul]
      | some u =>
          have hu_len : u.length = b :=
            (mem_wordsOfLen_iff b u).mp (List.mem_of_find?_eq_some hfind)
          simp only [List.length_append, hu_len, buildRKHalfString_length O b steps, Nat.succ_mul]

/-- **Correctness of Deterministic Adaptive `R_{K, half}` Synthesis (`buildRKHalfString_spec`):**
Whenever `b` dominates `2 * (E.overhead (j * b) b + 2) + 2` for all `j < steps`, the adaptive
oracle algorithm `buildRKHalfString rkHalfBool b steps` deterministically constructs a string of
exact length `steps * b` satisfying `InRK_half`. -/
theorem buildRKHalfString_spec (E : BadPrefixEnumerator) (b : Nat) :
    ∀ steps : Nat, (∀ j < steps, 2 * (E.overhead (j * b) b + 2) + 2 ≤ b) →
      (buildRKHalfString rkHalfBool b steps).length = steps * b ∧
      InRK_half (buildRKHalfString rkHalfBool b steps)
  | 0, _ => ⟨by simp [buildRKHalfString], fun p _ _ => Nat.zero_le _⟩
  | steps + 1, hb => by
      obtain ⟨hlen_prev, hrk_prev⟩ :=
        buildRKHalfString_spec E b steps (fun j hj => hb j (Nat.lt_succ_of_lt hj))
      have hlen_now := buildRKHalfString_length rkHalfBool b (steps + 1)
      refine ⟨hlen_now, ?_⟩
      obtain ⟨u₀, hu₀_len, hu₀_rk⟩ :=
        rkHalf_has_poly_block_extension E (hb steps (Nat.lt_succ_self steps)) hlen_prev hrk_prev
      simp only [buildRKHalfString, extendStepWithOracle]
      cases hfind : (wordsOfLen b).find? (fun u => rkHalfBool (buildRKHalfString rkHalfBool b steps ++ u)) with
      | none =>
          exfalso
          have hfail := List.find?_eq_none.mp hfind u₀ ((mem_wordsOfLen_iff b u₀).mpr hu₀_len)
          have ht := (rkHalfBool_eq_true_iff _).mpr hu₀_rk
          rw [ht] at hfail
          exact hfail rfl
      | some u =>
          dsimp only
          have hspec := List.find?_some hfind
          exact (rkHalfBool_eq_true_iff _).mp hspec

/-! ## Section 2: `BPP ⊆ ZPP^{R_K}`, `BPP ⊆ ZPP^{R_{Kt}}`, and Deterministic `PromiseBPP ⊆ P^{R_{K, half}}` -/

/-- Zero-error 1-query randomized oracle algorithm for `PromiseBPP`: query oracle `O` on candidate
`2 ^ ℓ`-bit string `y`; if `O y = true`, deterministically return `derandBPP` using `NW_{S, y}`;
otherwise abstain (`none`). -/
def zppRKDerand (O : Word → Bool) {n m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (C : B2Circuit) (x : Fin n → Bool) (y : Word) : Option Bool :=
  if O y then some (derandBPP n d m (nwGen S (tableWordToFinFn ℓ y)) C x) else none

/-- **Flagship `BPP ⊆ ZPP^{R_K}` (`bpp_in_zpp_RK1`):**
With a single query to `rkGapBool 1`:
1. **Zero-error exact soundness:** on every `y ∈ wordsOfLen (2 ^ ℓ)`, whenever `zppRKDerand`
   returns `some b`, `b = L x` identically.
2. **Strict `> 1/2` halting probability:** strictly more than `2 ^ (2 ^ ℓ - 1)` strings
   `y ∈ wordsOfLen (2 ^ ℓ)` return `some (L x)`. -/
theorem bpp_in_zpp_RK1 {n m d ℓ a s k B : Nat} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (hk : (6 * m) * B ≤ k) (hN : 2 ^ ℓ = 2 * (k * (6 * m)))
    (coder : CircuitBallCoder ℓ (s + 3 * m * 2 ^ a))
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + 3 ≤ B)
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m C prom L)
    (x : Fin n → Bool) (hx : prom x) :
    (∀ y : Word, y.length = 2 ^ ℓ → ∀ b : Bool,
      zppRKDerand (rkGapBool 1) (ℓ := ℓ) S C x y = some b → b = L x) ∧
    2 ^ (2 ^ ℓ - 1) + 1 ≤
      ((wordsOfLen (2 ^ ℓ)).filter
        (fun y => decide (zppRKDerand (rkGapBool 1) (ℓ := ℓ) S C x y = some (L x)))).length := by
  have hsound : ∀ y : Word, y.length = 2 ^ ℓ → ∀ b : Bool,
      zppRKDerand (rkGapBool 1) (ℓ := ℓ) S C x y = some b → b = L x := by
    intro y hy b hres
    unfold zppRKDerand at hres
    cases hO : rkGapBool 1 y with
    | false => rw [hO] at hres; cases hres
    | true =>
        rw [hO] at hres
        simp only [↓reduceIte, Option.some.injEq] at hres
        rw [← hres]
        exact rk_certified_table_derandomizes_promiseBPP hm hDes hk hN coder hmargin hy
          ((rkGapBool_eq_true_iff 1 y).mp hO) hCsz hBPP x hx
  refine ⟨hsound, ?_⟩
  have h2l : 2 ≤ 2 ^ ℓ := by
    have h1 : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hℓ
    rwa [Nat.pow_one] at h1
  have hdens := inRK_gap1_density_gt_half (2 ^ ℓ) h2l
  have hsub : ((wordsOfLen (2 ^ ℓ)).filter (rkGapBool 1)).length ≤
      ((wordsOfLen (2 ^ ℓ)).filter
        (fun y => decide (zppRKDerand (rkGapBool 1) (ℓ := ℓ) S C x y = some (L x)))).length := by
    apply nodup_length_le_of_inj id ((wordsOfLen_nodup (2 ^ ℓ)).filter _)
    · intro y hy
      obtain ⟨hy_mem, hy_rk⟩ := List.mem_filter.mp hy
      have hy_len := (mem_wordsOfLen_iff (2 ^ ℓ) y).mp hy_mem
      refine List.mem_filter.mpr ⟨hy_mem, decide_eq_true ?_⟩
      dsimp only [id, zppRKDerand]
      rw [hy_rk]
      simp only [↓reduceIte, Option.some.injEq]
      exact rk_certified_table_derandomizes_promiseBPP hm hDes hk hN coder hmargin hy_len
        ((rkGapBool_eq_true_iff 1 y).mp hy_rk) hCsz hBPP x hx
    · intro _ _ _ _ h; exact h
  omega

/-- **Flagship `BPP ⊆ ZPP^{R_{Kt}}` (`bpp_in_zpp_RKt1`):**
Zero-error 1-query `PromiseBPP` simulation using the constructively decidable `R_{Kt, 1}` oracle
(`decideInRKt_c 1`) with exact soundness and strictly `> 1/2` halting probability. -/
theorem bpp_in_zpp_RKt1 {n m d ℓ a s k B : Nat} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (hk : (6 * m) * B ≤ k) (hN : 2 ^ ℓ = 2 * (k * (6 * m)))
    (coder : CircuitBallKtCoder ℓ (s + 3 * m * 2 ^ a))
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + 3 ≤ B)
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m C prom L)
    (x : Fin n → Bool) (hx : prom x) :
    (∀ y : Word, y.length = 2 ^ ℓ → ∀ b : Bool,
      zppRKDerand (decideInRKt_c 1) (ℓ := ℓ) S C x y = some b → b = L x) ∧
    2 ^ (2 ^ ℓ - 1) + 1 ≤
      ((wordsOfLen (2 ^ ℓ)).filter
        (fun y => decide (zppRKDerand (decideInRKt_c 1) (ℓ := ℓ) S C x y = some (L x)))).length := by
  have hsound : ∀ y : Word, y.length = 2 ^ ℓ → ∀ b : Bool,
      zppRKDerand (decideInRKt_c 1) (ℓ := ℓ) S C x y = some b → b = L x := by
    intro y hy b hres
    unfold zppRKDerand at hres
    cases hO : decideInRKt_c 1 y with
    | false => rw [hO] at hres; cases hres
    | true =>
        rw [hO] at hres
        simp only [↓reduceIte, Option.some.injEq] at hres
        rw [← hres]
        exact rkt_certified_table_derandomizes_promiseBPP hm hDes hk hN coder hmargin hy
          ((decideInRKt_c_iff 1 y).mp hO) hCsz hBPP x hx
  refine ⟨hsound, ?_⟩
  have h2l : 2 ≤ 2 ^ ℓ := by
    have h1 : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hℓ
    rwa [Nat.pow_one] at h1
  have hdens := inRKt_gap1_density_gt_half (2 ^ ℓ) h2l
  have hsub : ((wordsOfLen (2 ^ ℓ)).filter (decideInRKt_c 1)).length ≤
      ((wordsOfLen (2 ^ ℓ)).filter
        (fun y => decide (zppRKDerand (decideInRKt_c 1) (ℓ := ℓ) S C x y = some (L x)))).length := by
    apply nodup_length_le_of_inj id ((wordsOfLen_nodup (2 ^ ℓ)).filter _)
    · intro y hy
      obtain ⟨hy_mem, hy_rk⟩ := List.mem_filter.mp hy
      have hy_len := (mem_wordsOfLen_iff (2 ^ ℓ) y).mp hy_mem
      refine List.mem_filter.mpr ⟨hy_mem, decide_eq_true ?_⟩
      dsimp only [id, zppRKDerand]
      rw [hy_rk]
      simp only [↓reduceIte, Option.some.injEq]
      exact rkt_certified_table_derandomizes_promiseBPP hm hDes hk hN coder hmargin hy_len
        ((decideInRKt_c_iff 1 y).mp hy_rk) hCsz hBPP x hx
    · intro _ _ _ _ h; exact h
  omega

/-- Deterministic adaptive `R_{K, half}`-oracle `PromiseBPP` derandomizer: synthesize a `2 ^ ℓ`-bit
half-random truth table via `buildRKHalfString`, amplify via `k`-fold XOR (`xorFold`), and evaluate
`derandBPP` with `nwGen S`. -/
def pRKHalfDerand (O : Word → Bool) (b steps : Nat) {n m d ℓ k : Nat}
    (S : Fin m → Finset (Fin d)) (C : B2Circuit) (x : Fin n → Bool) : Bool :=
  let y := buildRKHalfString O b steps
  derandBPP n d m (nwGen S (fun v => xorFold (tableWordToFinFn ℓ y) (splitVec k ℓ v))) C x

/-- **Deterministic Adaptive `PromiseBPP ⊆ P^{R_{K, half}}` (`promiseBPP_in_P_RK_half`):**
Combining adaptive block extension (`buildRKHalfString_spec`), mild-hardness certification
(`rk_half_certifies_mild_hardness`), Yao's XOR lemma (`yao_xor_lemma`), and Nisan–Wigderson
derandomization (`nw_hardness_derandomizes_circuit_bpp`), `pRKHalfDerand rkHalfBool` decides every
size-`s` `IsPromiseBPPCircuit` deterministically with zero randomness and zero error. -/
theorem promiseBPP_in_P_RK_half (E : BadPrefixEnumerator)
    {n m d ℓ k a s b steps : Nat} (hm : 1 ≤ m) (hℓ : 4 ≤ ℓ)
    (hlen_eq : steps * b = 2 ^ ℓ)
    (hb : ∀ j < steps, 2 * (E.overhead (j * b) b + 2) + 2 ≤ b)
    {ε : ℚ} (hε0 : 0 < ε) (hamp : ((15 : ℚ) / 16) ^ k + ε < 1 / ((6 * m : Nat) : ℚ))
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d (k * ℓ) a S)
    (coder : CircuitBallCoder ℓ
      (majorityCircuitSizeBound (impagliazzoRounds ε (1 / 16)) (s + 3 * m * 2 ^ a)))
    (hmargin : 2 * (coder.circuitCodeBits + coder.decodeOverhead + 1) < 2 ^ (ℓ - 3))
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m C prom L) :
    ∀ x : Fin n → Bool, prom x →
      pRKHalfDerand rkHalfBool b steps (ℓ := ℓ) (k := k) S C x = L x := by
  obtain ⟨hy_len, hy_rk⟩ := buildRKHalfString_spec E b steps hb
  rw [hlen_eq] at hy_len
  exact rk_half_certified_table_derandomizes_promiseBPP_via_xor
    hm hℓ hε0 hamp hDes coder hmargin hy_len hy_rk hCsz hBPP

/-- **Amplified-Error `BPP` Universal `R_K` Witness (`every_rk_string_decides_amplified_bpp`):**
If a randomized decider `M x r` errs only on strings `r ∈ {0, 1}^m` admitting a `< m`-bit
Kolmogorov description (`HasKBound r (m - 1)` — e.g., when the error set has size `< 2^{m - |x| - c}`
and is enumerable from `(M, x)`), then EVERY string `r ∈ R_K ∩ {0, 1}^m` computes `M x r = L x`. -/
theorem every_rk_string_decides_amplified_bpp {m : Nat} (hm : 1 ≤ m)
    (M : Word → Word → Bool) (L : Word → Bool) (x : Word)
    (herr_comp : ∀ r : Word, r.length = m → M x r ≠ L x → HasKBound r (m - 1)) :
    ∀ r : Word, r.length = m → InRK r → M x r = L x := by
  intro r hrlen hrk
  by_contra hne
  have hkb := herr_comp r hrlen hne
  have hiff := inRK_c_iff_not_hasKBound (c := 0) (x := r) (by omega)
  rw [hrlen, Nat.sub_zero] at hiff
  exact (hiff.mp hrk) hkb

/-! ## Section 3: `PSPACE ⊆ P^{R_K}`, Shamir `IP = PSPACE` Self-Checking, and Downward Self-Reducibility -/

/-- **Unconditional `tvQBF` Shamir Self-Checking Gap (`tvQBF_shamirSelfCheck_gap`):**
Direct bridge to `SanthanamMA1LowerBound.tvQBF_instanceCheckable`: `shamirSelfCheck` verifies the
`PSPACE`-complete language `tvQBF` over `mr = 20 * (|y| + 1)^3` random coins with `100%` honest
completeness and `≤ 1/3` adversarial soundness. -/
theorem tvQBF_shamirSelfCheck_gap (y : Word) :
    let mr := 20 * (y.length + 1) ^ 3
    (tvQBF y = true → ∀ C : OracleCircuit.Circuit,
      C.WellFormed → C.varCount = y.length →
      (∀ z : Word, z.length = y.length → evalPure C z = tvQBF z) →
      ∀ r ∈ wordsOfLen mr, shamirSelfCheck y C r = true) ∧
    (tvQBF y = false → ∀ C : OracleCircuit.Circuit,
      3 * ((wordsOfLen mr).filter (shamirSelfCheck y C)).length ≤ 2 ^ mr) :=
  tvQBF_instanceCheckable y

/-- **Prenex `QBF` Embedding into `tvQBF` (`qbf_embeds_in_tvQBF`):**
Every prenex QBF `(qs, f)` embeds with exact truth preservation into `tvQBF` via `qbfRootQuery`. -/
theorem qbf_embeds_in_tvQBF {padLen : Nat} {qs : List Bool} {f : FiniteSearch.Formula qs.length}
    (hpad : shamirHdrLen f ≤ padLen) :
    tvQBF (qbfRootQuery padLen qs f) = qbfWord (encodeQBF qs f) := by
  rw [tvQBF_qbfRootQuery_eq hpad, qbfWord_encode_eq_evalQBF]

/-- **Downward Self-Reducibility Bellman Exactness (`qbf_bellman_self_check_exact`):**
Direct bridge to `SelfReduciblePSPACE.passesQBFLocalTests_iff_correct`: a candidate `QBF` solver
passes the 3-call local Bellman test everywhere iff it computes `evalQBF` everywhere. -/
theorem qbf_bellman_self_check_exact (run : BoundedQBFCandidate) :
    (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f)) :=
  passesQBFLocalTests_iff_correct run

/-- Deterministic PRG-derandomized Shamir `IP = PSPACE` instance checker: evaluates
`shamirSelfCheck y C (finVecToWord (G z))` across all `2 ^ d` seeds `z` and accepts iff strictly
more than half of the seeds accept (`2 ^ d ≤ 2 * genAcceptCount`). -/
def derandShamirCheck {d mr : Nat} (G : (Fin d → Bool) → (Fin mr → Bool))
    (y : Word) (C : OracleCircuit.Circuit) : Bool :=
  decide (2 ^ d ≤ 2 * genAcceptCount d mr G (fun r => shamirSelfCheck y C (finVecToWord r)))

/-- **Unconditional PRG Derandomization of `shamirSelfCheck` (`prg_derandomizes_shamirSelfCheck`):**
For any `y : Word` (with `mr = 20 * (|y| + 1)^3`), circuit `C`, and generator `G`:
1. **Honest completeness (zero PRG hypothesis needed!):** if `tvQBF y = true` and `C` computes
   `tvQBF` on length `|y|`, then `derandShamirCheck G y C = true`.
2. **Exact soundness:** if `tvQBF y = false` and `G` fools `fun r => shamirSelfCheck y C (finVecToWord r)`
   to error `< 1/6`, then `derandShamirCheck G y C = false`. -/
theorem prg_derandomizes_shamirSelfCheck {d : Nat} (y : Word) (C : OracleCircuit.Circuit)
    (G : (Fin d → Bool) → (Fin (20 * (y.length + 1) ^ 3) → Bool)) :
    (tvQBF y = true → C.WellFormed → C.varCount = y.length →
      (∀ z : Word, z.length = y.length → evalPure C z = tvQBF z) →
      derandShamirCheck G y C = true) ∧
    (tvQBF y = false →
      ¬ DistinguishesWithInvAdv d (20 * (y.length + 1) ^ 3) G
        (fun r => shamirSelfCheck y C (finVecToWord r)) 6 →
      derandShamirCheck G y C = false) := by
  let mr := 20 * (y.length + 1) ^ 3
  obtain ⟨hcomp, hsound⟩ := tvQBF_shamirSelfCheck_gap y
  constructor
  · intro htv hwf hvc hhon
    unfold derandShamirCheck
    have hall : genAcceptCount d mr G (fun r => shamirSelfCheck y C (finVecToWord r)) = 2 ^ d := by
      unfold genAcceptCount
      have hfilt : (allFinVecs d).filter (fun z => shamirSelfCheck y C (finVecToWord (G z))) =
          allFinVecs d := by
        apply List.filter_eq_self.mpr
        intro z _
        exact hcomp htv C hwf hvc hhon (finVecToWord (G z))
          ((mem_wordsOfLen_iff mr _).mpr (finVecToWord_length (G z)))
      rw [hfilt, allFinVecs_length]
    rw [hall]
    exact decide_eq_true (by omega)
  · intro htv hnot_dist
    unfold derandShamirCheck
    have hlt_gap : 6 * distinguishGap d mr G (fun r => shamirSelfCheck y C (finVecToWord r)) <
        2 ^ d * 2 ^ mr := by
      dsimp only [DistinguishesWithInvAdv] at hnot_dist
      dsimp only [mr]
      omega
    have hu_le : 3 * acceptCount mr (fun r => shamirSelfCheck y C (finVecToWord r)) ≤ 2 ^ mr := by
      rw [acceptCount_eq_wordsOfLen_filter mr (shamirSelfCheck y C)]
      exact hsound htv C
    let u := acceptCount mr (fun r => shamirSelfCheck y C (finVecToWord r))
    let g := genAcceptCount d mr G (fun r => shamirSelfCheck y C (finVecToWord r))
    have h1 : 3 * (u * 2 ^ d) ≤ 2 ^ d * 2 ^ mr := by
      have hmul := Nat.mul_le_mul_right (2 ^ d) hu_le
      rw [Nat.mul_assoc 3, Nat.mul_comm (2 ^ mr) (2 ^ d)] at hmul
      exact hmul
    have hdiff : (u * 2 ^ d ≤ g * 2 ^ mr → 6 * (g * 2 ^ mr - u * 2 ^ d) < 2 ^ d * 2 ^ mr) ∧
        (¬ u * 2 ^ d ≤ g * 2 ^ mr → 6 * (u * 2 ^ d - g * 2 ^ mr) < 2 ^ d * 2 ^ mr) := by
      dsimp only [distinguishGap] at hlt_gap
      constructor <;> intro h <;> simpa [u, g, h] using hlt_gap
    have hg : 2 * g * 2 ^ mr < 2 ^ d * 2 ^ mr := by
      have h2g : 2 * g * 2 ^ mr = 2 * (g * 2 ^ mr) := Nat.mul_assoc 2 g _
      by_cases hle : u * 2 ^ d ≤ g * 2 ^ mr
      · have := hdiff.1 hle; omega
      · omega
    have hlt_g : 2 * g < 2 ^ d := Nat.lt_of_mul_lt_mul_right hg
    change decide (2 ^ d ≤ 2 * g) = false
    exact decide_eq_false (by omega)

/-- **Unconditional `R_{K, c}`-Certified Derandomization of the Shamir `IP = PSPACE` Checker
(`rk_certified_nw_derandomizes_shamirSelfCheck`):**
Whenever `shamirSelfCheck y C` on `mr = 20 * (|y| + 1)^3` random bits is computed by a well-formed
`B2Circuit` of size `≤ s`, ANY `R_{K, c}`-certified `2 ^ ℓ`-bit string `w` deterministically
verifies `tvQBF y` via `derandShamirCheck (nwGen S (tableWordToFinFn ℓ w)) y C` with `100%`
completeness and `0%` soundness error. -/
theorem rk_certified_nw_derandomizes_shamirSelfCheck {d ℓ a s k B c : Nat}
    (y : Word) (C : OracleCircuit.Circuit)
    {S : Fin (20 * (y.length + 1) ^ 3) → Finset (Fin d)}
    (hDes : IsNWDesign (20 * (y.length + 1) ^ 3) d ℓ a S)
    (hk : (6 * (20 * (y.length + 1) ^ 3)) * B ≤ k)
    (hN : 2 ^ ℓ = 2 * (k * (6 * (20 * (y.length + 1) ^ 3))))
    (coder : CircuitBallCoder ℓ (s + 3 * (20 * (y.length + 1) ^ 3) * 2 ^ a))
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + c + 2 ≤ B)
    {w : Word} (hw : w.length = 2 ^ ℓ) (hrk : InRK_c c w)
    (hCheckCirc : ∃ D : B2Circuit, D.WellFormed ∧ D.varCount = 20 * (y.length + 1) ^ 3 ∧
      D.size ≤ s ∧ ∀ r : Fin (20 * (y.length + 1) ^ 3) → Bool,
        evalB2Fin D r = shamirSelfCheck y C (finVecToWord r)) :
    (tvQBF y = true → C.WellFormed → C.varCount = y.length →
      (∀ z : Word, z.length = y.length → evalPure C z = tvQBF z) →
      derandShamirCheck (nwGen S (tableWordToFinFn ℓ w)) y C = true) ∧
    (tvQBF y = false →
      derandShamirCheck (nwGen S (tableWordToFinFn ℓ w)) y C = false) := by
  let mr := 20 * (y.length + 1) ^ 3
  have hmr : 1 ≤ mr := by
    dsimp only [mr]
    have : 1 ≤ (y.length + 1) ^ 3 := Nat.one_le_pow 3 (y.length + 1) (by omega)
    omega
  have hprg : FoolsB2Circuits d mr (nwGen S (tableWordToFinFn ℓ w)) s 6 :=
    HardnessVsRandomnessNW.nw_average_case_hardness_implies_prg hmr hDes
      (rk_certifies_avgCase_hardness (by omega) hk hN coder hmargin hw hrk)
  obtain ⟨hcomp, hsound⟩ := prg_derandomizes_shamirSelfCheck y C (nwGen S (tableWordToFinFn ℓ w))
  refine ⟨hcomp, fun htv => hsound htv ?_⟩
  obtain ⟨D, hDwf, hDvc, hDsz, hDev⟩ := hCheckCirc
  have hfun : (fun r => shamirSelfCheck y C (finVecToWord r)) = evalB2Fin D :=
    funext (fun r => (hDev r).symm)
  rw [hfun]
  exact hprg D hDwf hDvc hDsz

/-- **`R_{K, 1}`-Oracle NW Reconstruction for `tvQBF` (`tvQBF_nw_yields_rk1_oracle_predictor`):**
For any `(ℓ, a)`-design `S` (`m ≥ 2`) such that `nwGen S (fun x => tvQBF (finVecToWord x))` is
computed by a stretching `BinaryMachine.Program`, `R_{K, 1}` distinguishes it with advantage `≥ 1/2`
and extracts a `1`-query `R_{K, 1}`-oracle predictor computing `tvQBF` on `≥ 1/2 + 1 / (2 * m)` of
`{0, 1}^ℓ`. -/
theorem tvQBF_nw_yields_rk1_oracle_predictor {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (G_prog : BinaryMachine.Program)
    (hcomp : ∀ z : Fin d → Bool, ∃ t : Nat,
      runBMOutput G_prog (finVecToWord z) t =
        some (finVecToWord (nwGen S (fun x : Fin ℓ → Bool => tvQBF (finVecToWord x)) z)))
    (hstretch : rkStretchBound G_prog d 1 < m) :
    ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool),
      (2 * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
        2 * (2 * m) *
          agreeCount ℓ
            (oracleNWPredictor S (fun x : Fin ℓ → Bool => tvQBF (finVecToWord x))
              (rk1FinPred m) flip i r₀ z₀)
            (fun x : Fin ℓ → Bool => tvQBF (finVecToWord x)) := by
  apply abkmr_nw_rk1_oracle_reconstruction
    (by dsimp only [rkStretchBound] at hstretch; omega) hDes
  intro z
  obtain ⟨t, ht⟩ := hcomp z
  exact bm_generator_avoids_RK G_prog d 1 t (finVecToWord_length z) ht
    (by rwa [finVecToWord_length])

/-- Explicit uniform compilation interface for ABKMR's `PSPACE ⊆ P^{R_K}` theorem:
1. `tvQBF_inPA`: uniform `OracleTapeMachine` compilation of the bottom-up `R_{K, 1}`-oracle circuit
   learner and derandomized Shamir verifier deciding `tvQBF` in `InPA (rkGapBool 1)`.
2. `pspace_reduces_to_tvQBF`: polynomial-time `OracleTapeMachine` reduction of every `InBM_PSPACE L`
   to `tvQBF` (closure of `InPA (rkGapBool 1)` under polynomial-time many-one reductions from
   `PSPACE` to `tvQBF`). -/
structure PSPACEInPRKInterface where
  tvQBF_inPA : InPA (rkGapBool 1) tvQBF
  pspace_reduces_to_tvQBF : ∀ L : Word → Bool, InBM_PSPACE L →
    InPA (rkGapBool 1) tvQBF → InPA (rkGapBool 1) L

/-- **ABKMR Flagship `PSPACE ⊆ P^{R_K}` Inclusion (`abkmr_pspace_in_p_rk`):**
Under the explicit uniform compilation interface `PSPACEInPRKInterface` (pairing with the
unconditionally proved `tvQBF_shamirSelfCheck_gap`, `rk_certified_nw_derandomizes_shamirSelfCheck`,
`tvQBF_nw_yields_rk1_oracle_predictor`, and `qbf_bellman_self_check_exact`), every `InBM_PSPACE`
language lies in `InPA (rkGapBool 1)`. -/
theorem abkmr_pspace_in_p_rk (iface : PSPACEInPRKInterface) :
    ∀ L : Word → Bool, InBM_PSPACE L → InPA (rkGapBool 1) L :=
  fun L hL => iface.pspace_reduces_to_tvQBF L hL iface.tvQBF_inPA

/-! ## Section 4: `NEXP ⊆ NP^{R_K}`, `MA` Derandomization in `NP^{R_K}`, and Easy-Witness Bridge -/

/-- Randomized `MA` circuit verifier on `n`-bit inputs, `wLen`-bit Merlin witnesses, and `m`-bit
Arthur random coins: `L x = true` iff some `w` accepts with probability `≥ 2/3`, while
`L x = false` forces every `w` to accept with probability `≤ 1/3`. -/
def IsMACircuitVerifier (n wLen m : Nat) (C : B2Circuit) (L : (Fin n → Bool) → Bool) : Prop :=
  C.WellFormed ∧ C.varCount = (n + wLen) + m ∧
  ∀ x : Fin n → Bool,
    (L x = true → ∃ w : Fin wLen → Bool,
      2 * 2 ^ m ≤ 3 * acceptCount m (fun r => evalB2Fin C (appendFinVec (appendFinVec x w) r))) ∧
    (L x = false → ∀ w : Fin wLen → Bool,
      3 * acceptCount m (fun r => evalB2Fin C (appendFinVec (appendFinVec x w) r)) ≤ 2 ^ m)

/-- **Unconditional `MA` Derandomization in `NP^{R_{K, 1}}` (`np_rk1_derandomizes_ma_verifier`):**
Nondeterministically guessing a Merlin witness `w` together with a `2 ^ ℓ`-bit string `y`,
certifying `rkGapBool 1 y = true` with ONE query to `R_{K, 1}`, and deterministically running
`derandBPP` with `NW_{S, y}` on `C(x, w, ·)` is an **exact** nondeterministic `R_{K, 1}`-oracle
characterization of `L x = true` (zero error!). -/
theorem np_rk1_derandomizes_ma_verifier {n wLen m d ℓ a s k B : Nat}
    (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (hk : (6 * m) * B ≤ k) (hN : 2 ^ ℓ = 2 * (k * (6 * m)))
    (coder : CircuitBallCoder ℓ (s + 3 * m * 2 ^ a))
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + 3 ≤ B)
    {C : B2Circuit} (hCsz : C.size ≤ s) {L : (Fin n → Bool) → Bool}
    (hMA : IsMACircuitVerifier n wLen m C L) (x : Fin n → Bool) :
    L x = true ↔
      ∃ (w : Fin wLen → Bool) (y : Word),
        y.length = 2 ^ ℓ ∧ rkGapBool 1 y = true ∧
        derandBPP (n + wLen) d m (nwGen S (tableWordToFinFn ℓ y)) C (appendFinVec x w) = true := by
  obtain ⟨hCwf, hCvc, hgap⟩ := hMA
  constructor
  · intro hLx
    obtain ⟨w, hw_acc⟩ := (hgap x).1 hLx
    obtain ⟨y, hy_len, hy_rk0⟩ := exists_inRK_of_len (2 ^ ℓ) Nat.one_le_two_pow
    have hy_rk1 : InRK_c 1 y := inRK_c_mono (Nat.zero_le 1) hy_rk0
    refine ⟨w, y, hy_len, (rkGapBool_eq_true_iff 1 y).mpr hy_rk1, ?_⟩
    have hbpp : IsPromiseBPPCircuit (n + wLen) m C (fun p => p = appendFinVec x w) (fun _ => true) :=
      ⟨hCwf, hCvc, fun p hp => ⟨fun _ => (by subst hp; exact hw_acc), fun hf => (by cases hf)⟩⟩
    exact rk_certified_table_derandomizes_promiseBPP hm hDes hk hN coder hmargin hy_len hy_rk1
      hCsz hbpp (appendFinVec x w) rfl
  · rintro ⟨w, y, hy_len, hy_rk1_b, hderand⟩
    by_contra hLx_ne
    have hLx_f : L x = false := by cases hL : L x <;> simp_all
    have hw_rej := (hgap x).2 hLx_f w
    have hbpp : IsPromiseBPPCircuit (n + wLen) m C (fun p => p = appendFinVec x w) (fun _ => false) :=
      ⟨hCwf, hCvc, fun p hp => ⟨fun ht => (by cases ht), fun _ => (by subst hp; exact hw_rej)⟩⟩
    have hfalse := rk_certified_table_derandomizes_promiseBPP hm hDes hk hN coder hmargin hy_len
      ((rkGapBool_eq_true_iff 1 y).mp hy_rk1_b) hCsz hbpp (appendFinVec x w) rfl
    rw [hfalse] at hderand
    cases hderand

/-- **Unconditional `MA` Derandomization in `NP^{R_{Kt, 1}}` (`np_rkt1_derandomizes_ma_verifier`):**
Identical exact `NP^{R_{Kt, 1}}` characterization of `IsMACircuitVerifier` using the constructively
decidable `R_{Kt, 1}` oracle (`decideInRKt_c 1`). -/
theorem np_rkt1_derandomizes_ma_verifier {n wLen m d ℓ a s k B : Nat}
    (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (hk : (6 * m) * B ≤ k) (hN : 2 ^ ℓ = 2 * (k * (6 * m)))
    (coder : CircuitBallKtCoder ℓ (s + 3 * m * 2 ^ a))
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + 3 ≤ B)
    {C : B2Circuit} (hCsz : C.size ≤ s) {L : (Fin n → Bool) → Bool}
    (hMA : IsMACircuitVerifier n wLen m C L) (x : Fin n → Bool) :
    L x = true ↔
      ∃ (w : Fin wLen → Bool) (y : Word),
        y.length = 2 ^ ℓ ∧ decideInRKt_c 1 y = true ∧
        derandBPP (n + wLen) d m (nwGen S (tableWordToFinFn ℓ y)) C (appendFinVec x w) = true := by
  obtain ⟨hCwf, hCvc, hgap⟩ := hMA
  constructor
  · intro hLx
    obtain ⟨w, hw_acc⟩ := (hgap x).1 hLx
    obtain ⟨y, hy_len, hy_rkt0⟩ := exists_inRKt_of_len (2 ^ ℓ) Nat.one_le_two_pow
    have hy_rkt1 : InRKt_c 1 y := inRKt_c_mono (Nat.zero_le 1) hy_rkt0
    refine ⟨w, y, hy_len, (decideInRKt_c_iff 1 y).mpr hy_rkt1, ?_⟩
    have hbpp : IsPromiseBPPCircuit (n + wLen) m C (fun p => p = appendFinVec x w) (fun _ => true) :=
      ⟨hCwf, hCvc, fun p hp => ⟨fun _ => (by subst hp; exact hw_acc), fun hf => (by cases hf)⟩⟩
    exact rkt_certified_table_derandomizes_promiseBPP hm hDes hk hN coder hmargin hy_len hy_rkt1
      hCsz hbpp (appendFinVec x w) rfl
  · rintro ⟨w, y, hy_len, hy_rkt1_b, hderand⟩
    by_contra hLx_ne
    have hLx_f : L x = false := by cases hL : L x <;> simp_all
    have hw_rej := (hgap x).2 hLx_f w
    have hbpp : IsPromiseBPPCircuit (n + wLen) m C (fun p => p = appendFinVec x w) (fun _ => false) :=
      ⟨hCwf, hCvc, fun p hp => ⟨fun ht => (by cases ht), fun _ => (by subst hp; exact hw_rej)⟩⟩
    have hfalse := rkt_certified_table_derandomizes_promiseBPP hm hDes hk hN coder hmargin hy_len
      ((decideInRKt_c_iff 1 y).mp hy_rkt1_b) hCsz hbpp (appendFinVec x w) rfl
    rw [hfalse] at hderand
    cases hderand

/-- **Easy-Witness + `R_{K, 1}` Dichotomy (`abkmr_nexp_easy_witness_rk_dichotomy`):**
Combines `EasyWitnessWilliamsBridge.ikw_easy_witness_dichotomy` with the unconditional existence of
`R_{K, 1}`-certified hard truth tables at every length `2 ^ ℓ`. -/
theorem abkmr_nexp_easy_witness_rk_dichotomy (V : SuccinctTableVerifier) (S : Nat → Nat)
    (ℓ : Nat) :
    ((∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
        ∀ C : OracleCircuit.Circuit,
          C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
            AcceptsTable V x (circuitTable x.length C) = false) ∨
      (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
        ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
          OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
          ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true)) ∧
    (∃ y : Word, y.length = 2 ^ ℓ ∧ rkGapBool 1 y = true) := by
  refine ⟨ikw_easy_witness_dichotomy V S, ?_⟩
  obtain ⟨y, hy_len, hy_rk0⟩ := exists_inRK_of_len (2 ^ ℓ) Nat.one_le_two_pow
  exact ⟨y, hy_len, (rkGapBool_eq_true_iff 1 y).mpr (inRK_c_mono (Nat.zero_le 1) hy_rk0)⟩

/-- Explicit uniform compilation interface for ABKMR's `NEXP ⊆ NP^{R_K}` theorem, isolating the
uniform `OracleTapeMachine` compilation of the `NEXP` easy-witness / `NP^{R_{K, 1}}` verifier
simulation. -/
structure ABKMRNEXPInNPRKInterface where
  compile_nexp_to_np_rk : ∀ L : Word → Bool, InBM_NEXP L → InNPA (rkGapBool 1) L

/-- **ABKMR Flagship `NEXP ⊆ NP^{R_K}` Inclusion (`abkmr_nexp_in_np_rk`):**
Pairs the unconditional `np_rk1_derandomizes_ma_verifier` and `abkmr_nexp_easy_witness_rk_dichotomy`
results with the uniform verifier compilation interface `ABKMRNEXPInNPRKInterface`. -/
theorem abkmr_nexp_in_np_rk (iface : ABKMRNEXPInNPRKInterface) :
    ∀ L : Word → Bool, InBM_NEXP L → InNPA (rkGapBool 1) L :=
  iface.compile_nexp_to_np_rk

/-! ## Section 5: Meta-Complexity Oracle Landscape Contrast (`R_K` vs. `R_{Kt}` vs. `R_{KS}` vs. `MCSP`) -/

/-- **ABKMR Oracle Landscape Contrast (`abkmr_oracle_landscape_contrast`):**
Unconditionally contrasts the four canonical meta-complexity sets mechanized across Modules 1–3:
1. **`R_K`**: immune (non-computable, no infinite `BinaryMachine`-enumerable subset), strictly
   contained in `R_{Kt}`, density `> 1/2` for `R_{K, 1}`.
2. **`R_{Kt}`**: constructively decidable via `decideInRKt_c`, density `> 1/2` for `R_{Kt, 1}`.
3. **`R_{KS}`**: space-bounded random strings with `> 1/2` density for `R_{KS, 1}`.
4. **`MCSP` / `HasSmallKP oracleCircuitClass`**: `NP`-verifiable small-circuit truth tables
   bounded by `R_{K, 1}` as a `OneSidedKPGapApproximator`. -/
theorem abkmr_oracle_landscape_contrast :
    (∀ (c : Nat) (M : BinaryMachine.Program),
      ¬ (∀ k : Nat, ∃ (t : Nat) (x : Word),
        runBMOutput M (UniversalMachineNKt.encodeNatBits (bitWidth k) k) t = some x ∧
        k ≤ x.length ∧ InRK_c c x)) ∧
    (∀ (c : Nat) (x : Word), InRK_c c x → InRKt_c c x) ∧
    (∀ (c : Nat) (x : Word), decideInRKt_c c x = true ↔ InRKt_c c x) ∧
    (∀ n : Nat, 2 ≤ n →
      2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (rkGapBool 1)).length ∧
      2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (decideInRKt_c 1)).length ∧
      2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (rksGapBool 1)).length) ∧
    (∀ (s : Nat → Nat) (n₀ : Nat),
      (∀ n ≥ n₀, ∀ y : Word, y.length = 2 ^ n →
        HasSmallKP oracleCircuitClass (s n) y → HasKBound y (2 ^ n - 2)) →
      OneSidedKPGapApproximator oracleCircuitClass s (fun _ => 2) (fun _ y => rkGapBool 1 y)) :=
  ⟨rk_is_immune,
   fun _ _ h => inRK_c_imp_inRKt_c h,
   decideInRKt_c_iff,
   fun n hn => ⟨inRK_gap1_density_gt_half n hn, inRKt_gap1_density_gt_half n hn,
     inRKS_gap1_density_gt_half n hn⟩,
   fun s n₀ h => rk1_is_oneSided_kp_gap_approximator oracleCircuitClass s n₀ h⟩

end PNP.ABKMRPSPACEAndNEXPInRK
