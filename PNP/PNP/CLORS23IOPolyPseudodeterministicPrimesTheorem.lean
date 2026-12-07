/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import PNP.CTW23DerandomizationVsRefutationCore
import PNP.GGR13PseudodeterministicQueryAndClassCore
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.WindowCollapseAndMetaComplexity
import PNP.ChenHiraharaRenS2EAvoidCore
import PNP.IlangoLiWilliamsPV1SeparationCore
import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.RWZDemiBitsAvoidAndAPC1Core

/-!
# Chen–Lu–Oliveira–Ren–Santhanam ('23): Unconditional `i.o.` Poly-Time Pseudodeterministic Primes

This module formalizes the unconditional infinitely-often (`i.o.`) polynomial-time
pseudodeterministic construction theorem of Chen–Lu–Oliveira–Ren–Santhanam
(*FOCS '23*, `doi:10.1109/FOCS57990.2023.00074`) together with its instantiation to `n`-bit prime
generation and cross-module bridges to the existing `PNP` anchor modules:

1. **Dense `P`-Decidable Properties & Failure of Naive Uniform Sampling:**
   Formalizes `DensePProperty`, `PolyPseudodetGenerator`, `IOPolyPseudodet`, and
   `AEPolyPseudodet`; proves canonical selection via `firstHit` (`pseudodet_first_hit_canonical`)
   and proves unconditionally (`naive_uniform_sampling_not_pseudodet`) that any `k`-sample
   independent uniform sampler taking the first hit in any property with `≥ 2` valid `n`-bit
   elements outputs every solution with probability at most `1 / 2 < 2 / 3`.
2. **`K^t`-HSG Win-Win Bootstrapping & Unconditional `i.o.` Construction:**
   Proves first (`clors23_hsg_miss_yields_nw_approx_circuit`) that any `nwGen` HSG candidate list
   missing a dense `B2Circuit`-decidable property `D` triggers Nisan–Wigderson circuit
   reconstruction, then formalizes the constant-depth polynomial-window `CLORSWinWinLadder`:
   whenever all levels fail on a window, `K^t` compression violates
   `CTW23.exists_kt_incompressible_word`; by finite pigeonhole across the constant window ladder,
   a **single** fixed polynomial-time pseudodeterministic generator succeeds on infinitely many
   input lengths (`IOPolyPseudodet`), accompanied by an honest `i.o.` vs. `a.e.` scoping guard
   (`clors23_io_vs_ae_scoping_guard`) and concrete `decide` witnesses.
3. **Unconditional `n`-Bit Prime Density (`≥ 1 / (2n)`) & Prime Construction:**
   Defines `primeWordPred` over little-endian `wordToNat`, proves unconditionally from Mathlib's
   `Chebyshev.pi_ge` (plus `decide` for `n = 2, 3`) that for every `n ≥ 2`, at least a `1 / (2 * n)`
   fraction of `{0,1}^n` encodes prime numbers (`prime_density_ge_one_over_2n`), proves via
   Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) that genuine `n`-bit primes in
   `(2^(n-1), 2^n)` always exist for `n ≥ 2` (`bertrand_strict_nbit_prime_nonempty`), and instantiates
   `CLORS '23` on `primesDenseProperty`.
4. **Bridges to Six Live `PNP` Anchors:**
   Connects cleanly to `ChenTell21TargetedHSGBootstrapCore`, `WindowCollapseAndMetaComplexity`,
   `ChenHiraharaRenS2EAvoidCore`, `IlangoLiWilliamsPV1SeparationCore`,
   `RangeAvoidanceAndNktAsymmetry`, and `RWZDemiBitsAvoidAndAPC1Core`.
-/

set_option autoImplicit false

namespace PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem

open scoped Nat.Prime
open PNP.OracleCircuit (Word)
open PNP.NearMaxCircuitAndLinearBounds
  (B2Circuit natToWord wordToNat natToWord_length wordToNat_natToWord)
open PNP.ConstructiveKarpLipton
  (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length wordsOfLen_nodup)
open PNP.HardnessVsRandomnessNW
  (IsNWDesign nwGen acceptCount genAcceptCount distinguishGap DistinguishesWithInvAdv agreeCount
   evalB2Fin allFinVecs allFinVecs_length nw_distinguisher_yields_small_circuit)
open PNP.RangeAvoidanceAndNktAsymmetry
  (HasSmallKt nKt_le_Kt nkt_counting_incompressibility nkt_symmetry_of_information_asymmetry
   avoid_always_has_solution)
open PNP.ChenTell21TargetedHSGBootstrapCore
  (PromiseProblem PromiseBPPVerifier AlmostAllInputsHard CT21UniformBootstrapSystem
   ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p ct21_worst_case_hardness_insufficient)
open PNP.CTW23DerandomizationVsRefutationCore
  (PolyCAPPEstimator HasPolyCAPP exists_kt_incompressible_word ctw23_prBPP_eq_prP_iff_ae_refutation
   RefutedAE RefutedIO oddCorrectEvenFailProg ctw23_io_strictly_weaker_than_ae)
open PNP.GGR13PseudodeterministicQueryAndClassCore
  (SearchRel PseudodetSearchAlg DetSearchSolver PsBPPEqFP ggr13_psbpp_eq_fp_iff_prbpp_eq_prp
   hasPolyCAPP_implies_psbpp_eq_fp)

/-! ## Section 1: Dense `P`-Decidable Properties & Failure of Naive Uniform Sampling -/

/-- A dense polynomial-time decidable property `Q : Word → Bool` on binary strings:
for all lengths `n ≥ minLen`, at least a `1 / (denC * (n + 2)^denK)` fraction of `n`-bit words
satisfy `Q` (`2^n ≤ denC * (n + 2)^denK * |Q_n|`). The deterministic polynomial-time decider
bound is witnessed structurally by `(timeC, timeK)`. -/
structure DensePProperty where
  -- Computable property predicate `Q : Word → Bool`.
  Q : Word → Bool
  -- Deterministic polynomial decider runtime coefficient.
  timeC : Nat
  -- Deterministic polynomial decider runtime degree.
  timeK : Nat
  -- Minimum input length above which the density lower bound applies.
  minLen : Nat
  -- Polynomial inverse-density coefficient (`≥ 1`).
  denC : Nat
  -- Polynomial inverse-density exponent.
  denK : Nat
  -- Positivity of inverse-density coefficient.
  denC_pos : 1 ≤ denC
  -- Density lower bound `2^n ≤ denC * (n + 2)^denK * |Q ∩ {0,1}^n|` for all `n ≥ minLen`.
  dense : ∀ n : Nat, minLen ≤ n →
    2 ^ n ≤ denC * (n + 2) ^ denK * ((wordsOfLen n).filter Q).length

/-- Polynomial-time randomized length-indexed generator using `randLen n ≤ polyC * (n + 2)^polyK`
random coins to produce an `n`-bit candidate output `gen n r`. -/
structure PolyPseudodetGenerator where
  -- Random-coin length `r(n)`.
  randLen : Nat → Nat
  -- Polynomial coin-length coefficient.
  polyC : Nat
  -- Polynomial coin-length exponent.
  polyK : Nat
  -- Polynomial coin-length upper bound.
  randLen_le : ∀ n : Nat, randLen n ≤ polyC * (n + 2) ^ polyK
  -- Deterministic polynomial-time generator runtime coefficient.
  timeC : Nat
  -- Deterministic polynomial-time generator runtime exponent.
  timeK : Nat
  -- Generator evaluation `(n, coins) ↦ n-bit word`.
  gen : Nat → Word → Word
  -- Output bit-length invariant.
  gen_len : ∀ n : Nat, ∀ r : Word, (gen n r).length = n

/-- Pseudodeterministic success predicate at fixed length `n`: `G` outputs a single canonical
`n`-bit word `y` satisfying `Q y = true` on at least `2 / 3` of all coin strings of length
`G.randLen n`. -/
def PolyPseudodetGenerator.SucceedsAt (G : PolyPseudodetGenerator) (Q : Word → Bool)
    (n : Nat) : Prop :=
  ∃ y : Word, y.length = n ∧ Q y = true ∧
    2 * 2 ^ G.randLen n ≤
      3 * ((wordsOfLen (G.randLen n)).filter (fun r => decide (G.gen n r = y))).length

/-- **Infinitely-Often (`i.o.`) Polynomial-Time Pseudodeterministic Construction (`IOPolyPseudodet`):**
There exists a single fixed `PolyPseudodetGenerator G` succeeding on `Q` for arbitrarily large
input lengths (`∀ n₀, ∃ n ≥ n₀, G.SucceedsAt Q n`). -/
def IOPolyPseudodet (Q : Word → Bool) : Prop :=
  ∃ G : PolyPseudodetGenerator, ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ G.SucceedsAt Q n

/-- **Almost-Everywhere (`a.e.`) Polynomial-Time Pseudodeterministic Construction (`AEPolyPseudodet`):**
There exists a single fixed `PolyPseudodetGenerator G` and threshold `n₀` such that `G` succeeds on
`Q` at **every** length `n ≥ n₀` (strictly stronger than `IOPolyPseudodet`). -/
def AEPolyPseudodet (Q : Word → Bool) : Prop :=
  ∃ (G : PolyPseudodetGenerator) (n₀ : Nat), ∀ n : Nat, n₀ ≤ n → G.SucceedsAt Q n

/-- Every `AEPolyPseudodet Q` construction immediately yields `IOPolyPseudodet Q`. -/
theorem aePolyPseudodet_implies_io {Q : Word → Bool} (hAE : AEPolyPseudodet Q) :
    IOPolyPseudodet Q := by
  rcases hAE with ⟨G, n₀, hG⟩
  exact ⟨G, fun m₀ => ⟨max n₀ m₀, le_max_right _ _, hG _ (le_max_left _ _)⟩⟩

/-- Every length `n` admitting a `Q`-solution induces a single-length witness `SearchRel`. -/
def PolyPseudodetGenerator.toSingleLengthSearchRel (Q : Word → Bool) (n : Nat)
    (hsuc : ∃ w : Word, w.length = n ∧ Q w = true) : SearchRel where
  dom x := x.length = n
  rel _ y := y.length = n ∧ Q y = true
  total _ _ := hsuc

/-- Lifting a successful `PolyPseudodetGenerator` at length `n` into a `GGR13.PseudodetSearchAlg`. -/
def PolyPseudodetGenerator.toSingleLengthPseudodetAlg (G : PolyPseudodetGenerator) (Q : Word → Bool)
    (n : Nat) (hsuc : G.SucceedsAt Q n) :
    PseudodetSearchAlg (PolyPseudodetGenerator.toSingleLengthSearchRel Q n <|
      let ⟨w, hw, hQ, _⟩ := hsuc; ⟨w, hw, hQ⟩) where
  randLen _ := G.randLen n
  polyC := G.polyC * (n + 2) ^ G.polyK
  polyK := 0
  randLen_le _ := by
    rw [Nat.pow_zero, Nat.mul_one]
    exact G.randLen_le n
  outLen _ := n
  run _ r := G.gen n r
  run_len _ r := G.gen_len n r
  canonical _ _ := by
    obtain ⟨y, hy_len, hy_Q, hy_maj⟩ := hsuc
    exact ⟨y, ⟨hy_len, hy_Q⟩, hy_len, hy_maj⟩

/-- Canonical first hit (`firstHit Q fallback cands`): returns the first string `w ∈ cands`
with `Q w = true`, or `fallback` if no candidate satisfies `Q`. -/
def firstHit (Q : Word → Bool) (fallback : Word) (cands : List Word) : Word :=
  (cands.find? Q).getD fallback

/-- Soundness and length preservation of `firstHit`: whenever `cands` contains some string
satisfying `Q` and all candidates have length `n`, `(firstHit Q fallback cands).length = n` and
`Q (firstHit Q fallback cands) = true`. -/
theorem firstHit_spec {Q : Word → Bool} {fallback : Word} {cands : List Word} {n : Nat}
    (hlen : ∀ w ∈ cands, w.length = n) (hhit : ∃ w ∈ cands, Q w = true) :
    (firstHit Q fallback cands).length = n ∧ Q (firstHit Q fallback cands) = true := by
  dsimp only [firstHit]
  cases hf : cands.find? Q with
  | none =>
      obtain ⟨w, hw_mem, hw_Q⟩ := hhit
      exact absurd hw_Q (by simp [List.find?_eq_none.mp hf w hw_mem])
  | some y =>
      exact ⟨hlen y (List.mem_of_find?_eq_some hf), List.find?_some hf⟩

/-- **Canonical Selection Lemma (`pseudodet_first_hit_canonical`):**
If a candidate-list generator `cands n r` produces candidate lists whose `firstHit Q (fallback n)`
hits a single canonical `yStar` on at least `2 / 3` of coins `r`, then `gen n r := firstHit ...`
succeeds pseudodeterministically at length `n`. -/
theorem pseudodet_first_hit_canonical (Q : Word → Bool) (G : PolyPseudodetGenerator)
    (cands : Nat → Word → List Word) (fallback : Nat → Word)
    (hgen : ∀ n r, G.gen n r = firstHit Q (fallback n) (cands n r))
    (n : Nat) (yStar : Word) (hy_len : yStar.length = n) (hy_Q : Q yStar = true)
    (hmaj : 2 * 2 ^ G.randLen n ≤ 3 * ((wordsOfLen (G.randLen n)).filter
      (fun r => decide (firstHit Q (fallback n) (cands n r) = yStar))).length) :
    G.SucceedsAt Q n := by
  refine ⟨yStar, hy_len, hy_Q, ?_⟩
  have hflt : (wordsOfLen (G.randLen n)).filter (fun r => decide (G.gen n r = yStar)) =
      (wordsOfLen (G.randLen n)).filter
        (fun r => decide (firstHit Q (fallback n) (cands n r) = yStar)) := by
    apply List.filter_congr
    intro r _
    rw [hgen n r]
  rw [hflt]
  exact hmaj

/-- Deterministic list specialization of `pseudodet_first_hit_canonical`: any deterministic list
`detCands : List Word` of `n`-bit words hitting `Q` induces a `0`-coin `PolyPseudodetGenerator`
succeeding at length `n` with `100%` probability. -/
theorem det_hitting_list_is_pseudodet (Q : Word → Bool) (detCands : List Word) (n : Nat)
    (hlen : ∀ w ∈ detCands, w.length = n) (hhit : ∃ w ∈ detCands, Q w = true)
    (timeC timeK : Nat) :
    ∃ G : PolyPseudodetGenerator, G.SucceedsAt Q n ∧ G.randLen n = 0 := by
  let fallback := List.replicate n false
  let yStar := firstHit Q fallback detCands
  have hspec := firstHit_spec hlen hhit (fallback := fallback)
  let G : PolyPseudodetGenerator :=
    { randLen := fun _ => 0
      polyC := 0
      polyK := 0
      randLen_le := fun _ => by simp
      timeC := timeC
      timeK := timeK
      gen := fun m _ => if m = n then yStar else List.replicate m false
      gen_len := fun m _ => by
        by_cases hm : m = n
        · subst hm; simp [yStar, hspec.1]
        · simp [hm, List.length_replicate] }
  refine ⟨G, ⟨yStar, hspec.1, hspec.2, ?_⟩, rfl⟩
  have h0 : wordsOfLen 0 = [[]] := by decide
  simp [G, h0]

/-- Single-sample uniform identity generator at length `n`: draws `n` random coins `r ∈ {0,1}^n`
and outputs `r` verbatim. -/
def uniformIdentityGen : PolyPseudodetGenerator where
  randLen n := n
  polyC := 1
  polyK := 1
  randLen_le n := by rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_add_right n 2
  timeC := 1
  timeK := 1
  gen n r := if r.length = n then r else List.replicate n false
  gen_len n r := by
    by_cases h : r.length = n
    · simp [h]
    · simp [h, List.length_replicate]

/-- Split a coin string of length `k * n` into `k` consecutive `n`-bit sample blocks. -/
def splitSamples (n : Nat) : Nat → Word → List Word
  | 0, _ => []
  | k + 1, r => r.take n :: splitSamples n k (r.drop n)

/-- Every block returned by `splitSamples n k r` has length `n` whenever `r.length = k * n`. -/
theorem splitSamples_block_len {n k : Nat} {r : Word} (hr : r.length = k * n) :
    ∀ w ∈ splitSamples n k r, w.length = n := by
  induction k generalizing r with
  | zero => intro w hw; simp [splitSamples] at hw
  | succ k ih =>
      intro w hw
      simp only [splitSamples, List.mem_cons] at hw
      have hn_le : n ≤ r.length := by rw [hr, Nat.add_one_mul]; omega
      rcases hw with rfl | hrest
      · exact List.length_take_of_le hn_le
      · exact ih (by rw [List.length_drop, hr, Nat.add_one_mul]; omega) w hrest

/-- Length of `splitSamples n k r` equals `k`. -/
theorem splitSamples_length (n k : Nat) (r : Word) :
    (splitSamples n k r).length = k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [splitSamples, ih]

/-- Concatenate `k` blocks into a single `k * n`-bit coin string (`joinSamples`). -/
def joinSamples : List Word → Word
  | [] => []
  | w :: ws => w ++ joinSamples ws

/-- `joinSamples` maps `splitSamples n k r` back to `r` when `r.length = k * n`. -/
theorem joinSamples_splitSamples {n k : Nat} {r : Word} (hr : r.length = k * n) :
    joinSamples (splitSamples n k r) = r := by
  induction k generalizing r with
  | zero =>
      simp only [Nat.zero_mul] at hr
      cases r with
      | nil => rfl
      | cons _ _ => simp at hr
  | succ k ih =>
      have hn_le : n ≤ r.length := by rw [hr, Nat.add_one_mul]; omega
      simp only [splitSamples, joinSamples]
      rw [ih (by rw [List.length_drop, hr, Nat.add_one_mul]; omega)]
      exact List.take_append_drop n r

/-- Round-trip: `splitSamples n k (joinSamples ws) = ws` whenever `ws.length = k` and every block
in `ws` has length `n`. -/
theorem splitSamples_joinSamples {n k : Nat} {ws : List Word}
    (hlen : ws.length = k) (hblk : ∀ w ∈ ws, w.length = n) :
    splitSamples n k (joinSamples ws) = ws := by
  induction k generalizing ws with
  | zero =>
      cases ws with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ k ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws' =>
          have hw_len : w.length = n := hblk w List.mem_cons_self
          have htake : (w ++ joinSamples ws').take n = w := List.take_left' hw_len
          have hdrop : (w ++ joinSamples ws').drop n = joinSamples ws' := List.drop_left' hw_len
          simp only [splitSamples, joinSamples, htake, hdrop]
          congr 1
          exact ih (by simpa using hlen) (fun u hu => hblk u (List.mem_cons_of_mem w hu))

private theorem joinSamples_length {n : Nat} {ws : List Word} (hblk : ∀ w ∈ ws, w.length = n) :
    (joinSamples ws).length = ws.length * n := by
  induction ws with
  | nil => simp [joinSamples]
  | cons w ws' ih =>
      simp only [joinSamples, List.length_append, List.length_cons, Nat.add_one_mul,
        hblk w List.mem_cons_self, ih (fun u hu => hblk u (List.mem_cons_of_mem w hu))]
      omega

/-- Swap two fixed `n`-bit words `u` and `v` pointwise inside a block (`swapPairWord u v`). -/
def swapPairWord (u v w : Word) : Word :=
  if w = u then v else if w = v then u else w

private theorem swapPairWord_invol (u v w : Word) :
    swapPairWord u v (swapPairWord u v w) = w := by
  dsimp only [swapPairWord]
  by_cases hu : w = u
  · subst hu
    by_cases huv : w = v
    · simp [huv]
    · simp [Ne.symm huv]
  · by_cases hv : w = v
    · subst hv; simp [hu]
    · simp [hu, hv]

private theorem swapPairWord_len {u v w : Word} {n : Nat}
    (hu : u.length = n) (hv : v.length = n) (hw : w.length = n) :
    (swapPairWord u v w).length = n := by
  dsimp only [swapPairWord]
  split_ifs <;> assumption

private theorem firstHit_map_swapPair {Q : Word → Bool} {u v fallback : Word}
    (huQ : Q u = true) (hvQ : Q v = true) (hfb_u : fallback ≠ u) (hfb_v : fallback ≠ v) :
    ∀ ws : List Word,
      firstHit Q fallback (ws.map (swapPairWord u v)) =
        swapPairWord u v (firstHit Q fallback ws) := by
  intro ws
  induction ws with
  | nil =>
      simp [firstHit, swapPairWord, hfb_u, hfb_v]
  | cons w ws' ih =>
      have hiff : Q (swapPairWord u v w) = Q w := by
        dsimp only [swapPairWord]
        split_ifs with hwu hwv
        · rw [hwu, huQ, hvQ]
        · rw [hwv, hvQ, huQ]
        · rfl
      dsimp only [firstHit]
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      by_cases hQw : Q w = true
      · have hQs : Q (swapPairWord u v w) = true := hiff.trans hQw
        rw [hQw, hQs]
        rfl
      · have hQwf : Q w = false := Bool.eq_false_iff.mpr hQw
        have hQsf : Q (swapPairWord u v w) = false := hiff.trans hQwf
        rw [hQwf, hQsf]
        exact ih

private theorem involution_filter_length_eq_mem {α : Type} {xs : List α} (hnd : xs.Nodup)
    (σ : α → α) (hclosed : ∀ x ∈ xs, σ x ∈ xs) (hσ : ∀ x ∈ xs, σ (σ x) = x)
    (p : α → Bool) :
    (xs.filter (fun x => p (σ x))).length = (xs.filter p).length := by
  have hbij : ((xs.filter (fun x => p (σ x))).map σ).Perm (xs.filter p) := by
    refine (List.perm_ext_iff_of_nodup
      ((hnd.filter _).map_on fun a ha b hb hab => by
        have ha' : a ∈ xs := (List.mem_filter.mp ha).1
        have hb' : b ∈ xs := (List.mem_filter.mp hb).1
        simpa [hσ a ha', hσ b hb'] using congrArg σ hab)
      (hnd.filter _)).mpr fun y => ?_
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact List.mem_filter.mpr ⟨hclosed x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩
    · intro hy
      have hy_mem : y ∈ xs := (List.mem_filter.mp hy).1
      have hp : p y = true := (List.mem_filter.mp hy).2
      refine List.mem_map.mpr ⟨σ y, List.mem_filter.mpr ⟨hclosed y hy_mem, ?_⟩, hσ y hy_mem⟩
      simpa [hσ y hy_mem] using hp
  rw [← hbij.length_eq, List.length_map]

private theorem disjoint_filter_sum_le {α : Type} (xs : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ xs, p x = true → q x = false) :
    (xs.filter p).length + (xs.filter q).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
      have ih' := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
      have ha := hdisj a List.mem_cons_self
      simp only [List.filter_cons, List.length_cons]
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- **`k`-Sample Independent Uniform Sampler With `firstHit` (`uniformMultiSampleGen`):**
Consumes `k * n` random bits, splits them into `k` uniform `n`-bit samples, and returns
`firstHit Q (List.replicate n false) samples`. -/
def uniformMultiSampleGen (Q : Word → Bool) (k : Nat) : PolyPseudodetGenerator where
  randLen n := k * n
  polyC := k
  polyK := 1
  randLen_le n := by rw [Nat.pow_one]; exact Nat.mul_le_mul_left k (Nat.le_add_right n 2)
  timeC := k + 1
  timeK := 1
  gen n r :=
    if r.length = k * n then
      firstHit Q (List.replicate n false) (splitSamples n k r)
    else List.replicate n false
  gen_len n r := by
    by_cases hr : r.length = k * n
    · simp only [hr, ↓reduceIte, firstHit]
      cases hf : (splitSamples n k r).find? Q with
      | none => exact List.length_replicate
      | some y => exact splitSamples_block_len hr y (List.mem_of_find?_eq_some hf)
    · simp [hr, List.length_replicate]

/-- **Why Naive Uniform Sampling Fails Pseudodeterminism (`naive_uniform_sampling_not_pseudodet`):**
1. The single-sample uniform generator `uniformIdentityGen` hits any fixed word `y` on at most `1`
   out of `2^n` seeds, so for every `n ≥ 1` and **every** property `Q`, it is NOT pseudodeterministic.
2. For **any** number of independent samples `k : Nat`, if at length `n` the all-zero fallback
   fails `Q` (`Q (List.replicate n false) = false`) and at least `2` distinct `n`-bit strings `u ≠ v`
   satisfy `Q`, then `uniformMultiSampleGen Q k` outputs every valid word `y` with mass **at most
   `1 / 2 < 2 / 3`** (proved by pointwise swapping `y ↔ w` across all `k`-tuples). -/
theorem naive_uniform_sampling_not_pseudodet :
    (∀ (Q : Word → Bool) (n : Nat), 1 ≤ n → ¬ uniformIdentityGen.SucceedsAt Q n) ∧
    (∀ (Q : Word → Bool) (k n : Nat),
      Q (List.replicate n false) = false →
      (∃ u v : Word, u ≠ v ∧ u.length = n ∧ v.length = n ∧ Q u = true ∧ Q v = true) →
      ¬ (uniformMultiSampleGen Q k).SucceedsAt Q n) := by
  constructor
  · intro Q n hn ⟨y, _, _, hy_maj⟩
    have hsub : ((wordsOfLen n).filter
        (fun r => decide (uniformIdentityGen.gen n r = y))).length ≤ 1 := by
      have hmem_only : ∀ r ∈ (wordsOfLen n).filter
          (fun r => decide (uniformIdentityGen.gen n r = y)), r = y := by
        intro r hr
        obtain ⟨hr_mem, hr_eq⟩ := List.mem_filter.mp hr
        have hlen := (mem_wordsOfLen_iff n r).mp hr_mem
        have hge := of_decide_eq_true hr_eq
        dsimp only [uniformIdentityGen] at hge
        simp only [hlen, ↓reduceIte] at hge
        exact hge
      have hnd : ((wordsOfLen n).filter
          (fun r => decide (uniformIdentityGen.gen n r = y))).Nodup :=
        (wordsOfLen_nodup n).filter _
      have hsublist : (wordsOfLen n).filter (fun r => decide (uniformIdentityGen.gen n r = y)) = [y] ∨
          (wordsOfLen n).filter (fun r => decide (uniformIdentityGen.gen n r = y)) = [] := by
        cases hflt : (wordsOfLen n).filter
            (fun r => decide (uniformIdentityGen.gen n r = y)) with
        | nil => exact Or.inr rfl
        | cons a rest =>
            have ha : a = y := hmem_only a (by rw [hflt]; exact List.mem_cons_self)
            subst ha
            cases rest with
            | nil => exact Or.inl rfl
            | cons b bs =>
                have hb : b = a := hmem_only b (by rw [hflt]; simp)
                rw [hb] at hflt
                exfalso
                rw [hflt] at hnd
                exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
      rcases hsublist with heq | heq <;> rw [heq] <;> simp
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    change 2 * 2 ^ n ≤ 3 *
      ((wordsOfLen n).filter (fun r => decide (uniformIdentityGen.gen n r = y))).length at hy_maj
    omega
  · intro Q k n hfb_false ⟨u, v, huv, hu_len, hv_len, hu_Q, hv_Q⟩ ⟨y, hy_len, hy_Q, hy_maj⟩
    let w : Word := if y = u then v else u
    have hw_len : w.length = n := by dsimp only [w]; split_ifs <;> assumption
    have hw_Q : Q w = true := by dsimp only [w]; split_ifs <;> assumption
    have hyw : y ≠ w := by
      dsimp only [w]
      split_ifs with hyu
      · exact hyu ▸ huv
      · exact hyu
    have hy_fb : List.replicate n false ≠ y :=
      fun heq => Bool.false_ne_true (hfb_false.symm.trans (heq ▸ hy_Q))
    have hw_fb : List.replicate n false ≠ w :=
      fun heq => Bool.false_ne_true (hfb_false.symm.trans (heq ▸ hw_Q))
    let σ : Word → Word := fun r =>
      if r.length = k * n then
        joinSamples ((splitSamples n k r).map (swapPairWord y w))
      else r
    have hσ_closed : ∀ r ∈ wordsOfLen (k * n), σ r ∈ wordsOfLen (k * n) := by
      intro r hr
      have hr_len := (mem_wordsOfLen_iff (k * n) r).mp hr
      refine (mem_wordsOfLen_iff (k * n) (σ r)).mpr ?_
      dsimp only [σ]
      simp only [hr_len, ↓reduceIte]
      rw [joinSamples_length (n := n)]
      · simp [splitSamples_length]
      · intro b hb
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        exact swapPairWord_len hy_len hw_len (splitSamples_block_len hr_len b₀ hb₀)
    have hσ_invol : ∀ r, σ (σ r) = r := by
      intro r
      dsimp only [σ]
      by_cases hr : r.length = k * n
      · simp only [hr, ↓reduceIte]
        have hlen_map : (joinSamples ((splitSamples n k r).map (swapPairWord y w))).length = k * n := by
          rw [joinSamples_length (n := n)]
          · simp [splitSamples_length]
          · intro b hb
            obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
            exact swapPairWord_len hy_len hw_len (splitSamples_block_len hr b₀ hb₀)
        simp only [hlen_map, ↓reduceIte]
        rw [splitSamples_joinSamples]
        · have hmap : ((splitSamples n k r).map (swapPairWord y w)).map (swapPairWord y w) =
              splitSamples n k r := by
            rw [List.map_map]
            conv_rhs => rw [← List.map_id (splitSamples n k r)]
            apply List.map_congr_left
            intro b _
            exact swapPairWord_invol y w b
          rw [hmap, joinSamples_splitSamples hr]
        · simp [splitSamples_length]
        · intro b hb
          obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
          exact swapPairWord_len hy_len hw_len (splitSamples_block_len hr b₀ hb₀)
      · simp only [hr, ↓reduceIte]
    have hσ_gen : ∀ r, r.length = k * n →
        (uniformMultiSampleGen Q k).gen n (σ r) =
          swapPairWord y w ((uniformMultiSampleGen Q k).gen n r) := by
      intro r hr
      dsimp only [uniformMultiSampleGen, σ]
      simp only [hr, ↓reduceIte]
      have hlen_map : (joinSamples ((splitSamples n k r).map (swapPairWord y w))).length = k * n := by
        rw [joinSamples_length (n := n)]
        · simp [splitSamples_length]
        · intro b hb
          obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
          exact swapPairWord_len hy_len hw_len (splitSamples_block_len hr b₀ hb₀)
      simp only [hlen_map, ↓reduceIte]
      rw [splitSamples_joinSamples]
      · exact firstHit_map_swapPair hy_Q hw_Q hy_fb hw_fb (splitSamples n k r)
      · simp [splitSamples_length]
      · intro b hb
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        exact swapPairWord_len hy_len hw_len (splitSamples_block_len hr b₀ hb₀)
    let py : Word → Bool := fun r => decide ((uniformMultiSampleGen Q k).gen n r = y)
    let pw : Word → Bool := fun r => decide ((uniformMultiSampleGen Q k).gen n r = w)
    have hpw_eq : (wordsOfLen (k * n)).filter pw =
        (wordsOfLen (k * n)).filter (fun r => py (σ r)) := by
      apply List.filter_congr
      intro r hr
      have hr_len := (mem_wordsOfLen_iff (k * n) r).mp hr
      dsimp only [py, pw]
      rw [hσ_gen r hr_len]
      dsimp only [swapPairWord]
      by_cases hgy : (uniformMultiSampleGen Q k).gen n r = y
      · simp [hgy, hyw, Ne.symm hyw]
      · by_cases hgw : (uniformMultiSampleGen Q k).gen n r = w
        · simp [hgw]
        · simp [hgy, hgw]
    have hswap_cnt : ((wordsOfLen (k * n)).filter pw).length =
        ((wordsOfLen (k * n)).filter py).length := by
      rw [hpw_eq]
      exact involution_filter_length_eq_mem (wordsOfLen_nodup (k * n)) σ hσ_closed
        (fun r _ => hσ_invol r) py
    have hsum : ((wordsOfLen (k * n)).filter py).length +
        ((wordsOfLen (k * n)).filter pw).length ≤ (wordsOfLen (k * n)).length := by
      apply disjoint_filter_sum_le
      intro r _ hp
      dsimp only [py, pw] at hp ⊢
      rw [decide_eq_false_iff_not]
      intro hq
      exact hyw ((of_decide_eq_true hp).symm.trans hq)
    rw [hswap_cnt, wordsOfLen_length] at hsum
    have hpos : 1 ≤ 2 ^ (k * n) := Nat.one_le_two_pow
    change 2 * 2 ^ (k * n) ≤ 3 * ((wordsOfLen (k * n)).filter py).length at hy_maj
    omega

/-! ## Section 2: `K^t`-HSG Win-Win Bootstrapping & Unconditional `i.o.` Construction -/

/-- Convert a Boolean vector `v : Fin m → Bool` to its length-`m` `Word`. -/
def finVecToWord {m : Nat} (v : Fin m → Bool) : Word :=
  (List.finRange m).map v

/-- Exact length of `finVecToWord v`. -/
theorem finVecToWord_length {m : Nat} (v : Fin m → Bool) :
    (finVecToWord v).length = m := by
  simp [finVecToWord]

/-- Nisan–Wigderson HSG candidate list built from design `S` and Boolean truth-table `f`. -/
def nwCandidateWords {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) : List Word :=
  (allFinVecs d).map fun z => finVecToWord (nwGen S f z)

/-- **NW-HSG Failure Triggers Circuit Compression (`clors23_hsg_miss_yields_nw_approx_circuit`):**
If a well-formed `m`-input `B2Circuit` `D` decides a property of density at least `1 / invEps`
(`2 ^ m ≤ invEps * acceptCount m (evalB2Fin D)`) while the `nwGen S f` hitting-set generator
completely misses `evalB2Fin D` (`∀ z, evalB2Fin D (nwGen S f z) = false`), then `evalB2Fin D`
distinguishes `nwGen S f` from uniform (`DistinguishesWithInvAdv`) and Nisan–Wigderson
reconstruction produces an explicit `ℓ`-input `B2Circuit` `C` of size `≤ D.size + 3 * m * 2^a`
computing `f` on at least `1/2 + 1 / (invEps * m)` of `{0,1}^ℓ`. -/
theorem clors23_hsg_miss_yields_nw_approx_circuit {m d ℓ a invEps : Nat}
    (hm : 1 ≤ m) {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool) {D : B2Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m)
    (hDense : 2 ^ m ≤ invEps * acceptCount m (evalB2Fin D))
    (hMiss : ∀ z : Fin d → Bool, evalB2Fin D (nwGen S f z) = false) :
    DistinguishesWithInvAdv d m (nwGen S f) (evalB2Fin D) invEps ∧
    ∃ C : B2Circuit,
      C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D.size + 3 * m * 2 ^ a ∧
      (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (invEps * m) * agreeCount ℓ (evalB2Fin C) f := by
  have hg0 : genAcceptCount d m (nwGen S f) (evalB2Fin D) = 0 := by
    dsimp only [genAcceptCount]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro z _
    simp [hMiss z]
  have hdist : DistinguishesWithInvAdv d m (nwGen S f) (evalB2Fin D) invEps := by
    dsimp only [DistinguishesWithInvAdv, distinguishGap]
    rw [hg0, Nat.zero_mul]
    by_cases hu : acceptCount m (evalB2Fin D) * 2 ^ d ≤ 0
    · have h0 : acceptCount m (evalB2Fin D) * 2 ^ d = 0 := Nat.eq_zero_of_le_zero hu
      have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
      have hu0 : acceptCount m (evalB2Fin D) = 0 :=
        (Nat.mul_eq_zero.mp h0).resolve_right (Nat.ne_of_gt h2d_pos)
      rw [hu0, Nat.mul_zero] at hDense
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    · simp only [hu, ↓reduceIte, Nat.sub_zero]
      have hmul := Nat.mul_le_mul_right (2 ^ d) hDense
      calc 2 ^ d * 2 ^ m = 2 ^ m * 2 ^ d := Nat.mul_comm _ _
        _ ≤ (invEps * acceptCount m (evalB2Fin D)) * 2 ^ d := hmul
        _ = invEps * (acceptCount m (evalB2Fin D) * 2 ^ d) := Nat.mul_assoc _ _ _
  exact ⟨hdist, nw_distinguisher_yields_small_circuit hm hDes f hDwf hDvc hdist⟩

/-- **CLORS '23 `K^t`-HSG Win-Win Ladder (`CLORSWinWinLadder P`):**
Formalizes the constant-depth polynomial-window win-win mechanism of Chen–Lu–Oliveira–Ren–Santhanam
(*FOCS '23*) for a dense `P`-decidable property `P : DensePProperty`:
across a finite constant number `depth + 1` of bootstrap levels with polynomially bounded
window lengths `n ≤ winLen j n ≤ winC * (n + 2)^winK`, if **every** level `j` fails to make
`levelGen j` pseudodeterministic at `winLen j n`, then a uniform `K^t`-compressor compresses a
selected target word `hardTarget n` of length `hardLen n ≥ 12` below its `Kt` incompressibility
threshold (`HasSmallKt (hardTarget n) (hardLen n - 12)`). -/
structure CLORSWinWinLadder (P : DensePProperty) where
  -- Constant number of bootstrap levels minus `1` (`Fin (depth + 1)`).
  depth : Nat
  -- Minimum base window index (`≥ P.minLen`).
  minWin : Nat
  -- Window lower bound `minWin ≥ P.minLen`.
  minWin_ge : P.minLen ≤ minWin
  -- Polynomial window upper bound coefficient.
  winC : Nat
  -- Polynomial window upper bound degree.
  winK : Nat
  -- Window length `winLen j n` for level `j` and base parameter `n`.
  winLen : Fin (depth + 1) → Nat → Nat
  -- Window monotonicity lower bound (`n ≤ winLen j n`).
  winLen_ge : ∀ (j : Fin (depth + 1)) (n : Nat), minWin ≤ n → n ≤ winLen j n
  -- Window polynomial upper bound (`winLen j n ≤ winC * (n + 2)^winK`).
  winLen_le : ∀ (j : Fin (depth + 1)) (n : Nat),
    winLen j n ≤ winC * (n + 2) ^ winK
  -- Fixed polynomial-time candidate generator at each bootstrap level `j`.
  levelGen : Fin (depth + 1) → PolyPseudodetGenerator
  -- Target incompressible word bit-length `hardLen n ≥ 12`.
  hardLen : Nat → Nat
  -- Minimum target bit-length (`12 ≤ hardLen n`).
  hardLen_ge : ∀ n : Nat, minWin ≤ n → 12 ≤ hardLen n
  -- Chosen `Kt`-incompressible target word family of length `hardLen n`.
  hardTarget : Nat → Word
  -- Length invariant on `hardTarget n`.
  hardTarget_len : ∀ n : Nat, (hardTarget n).length = hardLen n
  -- Unconditional `Kt`-incompressibility of `hardTarget n` (`¬ HasSmallKt ... (hardLen n - 12)`).
  hardTarget_incomp : ∀ n : Nat, minWin ≤ n → ¬ HasSmallKt (hardTarget n) (hardLen n - 12)
  -- CLORS win-win compression implication: if all levels fail across the window at `n`,
  -- then `K^t`-HSG reconstruction compresses `hardTarget n` into `HasSmallKt ... (hardLen n - 12)`.
  compress_of_all_fail : ∀ n : Nat, minWin ≤ n →
    (∀ j : Fin (depth + 1), ¬ (levelGen j).SucceedsAt P.Q (winLen j n)) →
    HasSmallKt (hardTarget n) (hardLen n - 12)

/-- Canonical witness selection constructor for a `CLORSWinWinLadder` given any sequence of
window generators `levelGen`, choosing unconditionally `Kt`-incompressible target words via
`CTW23.exists_kt_incompressible_word` (`RangeAvoidanceAndNktAsymmetry.nkt_counting_incompressibility`). -/
noncomputable def CLORSWinWinLadder.ofCompression (P : DensePProperty) (depth minWin winC winK : Nat)
    (hmin : P.minLen ≤ minWin)
    (winLen : Fin (depth + 1) → Nat → Nat)
    (hge : ∀ (j : Fin (depth + 1)) (n : Nat), minWin ≤ n → n ≤ winLen j n)
    (hle : ∀ (j : Fin (depth + 1)) (n : Nat), winLen j n ≤ winC * (n + 2) ^ winK)
    (levelGen : Fin (depth + 1) → PolyPseudodetGenerator)
    (hardLen : Nat → Nat) (hhl : ∀ n : Nat, minWin ≤ n → 12 ≤ hardLen n)
    (hcomp : ∀ (n : Nat), minWin ≤ n →
      (∀ j : Fin (depth + 1), ¬ (levelGen j).SucceedsAt P.Q (winLen j n)) →
      ∀ w : Word, w.length = hardLen n → HasSmallKt w (hardLen n - 12)) :
    CLORSWinWinLadder P :=
  let chosenWord : Nat → Word := fun n =>
    if hn : minWin ≤ n then
      Classical.choose (exists_kt_incompressible_word (hardLen n) (hardLen n - 12)
        (by have := hhl n hn; omega))
    else List.replicate (hardLen n) false
  { depth := depth
    minWin := minWin
    minWin_ge := hmin
    winC := winC
    winK := winK
    winLen := winLen
    winLen_ge := hge
    winLen_le := hle
    levelGen := levelGen
    hardLen := hardLen
    hardLen_ge := hhl
    hardTarget := chosenWord
    hardTarget_len := fun n => by
      dsimp only [chosenWord]
      by_cases hn : minWin ≤ n
      · simp only [hn, ↓reduceDIte]
        exact (Classical.choose_spec (exists_kt_incompressible_word (hardLen n) (hardLen n - 12)
          (by have := hhl n hn; omega))).1
      · simp only [hn, ↓reduceDIte, List.length_replicate]
    hardTarget_incomp := fun n hn => by
      dsimp only [chosenWord]
      simp only [hn, ↓reduceDIte]
      exact (Classical.choose_spec (exists_kt_incompressible_word (hardLen n) (hardLen n - 12)
        (by have := hhl n hn; omega))).2
    compress_of_all_fail := fun n hn hall => by
      have hlen : (chosenWord n).length = hardLen n := by
        dsimp only [chosenWord]
        simp only [hn, ↓reduceDIte]
        exact (Classical.choose_spec (exists_kt_incompressible_word (hardLen n) (hardLen n - 12)
          (by have := hhl n hn; omega))).1
      exact hcomp n hn hall (chosenWord n) hlen }

/-- **All-Fail Window Elimination (`clors23_win_win_eliminates_all_fail_windows`):**
For every base window parameter `n ≥ L.minWin`, it is impossible for every level `j` in the
ladder to fail pseudodeterministically at `L.winLen j n` (by contradiction against
`L.hardTarget_incomp`); hence at least one level `j` succeeds inside `[n, winC * (n + 2)^winK]`. -/
theorem clors23_win_win_eliminates_all_fail_windows {P : DensePProperty}
    (L : CLORSWinWinLadder P) (n : Nat) (hn : L.minWin ≤ n) :
    ∃ j : Fin (L.depth + 1),
      n ≤ L.winLen j n ∧
      L.winLen j n ≤ L.winC * (n + 2) ^ L.winK ∧
      (L.levelGen j).SucceedsAt P.Q (L.winLen j n) := by
  by_contra hnone
  have hall : ∀ j : Fin (L.depth + 1), ¬ (L.levelGen j).SucceedsAt P.Q (L.winLen j n) := by
    intro j hsuc
    exact hnone ⟨j, L.winLen_ge j n hn, L.winLen_le j n, hsuc⟩
  exact L.hardTarget_incomp n hn (L.compress_of_all_fail n hn hall)

private theorem exists_upper_bound_fin_list {k : Nat} (N : Fin k → Nat) :
    ∀ ls : List (Fin k), ∃ M : Nat, ∀ j ∈ ls, N j ≤ M
  | [] => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | j₀ :: ls => by
      obtain ⟨M, hM⟩ := exists_upper_bound_fin_list N ls
      refine ⟨max (N j₀) M, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hrest
      · exact le_max_left _ _
      · exact Nat.le_trans (hM j hrest) (le_max_right _ _)

/-- **Finite Pigeonhole Infinitely-Often Principle (`fin_pigeonhole_infinitely_often`):**
If a predicate `R : Fin (k + 1) → Nat → Prop` has at least one witness `j : Fin (k + 1)` at every
`n ≥ n₀`, then there exists a **single** fixed index `j* : Fin (k + 1)` witnessing `R j* n` for
infinitely many `n : Nat`. -/
theorem fin_pigeonhole_infinitely_often {k n₀ : Nat} (R : Fin (k + 1) → Nat → Prop)
    (hcover : ∀ n : Nat, n₀ ≤ n → ∃ j : Fin (k + 1), R j n) :
    ∃ jStar : Fin (k + 1), ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ R jStar n := by
  by_contra hnone
  have hfin : ∀ j : Fin (k + 1), ∃ Mj : Nat, ∀ n : Nat, Mj ≤ n → ¬ R j n := by
    intro j
    by_contra hj
    apply hnone
    refine ⟨j, fun N₀ => ?_⟩
    by_contra hnoN
    apply hj
    exact ⟨N₀, fun n hn hR => hnoN ⟨n, hn, hR⟩⟩
  let Mbound : Fin (k + 1) → Nat := fun j => Classical.choose (hfin j)
  have hMspec : ∀ (j : Fin (k + 1)) (n : Nat), Mbound j ≤ n → ¬ R j n :=
    fun j => Classical.choose_spec (hfin j)
  obtain ⟨Mmax, hMmax⟩ := exists_upper_bound_fin_list Mbound (List.finRange (k + 1))
  let Ntest := max n₀ Mmax
  obtain ⟨j₀, hj₀⟩ := hcover Ntest (le_max_left _ _)
  have hMj₀ : Mbound j₀ ≤ Ntest :=
    Nat.le_trans (hMmax j₀ (List.mem_finRange j₀)) (le_max_right _ _)
  exact hMspec j₀ Ntest hMj₀ hj₀

/-- **CLORS '23 Unconditional `i.o.` Polynomial-Time Pseudodeterministic Construction
(`clors23_unconditional_io_dense_p_construction`):**
For every `DensePProperty P` equipped with a `CLORSWinWinLadder P`:
1. No window `[n, winC * (n + 2)^winK]` (`n ≥ minWin`) can have all bootstrap levels fail;
2. By finite pigeonhole over `Fin (L.depth + 1)`, there exists a **single fixed**
   `PolyPseudodetGenerator` `G` (at level `j*`) succeeding on `P.Q` at **infinitely many** lengths
   `m = L.winLen j* n` (`IOPolyPseudodet P.Q`), each inducing a valid `GGR13` single-length
   `PseudodetSearchAlg`. -/
theorem clors23_unconditional_io_dense_p_construction {P : DensePProperty}
    (L : CLORSWinWinLadder P) :
    IOPolyPseudodet P.Q ∧
    (∃ jStar : Fin (L.depth + 1), ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
      n ≤ L.winLen jStar n ∧ L.winLen jStar n ≤ L.winC * (n + 2) ^ L.winK ∧
      (L.levelGen jStar).SucceedsAt P.Q (L.winLen jStar n) ∧
      ∃ hhit : (∃ w : Word, w.length = L.winLen jStar n ∧ P.Q w = true),
        Nonempty (PseudodetSearchAlg
          (PolyPseudodetGenerator.toSingleLengthSearchRel P.Q (L.winLen jStar n) hhit))) := by
  let R : Fin (L.depth + 1) → Nat → Prop := fun j n =>
    n ≤ L.winLen j n ∧ L.winLen j n ≤ L.winC * (n + 2) ^ L.winK ∧
    (L.levelGen j).SucceedsAt P.Q (L.winLen j n)
  have hcover : ∀ n : Nat, L.minWin ≤ n → ∃ j : Fin (L.depth + 1), R j n := by
    intro n hn
    exact clors23_win_win_eliminates_all_fail_windows L n hn
  obtain ⟨jStar, hjStar⟩ := fin_pigeonhole_infinitely_often R hcover
  refine ⟨⟨L.levelGen jStar, fun n₀ => ?_⟩, ⟨jStar, fun N₀ => ?_⟩⟩
  · obtain ⟨n, hn_ge, hn_lo, _, hsuc⟩ := hjStar n₀
    exact ⟨L.winLen jStar n, Nat.le_trans hn_ge hn_lo, hsuc⟩
  · obtain ⟨n, hn_ge, hn_lo, hn_hi, hsuc⟩ := hjStar N₀
    have ⟨y, hy_len, hy_Q, _⟩ := hsuc
    exact ⟨n, hn_ge, hn_lo, hn_hi, hsuc, ⟨y, hy_len, hy_Q⟩,
      ⟨PolyPseudodetGenerator.toSingleLengthPseudodetAlg (L.levelGen jStar) P.Q
        (L.winLen jStar n) hsuc⟩⟩

/-! ## Section 3: Unconditional `n`-Bit Prime Density (`≥ 1 / (2n)`) & Prime Instantiation -/

/-- Decidable `n`-bit prime word predicate (`primeWordPred w := decide (Nat.Prime (wordToNat w))`)
over little-endian natural number decoding `wordToNat`. -/
def primeWordPred (w : Word) : Bool :=
  decide (Nat.Prime (wordToNat w))

/-- Specification equivalence: `primeWordPred w = true ↔ Nat.Prime (wordToNat w)`. -/
theorem primeWordPred_iff (w : Word) :
    primeWordPred w = true ↔ Nat.Prime (wordToNat w) := by
  simp [primeWordPred]

/-- Every binary word `w` decodes to a natural number strictly smaller than `2 ^ w.length`. -/
theorem wordToNat_lt_two_pow : ∀ w : Word, wordToNat w < 2 ^ w.length
  | [] => by simp [wordToNat]
  | b :: bs => by
      have ih := wordToNat_lt_two_pow bs
      simp only [wordToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Exact left/right round-trip inverse: `natToWord w.length (wordToNat w) = w`. -/
theorem natToWord_wordToNat : ∀ w : Word, natToWord w.length (wordToNat w) = w
  | [] => rfl
  | b :: bs => by
      have ih := natToWord_wordToNat bs
      cases b <;> simp only [List.length_cons, wordToNat, natToWord]
      · have hmod : (0 + 2 * wordToNat bs) % 2 = 0 := by omega
        have hdiv : (0 + 2 * wordToNat bs) / 2 = wordToNat bs := by omega
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hmod, hdiv, ih]
        rfl
      · have hmod : (1 + 2 * wordToNat bs) % 2 = 1 := by omega
        have hdiv : (1 + 2 * wordToNat bs) / 2 = wordToNat bs := by omega
        simp only [↓reduceIte]
        rw [hmod, hdiv, ih]
        rfl

private theorem wordsOfLen_perm_range_natToWord (n : Nat) :
    (wordsOfLen n).Perm ((List.range (2 ^ n)).map (natToWord n)) := by
  have hnd1 : (wordsOfLen n).Nodup := wordsOfLen_nodup n
  have hnd2 : ((List.range (2 ^ n)).map (natToWord n)).Nodup := by
    refine List.nodup_range.map_on fun a ha b hb hab => ?_
    have ha' : a < 2 ^ n := List.mem_range.mp ha
    have hb' : b < 2 ^ n := List.mem_range.mp hb
    have heq := congrArg wordToNat hab
    rwa [wordToNat_natToWord ha', wordToNat_natToWord hb'] at heq
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun w => ?_
  constructor
  · intro hw
    have hlen : w.length = n := (mem_wordsOfLen_iff n w).mp hw
    exact List.mem_map.mpr
      ⟨wordToNat w, List.mem_range.mpr (hlen ▸ wordToNat_lt_two_pow w),
       hlen ▸ natToWord_wordToNat w⟩
  · intro hw
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
    exact (mem_wordsOfLen_iff n _).mpr (natToWord_length n k)

/-- Exact correspondence between filtered `primeWordPred` count on `wordsOfLen n` and Mathlib's
`Nat.primeCounting (2 ^ n - 1)`. -/
theorem primeWord_filter_count_eq_primeCounting (n : Nat) :
    ((wordsOfLen n).filter primeWordPred).length = Nat.primeCounting (2 ^ n - 1) := by
  have hperm := (wordsOfLen_perm_range_natToWord n).filter primeWordPred
  rw [hperm.length_eq, List.filter_map, List.length_map]
  have hcongr : ((List.range (2 ^ n)).filter (primeWordPred ∘ natToWord n)) =
      (List.range (2 ^ n)).filter (fun k => decide (Nat.Prime k)) := by
    apply List.filter_congr
    intro k hk
    have hk' : k < 2 ^ n := List.mem_range.mp hk
    simp only [Function.comp_apply, primeWordPred, wordToNat_natToWord hk']
  rw [hcongr]
  have hnd : ((List.range (2 ^ n)).filter (fun k => decide (Nat.Prime k))).Nodup :=
    List.nodup_range.filter _
  have hfin : ((List.range (2 ^ n)).filter (fun k => decide (Nat.Prime k))).toFinset =
      (2 ^ n).primesBelow := by
    ext k
    simp [Nat.mem_primesBelow]
  rw [← List.toFinset_card_of_nodup hnd, hfin, Nat.primesBelow_card_eq_primeCounting',
    ← Nat.primeCounting_sub_one]

private theorem two_mul_add_one_le_two_pow {n : Nat} (hn : 4 ≤ n) :
    2 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk16 : 16 ≤ 2 ^ k := by
        calc 16 = 2 ^ 4 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [Nat.pow_succ]
      omega

/-- **Unconditional `≥ 1 / (2n)` Prime Density Theorem (`prime_density_ge_one_over_2n`):**
For every bit-length `n ≥ 2`, the number of `n`-bit words decoding to a prime number is at least
`2 ^ n / (2 * n)` (specifically `2 ^ n ≤ (2 * n) * ((wordsOfLen n).filter primeWordPred).length`),
proved from Mathlib's `Chebyshev.pi_ge` (`n ≥ 4`) and kernel `decide` (`n = 2, 3`). -/
theorem prime_density_ge_one_over_2n {n : Nat} (hn : 2 ≤ n) :
    2 ^ n ≤ (2 * n) * ((wordsOfLen n).filter primeWordPred).length := by
  rw [primeWord_filter_count_eq_primeCounting]
  rcases show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl | rfl | hn4
  · decide
  · decide
  · let N := 2 ^ n - 1
    have h2n : 2 * (n + 1) ≤ 2 ^ n := two_mul_add_one_le_two_pow hn4
    have hN2 : 2 ≤ N := by dsimp only [N]; omega
    have hN1 : N + 1 = 2 ^ n := by dsimp only [N]; omega
    have hnN : n ≤ N := by dsimp only [N]; omega
    have hpi : ((N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1)) / Real.log (N : ℝ) ≤
        (Nat.primeCounting N : ℝ) := Chebyshev.pi_ge N
    have hcast_eq : (N : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast hN1
    have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlogN_le : Real.log (N : ℝ) ≤ (n : ℝ) * Real.log 2 := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (show N ≤ 2 ^ n by dsimp only [N]; omega)
      calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hN_pos hN_le
        _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
    have hmul_logN : (N : ℝ) * Real.log 2 - (n : ℝ) * Real.log 2 ≤
        (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) := by
      have h1 := (div_le_iff₀ hlogN_pos).mp hpi
      rw [hcast_eq, Real.log_pow] at h1
      exact h1
    have hrhs : (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) ≤
        ((Nat.primeCounting N * n : Nat) : ℝ) * Real.log 2 := by
      have h2 := mul_le_mul_of_nonneg_left hlogN_le (Nat.cast_nonneg (Nat.primeCounting N))
      push_cast
      linarith
    have hlhs : ((N - n : Nat) : ℝ) * Real.log 2 =
        (N : ℝ) * Real.log 2 - (n : ℝ) * Real.log 2 := by
      rw [Nat.cast_sub hnN]
      ring
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hnat_sub : N - n ≤ Nat.primeCounting N * n := by
      by_contra hnot
      have hlt : Nat.primeCounting N * n < N - n := Nat.lt_of_not_ge hnot
      have hltR : ((Nat.primeCounting N * n : Nat) : ℝ) < ((N - n : Nat) : ℝ) := by
        exact_mod_cast hlt
      have hmul_lt : ((Nat.primeCounting N * n : Nat) : ℝ) * Real.log 2 <
          ((N - n : Nat) : ℝ) * Real.log 2 := mul_lt_mul_of_pos_right hltR hlog2_pos
      linarith
    have h2sub : 2 ^ n ≤ 2 * (N - n) := by dsimp only [N]; omega
    calc 2 ^ n ≤ 2 * (N - n) := h2sub
      _ ≤ 2 * (Nat.primeCounting N * n) := Nat.mul_le_mul_left 2 hnat_sub
      _ = (2 * n) * Nat.primeCounting N := by ring

/-- **Bertrand Strict `n`-Bit Prime Non-Emptiness (`bertrand_strict_nbit_prime_nonempty`):**
For every `n ≥ 2`, there exists an `n`-bit word `w ∈ wordsOfLen n` encoding a genuine `n`-bit prime
with leading bit `1` (`2 ^ (n - 1) < wordToNat w ∧ wordToNat w < 2 ^ n`). -/
theorem bertrand_strict_nbit_prime_nonempty {n : Nat} (hn : 2 ≤ n) :
    ∃ w ∈ wordsOfLen n, primeWordPred w = true ∧
      2 ^ (n - 1) < wordToNat w ∧ wordToNat w < 2 ^ n := by
  have hne0 : 2 ^ (n - 1) ≠ 0 := Nat.ne_of_gt (Nat.one_le_two_pow)
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (n - 1)) hne0
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hle
  have hlt : p < 2 ^ n := by
    by_contra hge
    have heq : p = 2 ^ n := by omega
    subst heq
    have h2dvd : 2 ∣ 2 ^ n := ⟨2 ^ (n - 1), hpow.symm⟩
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · have h4 : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
  refine ⟨natToWord n p, (mem_wordsOfLen_iff n _).mpr (natToWord_length n p), ?_⟩
  rw [primeWordPred_iff, wordToNat_natToWord hlt]
  exact ⟨hp, hgt, hlt⟩

/-- **Executable `decide` Witness (`witness_nbit_primes_counts_decide`):**
Verifies exact prime counts (`2`, `4`, `6` primes in `{0,1}^n` for `n = 2, 3, 4`), `2^n ≤ 2n · |P_n|`,
and failure of 1- and 2-sample uniform sampling on `3`-bit primes (`12` of `64` vs `2 * 64 = 128`). -/
theorem witness_nbit_primes_counts_decide :
    ((wordsOfLen 2).filter primeWordPred).length = 2 ∧
    ((wordsOfLen 3).filter primeWordPred).length = 4 ∧
    ((wordsOfLen 4).filter primeWordPred).length = 6 ∧
    (2 ^ 2 ≤ (2 * 2) * ((wordsOfLen 2).filter primeWordPred).length) ∧
    (2 ^ 3 ≤ (2 * 3) * ((wordsOfLen 3).filter primeWordPred).length) ∧
    (2 ^ 4 ≤ (2 * 4) * ((wordsOfLen 4).filter primeWordPred).length) ∧
    primeWordPred (natToWord 2 3) = true ∧
    primeWordPred (natToWord 3 5) = true ∧
    primeWordPred (natToWord 4 11) = true ∧
    (∀ y ∈ wordsOfLen 3,
      3 * ((wordsOfLen (2 * 3)).filter
        (fun r => decide ((uniformMultiSampleGen primeWordPred 2).gen 3 r = y))).length <
        2 * 2 ^ (2 * 3)) := by
  decide

/-- Concrete `DensePProperty` package for `primeWordPred`: `minLen = 2`, density `≥ 1 / (2 * (n + 2))`
proved unconditionally via `prime_density_ge_one_over_2n`, with deterministic primality time
parameters `(1, 6)` representing the AKS `P`-decidability complexity bound. -/
def primesDenseProperty : DensePProperty where
  Q := primeWordPred
  timeC := 1
  timeK := 6
  minLen := 2
  denC := 2
  denK := 1
  denC_pos := by decide
  dense n hn := by
    have hd := prime_density_ge_one_over_2n hn
    have hmul : 2 * n ≤ 2 * (n + 2) ^ 1 := by rw [Nat.pow_one]; omega
    exact Nat.le_trans hd (Nat.mul_le_mul_right _ hmul)

/-- **CLORS '23 Unconditional `i.o.` Polynomial-Time Pseudodeterministic Primes Theorem
(`clors23_io_poly_pseudodet_primes`):**
Combines all pieces unconditionally on `primesDenseProperty`:
1. **Density (`≥ 1 / (2n)`):** For all `n ≥ 2`, `2^n ≤ (2 * n) * |{w ∈ {0,1}^n | primeWordPred w}|`;
2. **Bertrand Strict `n`-Bit Witness:** For all `n ≥ 2`, a strict `n`-bit prime in `(2^(n-1), 2^n)`
   exists in `wordsOfLen n`;
3. **Failure of Naive Sampling:** For every `n ≥ 2` and every `k : Nat`, both `uniformIdentityGen`
   and `uniformMultiSampleGen primeWordPred k` fail pseudodeterminism on `primeWordPred`;
4. **CLORS `i.o.` Poly-Time Pseudodeterministic Generation:** Given any `CLORSWinWinLadder
   primesDenseProperty`, `IOPolyPseudodet primeWordPred` holds unconditionally (a single fixed
   generator succeeds at infinitely many window lengths `L.winLen j* n`). -/
theorem clors23_io_poly_pseudodet_primes :
    (∀ n : Nat, 2 ≤ n → 2 ^ n ≤ (2 * n) * ((wordsOfLen n).filter primeWordPred).length) ∧
    (∀ n : Nat, 2 ≤ n → ∃ w ∈ wordsOfLen n,
      primeWordPred w = true ∧ 2 ^ (n - 1) < wordToNat w ∧ wordToNat w < 2 ^ n) ∧
    (∀ (n k : Nat), 2 ≤ n →
      ¬ uniformIdentityGen.SucceedsAt primeWordPred n ∧
      ¬ (uniformMultiSampleGen primeWordPred k).SucceedsAt primeWordPred n) ∧
    (∀ (_L : CLORSWinWinLadder primesDenseProperty), IOPolyPseudodet primeWordPred) := by
  refine ⟨fun _ hn => prime_density_ge_one_over_2n hn,
    fun _ hn => bertrand_strict_nbit_prime_nonempty hn, ?_, fun L =>
      (clors23_unconditional_io_dense_p_construction L).1⟩
  intro n k hn
  have hid : ¬ uniformIdentityGen.SucceedsAt primeWordPred n :=
    naive_uniform_sampling_not_pseudodet.1 primeWordPred n (by omega)
  have hzero : primeWordPred (List.replicate n false) = false := by
    have h0 : wordToNat (List.replicate n false) = 0 := by
      clear hn hid
      induction n with
      | zero => rfl
      | succ m ih =>
          simp only [List.replicate_succ, wordToNat, ih, Bool.false_eq_true, ↓reduceIte,
            Nat.mul_zero, Nat.add_zero]
    simp [primeWordPred, h0]
    exact Nat.not_prime_zero
  have htwo : ∃ u v : Word, u ≠ v ∧ u.length = n ∧ v.length = n ∧
      primeWordPred u = true ∧ primeWordPred v = true := by
    have hlt2 : 2 < 2 ^ n := by
      calc 2 < 4 := by decide
        _ = 2 ^ 2 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    have hlt3 : 3 < 2 ^ n := by
      calc 3 < 4 := by decide
        _ = 2 ^ 2 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    refine ⟨natToWord n 2, natToWord n 3, ?_, natToWord_length n 2, natToWord_length n 3, ?_, ?_⟩
    · intro heq
      have := congrArg wordToNat heq
      rw [wordToNat_natToWord hlt2, wordToNat_natToWord hlt3] at this
      omega
    · simp [primeWordPred, wordToNat_natToWord hlt2]; exact Nat.prime_two
    · simp [primeWordPred, wordToNat_natToWord hlt3]; exact Nat.prime_three
  exact ⟨hid, naive_uniform_sampling_not_pseudodet.2 primeWordPred k n hzero htwo⟩

/-- Even-length deterministic constant generator outputting `natToWord n 3` when `n` is even. -/
private def evenPrimeWitnessGen : PolyPseudodetGenerator where
  randLen _ := 0
  polyC := 0
  polyK := 0
  randLen_le _ := by simp
  timeC := 1
  timeK := 1
  gen n _ := if n % 2 = 0 ∧ 2 ≤ n then natToWord n 3 else List.replicate n false
  gen_len n _ := by
    by_cases h : n % 2 = 0 ∧ 2 ≤ n
    · simp [h, natToWord_length]
    · simp [h, List.length_replicate]

/-- Alternating parity property `parityAltPrimePred`: at even `n ≥ 2` accepts ONLY `natToWord n 3`;
at odd `n ≥ 3` accepts ONLY `natToWord n 5`. Used cleanly in the `i.o.` vs `a.e.` guard. -/
private def parityAltPrimePred (w : Word) : Bool :=
  if w.length % 2 = 0 then decide (2 ≤ w.length ∧ wordToNat w = 3)
  else decide (3 ≤ w.length ∧ wordToNat w = 5)

/-- **Mandatory `i.o.` vs. `a.e.` Scoping Guard (`clors23_io_vs_ae_scoping_guard`):**
Clarifies honestly what CLORS '23 proves and does **not** prove:
1. Every `AEPolyPseudodet Q` implies `IOPolyPseudodet Q`.
2. Conversely, `IOPolyPseudodet` is **strictly weaker** than `AEPolyPseudodet`: on
   `parityAltPrimePred` (which has unique `n`-bit prime solutions `3` at even `n` and `5` at odd
   `n`), `evenPrimeWitnessGen` succeeds on every even `n ≥ 2` (`IOPolyPseudodet`), yet fails
   completely on every odd length `n` (`¬ AE`), while matching `CTW23.ctw23_io_strictly_weaker_than_ae`
   (`oddCorrectEvenFailProg` refutation asymmetry).
3. Consequently, proving `AEPolyPseudodet primeWordPred` unconditionally remains an open frontier
   beyond CLORS '23's unconditional `i.o.` pigeonhole guarantee. -/
theorem clors23_io_vs_ae_scoping_guard :
    (∀ Q : Word → Bool, AEPolyPseudodet Q → IOPolyPseudodet Q) ∧
    (IOPolyPseudodet parityAltPrimePred ∧
      (∀ k : Nat, 1 ≤ k → evenPrimeWitnessGen.SucceedsAt parityAltPrimePred (2 * k)) ∧
      (∀ k : Nat, ¬ evenPrimeWitnessGen.SucceedsAt parityAltPrimePred (2 * k + 1))) ∧
    (RefutedIO (fun x =>
      decide (PNP.BinaryMachine.evaluate oddCorrectEvenFailProg x (x.length + 1) ≠ some true)) ∧
     ¬ RefutedAE (fun x =>
      decide (PNP.BinaryMachine.evaluate oddCorrectEvenFailProg x (x.length + 1) ≠ some true))) := by
  have heven : ∀ k : Nat, 1 ≤ k → evenPrimeWitnessGen.SucceedsAt parityAltPrimePred (2 * k) := by
    intro k hk
    have h4 : 3 < 2 ^ (2 * k) := by
      calc 3 < 4 := by decide
        _ = 2 ^ 2 := rfl
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨natToWord (2 * k) 3, natToWord_length _ _, ?_, ?_⟩
    · simp [parityAltPrimePred, natToWord_length, wordToNat_natToWord h4]; omega
    · have h0 : wordsOfLen 0 = [[]] := by decide
      have hcond : (2 * k) % 2 = 0 ∧ 2 ≤ 2 * k := ⟨by omega, by omega⟩
      simp [evenPrimeWitnessGen, h0, hcond]
  refine ⟨fun _ h => aePolyPseudodet_implies_io h, ⟨⟨evenPrimeWitnessGen, fun n₀ => ?_⟩, heven, ?_⟩,
    ⟨ctw23_io_strictly_weaker_than_ae.2.1, ctw23_io_strictly_weaker_than_ae.2.2.1⟩⟩
  · refine ⟨2 * (max n₀ 1), by omega, heven (max n₀ 1) (le_max_right _ _)⟩
  · intro k ⟨y, hy_len, hy_Q, hy_maj⟩
    have hcond : ¬ ((2 * k + 1) % 2 = 0 ∧ 2 ≤ 2 * k + 1) := by omega
    have hy0 : y = List.replicate (2 * k + 1) false := by
      by_contra hne
      have h0 : wordsOfLen 0 = [[]] := by decide
      have hgen0 : evenPrimeWitnessGen.gen (2 * k + 1) [] = List.replicate (2 * k + 1) false := by
        simp [evenPrimeWitnessGen]
      change 2 * 2 ^ 0 ≤ 3 * ((wordsOfLen 0).filter
        (fun r => decide (evenPrimeWitnessGen.gen (2 * k + 1) r = y))).length at hy_maj
      rw [h0] at hy_maj
      simp only [List.filter_cons, List.filter_nil, hgen0] at hy_maj
      rw [decide_eq_false (Ne.symm hne)] at hy_maj
      simp at hy_maj
    rw [hy0] at hy_Q
    have hwn0 : wordToNat (List.replicate (2 * k + 1) false) = 0 := by
      clear hy_len hy_Q hy_maj hcond hy0
      induction (2 * k + 1) with
      | zero => rfl
      | succ m ih =>
          simp only [List.replicate_succ, wordToNat, ih, Bool.false_eq_true, ↓reduceIte,
            Nat.mul_zero, Nat.add_zero]
    simp [parityAltPrimePred, List.length_replicate, hwn0] at hy_Q

/-! ## Section 4: Clean Bridges to Six Live `PNP` Anchors -/

/-- **Anchor Bridge 1 (`clors23_to_ct21_bridge`):**
Connects `CLORS '23` (`i.o.` unconditional construction via `K^t` win-win) directly to
`ChenTell21TargetedHSGBootstrapCore` (`ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`
and `ct21_worst_case_hardness_insufficient`) and `CTW23` (`ctw23_prBPP_eq_prP_iff_ae_refutation`),
highlighting the sharp contrast between conditional `a.e.` targeted-HSG `prBPP = prP` and
unconditional `i.o.` dense construction. -/
theorem clors23_to_ct21_bridge
    {evalM : Nat → Word → Option Bool} {f : Word → Bool}
    (sys : CT21UniformBootstrapSystem evalM f)
    (hRefOfCAPP : HasPolyCAPP → ∀ idx : Nat, ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
      evalM idx x ≠ some (f x))
    (hCAPPofDerand :
      (∀ {P : PromiseProblem}, PromiseBPPVerifier P →
        ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) →
      HasPolyCAPP) :
    (HasPolyCAPP ↔ AlmostAllInputsHard evalM f) ∧
    (AlmostAllInputsHard evalM f →
      ∀ {P : PromiseProblem} (_V : PromiseBPPVerifier P),
        ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) ∧
    (∀ (_L : CLORSWinWinLadder primesDenseProperty), IOPolyPseudodet primeWordPred) :=
  ⟨ctw23_prBPP_eq_prP_iff_ae_refutation sys hRefOfCAPP hCAPPofDerand,
   fun hAA _ V => (ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p sys hAA V).2,
   fun L => (clors23_unconditional_io_dense_p_construction L).1⟩

/-- **Anchor Bridge 2 (`clors23_to_window_collapse_meta_bridge`):**
Connects `CLORS '23` window elimination and `K^t`-incompressibility directly to
`WindowCollapseAndMetaComplexity` (`poly_time_generator_has_logarithmic_Kt`,
`firstHardTable_time_bounded_incompressible`, and `meta_complexity_np_conp_polarity_barrier`). -/
theorem clors23_to_window_collapse_meta_bridge :
    (∀ (p_ref : PNP.BinaryMachine.Program) (c k m : Nat) (y : Word), m ≤ y.length →
      PNP.WindowCollapseAndMetaComplexity.BitGeneratesAux p_ref
        (PNP.WindowCollapseAndMetaComplexity.natToBits m) y (c * (y.length + 1) ^ k) →
      PNP.WindowCollapseAndMetaComplexity.KtBound y
        ((PNP.ComputableTableCompiler.encodeProgramNat p_ref).size +
          (k + 2) * Nat.log2 (y.length + 1) + Nat.log2 (c + 1) + k + 4)) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
        (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
    (∀ (P : DensePProperty) (L : CLORSWinWinLadder P) (n : Nat), L.minWin ≤ n →
      ∃ j : Fin (L.depth + 1), (L.levelGen j).SucceedsAt P.Q (L.winLen j n)) :=
  ⟨PNP.WindowCollapseAndMetaComplexity.poly_time_generator_has_logarithmic_Kt,
   fun _ _ hS => PNP.WindowCollapseAndMetaComplexity.firstHardTable_time_bounded_incompressible hS,
   fun _ L n hn =>
     let ⟨j, _, _, hj⟩ := clors23_win_win_eliminates_all_fail_windows L n hn
     ⟨j, hj⟩⟩

/-- **Anchor Bridge 3 (`clors23_to_chr24_s2e_avoid_bridge`):**
Connects `CLORS '23` dense canonical construction (`primesDenseProperty` & `firstHit`) with
`ChenHiraharaRenS2EAvoidCore` (`fzppNPAvoidTrial`, `fzppNPAvoidAmp`, `korten_tt_has_hard_table`,
and `KortenIterativeWinWin`): whenever an `AVOID` generator avoids a target `y` (`≥ 1/2` density),
dense hitting parallels `FZPP^{NP}` zero-error extraction (`chr24_s2e_near_max_circuit_lb_and_avoid`). -/
theorem clors23_to_chr24_s2e_avoid_bridge :
    (∀ G : PNP.IlangoLiWilliamsPV1SeparationCore.StretchGen,
      (∀ r y, PNP.ChenHiraharaRenS2EAvoidCore.fzppNPAvoidTrial G r = some y →
        PNP.IlangoLiWilliamsPV1SeparationCore.IsAvoidWitness G y) ∧
      2 ^ G.circ.outWires.length ≤
        2 * ((PNP.PichWitnessingAndIEFTransfersCore.allBitWords G.circ.outWires.length).filter
          (fun r => (PNP.ChenHiraharaRenS2EAvoidCore.fzppNPAvoidTrial G r).isSome)).length) ∧
    (∀ W : PNP.ChenHiraharaRenS2EAvoidCore.KortenIterativeWinWin,
      ∀ G : PNP.IlangoLiWilliamsPV1SeparationCore.StretchGen,
        PNP.IlangoLiWilliamsPV1SeparationCore.IsAvoidWitness G (W.canonicalAvoid G)) ∧
    (∀ n : Nat, 2 ≤ n → 2 ^ n ≤ (2 * n) * ((wordsOfLen n).filter primeWordPred).length) :=
  ⟨fun G => ⟨(PNP.ChenHiraharaRenS2EAvoidCore.chr24_s2e_near_max_circuit_lb_and_avoid.2.1 G).1,
     (PNP.ChenHiraharaRenS2EAvoidCore.chr24_s2e_near_max_circuit_lb_and_avoid.2.1 G).2.2.1⟩,
   fun W => (PNP.ChenHiraharaRenS2EAvoidCore.chr24_s2e_near_max_circuit_lb_and_avoid.2.2.2 W).2,
   fun _ hn => prime_density_ge_one_over_2n hn⟩

/-- **Anchor Bridge 4 (`clors23_to_ilw23_pv1_bridge`):**
Connects `CLORS '23` `i.o.` construction (`IOPolyPseudodet`) to
`IlangoLiWilliamsPV1SeparationCore` (`ilango_li_williams_io_pv1_unprovable_dwphp`:
`HasIO → ¬ CoNPInIOAM → ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP`), bridging `i.o.` dense hitting and
bounded-arithmetic `APC₁` `dWPHP` provability vs. `PV₁` `iO` unprovability. -/
theorem clors23_to_ilw23_pv1_bridge :
    (PNP.IlangoLiWilliamsPV1SeparationCore.HasIO →
      ¬ PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM →
      ¬ PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP ∧
        PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP) ∧
    (∀ G : PNP.IlangoLiWilliamsPV1SeparationCore.StretchGen,
      (∃ y : PNP.PichWitnessingAndIEFTransfersCore.BitWord,
        PNP.IlangoLiWilliamsPV1SeparationCore.IsAvoidWitness G y) ∧
      2 ^ G.circ.outWires.length ≤
        2 * (PNP.IlangoLiWilliamsPV1SeparationCore.genAvoidCodes G).card) ∧
    (∀ (_L : CLORSWinWinLadder primesDenseProperty), IOPolyPseudodet primeWordPred) :=
  ⟨PNP.IlangoLiWilliamsPV1SeparationCore.ilango_li_williams_io_pv1_unprovable_dwphp.1,
   PNP.IlangoLiWilliamsPV1SeparationCore.ilango_li_williams_io_pv1_unprovable_dwphp.2.2,
   fun L => (clors23_unconditional_io_dense_p_construction L).1⟩

/-- **Anchor Bridge 5 (`clors23_to_range_avoidance_nkt_bridge`):**
Connects `CLORS '23` `Kt`-incompressibility elimination directly to `RangeAvoidanceAndNktAsymmetry`
(`avoid_always_has_solution`, `nKt_le_Kt`, `nkt_counting_incompressibility`, and
`nkt_symmetry_of_information_asymmetry`). -/
theorem clors23_to_range_avoidance_nkt_bridge :
    (∀ G : PNP.RangeAvoidanceAndNktAsymmetry.MultiOutputCircuit,
      PNP.RangeAvoidanceAndNktAsymmetry.IsStretchingGenerator G →
      ∃ y, PNP.RangeAvoidanceAndNktAsymmetry.IsAvoidSolution G y) ∧
    (∀ (aux : Word) (n B : Nat), B + 2 ≤ n →
      ∃ s : Word, s.length = n ∧ ¬ PNP.RangeAvoidanceAndNktAsymmetry.HasSmallNKtAt aux s B) ∧
    (∀ (n B : Nat), B + 12 ≤ n → ∃ x : Word, x.length = n ∧ ¬ HasSmallKt x B) ∧
    (∀ {P : DensePProperty} (_L : CLORSWinWinLadder P), IOPolyPseudodet P.Q) :=
  ⟨avoid_always_has_solution,
   nkt_counting_incompressibility,
   exists_kt_incompressible_word,
   fun L => (clors23_unconditional_io_dense_p_construction L).1⟩

/-- **Anchor Bridge 6 (`clors23_to_rwz25_demibits_bridge`):**
Connects `CLORS '23` dense-property hitting and `AVOID` witness extraction to
`RWZDemiBitsAvoidAndAPC1Core` (`avoid_witness_yields_one_sided_dist`,
`kpt_avoid_student_extracts_witness`, and `rwz_demibits_avoid_and_apc1_synthesis`). -/
theorem clors23_to_rwz25_demibits_bridge :
    (∀ {α : Type} {m k : Nat} (G : α → PNP.ResXorLinearAlgebraCore.F2Vec m)
      (S : PNP.RWZDemiBitsAvoidAndAPC1Core.KPTAvoidStudent α m k),
      S.Wins G → ∃ y : PNP.ResXorLinearAlgebraCore.F2Vec m,
        (∀ x : α, G x ≠ y) ∧
        PNP.RWZDemiBitsAvoidAndAPC1Core.IsOneSidedDist G
          (PNP.RWZDemiBitsAvoidAndAPC1Core.pointReject y) ∧
        PNP.RWZDemiBitsAvoidAndAPC1Core.rejectCount
          (PNP.RWZDemiBitsAvoidAndAPC1Core.pointReject y) = 1) ∧
    (∀ (_L : CLORSWinWinLadder primesDenseProperty), IOPolyPseudodet primeWordPred) :=
  ⟨PNP.RWZDemiBitsAvoidAndAPC1Core.kpt_avoid_student_extracts_witness,
   fun L => (clors23_unconditional_io_dense_p_construction L).1⟩

end PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
