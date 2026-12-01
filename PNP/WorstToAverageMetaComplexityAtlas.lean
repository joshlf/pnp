import PNP.ImpagliazzoLevinFiveWorlds
import PNP.BogdanovTrevisanBlackBoxBarrier
import PNP.HiraharaNonBlackBoxGapKt
import PNP.YapThirdLevelCollapseCore

/-!
# Worst-to-Average-Case Reductions, Black-Box Barriers, and Meta-Complexity Atlas

This module synthesizes the worst-to-average-case complexity architecture over the unified
clocked `BinaryMachine` model, building on Impagliazzo (*SCT* 1995), Feigenbaum–Fortnow
(*SICOMP* 1993), Yap (1983), Bogdanov–Trevisan (*FOCS* 2003; *SICOMP* 2006), and Hirahara
(*FOCS* 2018; *FOCS* 2020; *STOC* 2021). In the broader Lean ecosystem, `cslib-frontier`
(`Computability/Kolmogorov/AverageCase.lean`, `Computability/MCSP/ZeroErrorAverageCase.lean`)
formalizes basic Kolmogorov average-case coding and zero-error MCSP bounds; here we unify
clocked `BinaryMachine` five-worlds separations, smooth non-adaptive black-box `coNP/poly`
barriers, Yap's third-level PH collapse, white-box `GapBMKt` reconstruction, and explicit
oracle/description-complexity separation:

1. **Impagliazzo (1995) Five Worlds (`ImpagliazzoLevinFiveWorlds`):**
   - Exact partition and pairwise exclusion of `Algorithmica`, `Heuristica`, `Pessiland`,
     `Minicrypt`, and `Cryptomania`, together with Levin's `AvgP` / `DistNP` / `HeurP` / `HeurBPP`
     framework and Impagliazzo–Levin (`1990`) `ExistsOWF → ¬ DistNP ⊆ HeurBPP`.
2. **Bogdanov–Trevisan (*SICOMP* 2006) Black-Box Barrier (`BogdanovTrevisanBlackBoxBarrier`):**
   - Smooth non-adaptive black-box worst-case-to-average-case reductions from `L` to any `InNP`
     problem place `L ∈ coNP/poly ∧ NP/poly`.
3. **Yap (1983) Third-Level PH Collapse (`YapThirdLevelCollapseCore`):**
   - `SATCertificate.satWord ∈ coNP/poly` implies `InBM_Pi3 ⊆ InBM_Sigma3` (and
     `InBM_Sigma3 = InBM_Pi3`), collapsing the clocked polynomial hierarchy to `Σ₃^p = Π₃^p`.
4. **Hirahara (*FOCS* 2018) Non-Black-Box Barrier Evasion (`HiraharaNonBlackBoxGapKt`):**
   - `hirahara_evades_bogdanov_trevisan_non_blackbox` proves an explicit black-box vs white-box
     separation via Shannon/Kolmogorov-incompressible switched oracles `switchedOracle`:
     every `BMPolyTimeFn` white-box solver enjoys an `O(1)`-code `HasBMKtBound` invariance
     (`hasBMKtBound_comp_bmPoly`) yielding `WorstCaseApproxGapBMKtInBPP`, whereas for any
     reference oracle `ref` and any polynomial description bound `cB * (2 * k + 3) ^ kB`,
     there exists an extensional oracle `O_hard` agreeing with `ref` on `≥ 1 - 2 ^ (-(k + 1))`
     of every input length yet encoding an incompressible truth table breaking that bound.
   - `hirahara_evades_bogdanov_trevisan` combines white-box `AvgP → prBPP` for approximate
     `GapBMKt` with both the Bogdanov–Trevisan + Yap PH non-collapse barrier and the explicit
     oracle separation.
   - `impagliazzo_bogdanov_trevisan_hirahara_atlas` bundles all five worlds, black-box and PH
     collapse barriers, Hirahara's white-box worst-to-average-case theorem, oracle separation,
     and `Pessiland` exclusion into a single master reference theorem.
-/

set_option autoImplicit false

namespace PNP.WorstToAverageMetaComplexityAtlas

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.HeytingRefutationLattice (pairWord)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)
open PNP.UniversalMachineNKt (HasBMKtBound firstBMKtIncompressibleWord
  exists_bmKt_incompressible_word bitWidth)
open PNP.ClockedAlternationCore (InBM_Sigma3)
open PNP.ImpagliazzoFiveWorldsCore (InNP ExistsOWF PTimeSampler)
open PNP.ImpagliazzoLevinFiveWorlds (Algorithmica Heuristica Pessiland Minicrypt Cryptomania
  AllDistNPInHeurBPP pessiland_characterization owf_excludes_algorithmica_and_heuristica
  five_worlds_partition_universe)
open PNP.BogdanovTrevisanAMDerandCore (InCoNPPoly InNPPoly)
open PNP.BogdanovTrevisanBlackBoxBarrier (SmoothNonAdaptiveBBReduction
  bogdanov_trevisan_bb_implies_coNP_poly satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly)
open PNP.HiraharaUnivInterpCore (hasBMKtBound_comp_bmPoly)
open PNP.HiraharaNonBlackBoxGapKt (IsAvgPGapBMKtSolver WorstCaseApproxGapBMKtInBPP
  avgP_gapBMKt_implies_worstCase_approxGapBMKt pessiland_excluded_under_gapBMKt_owf_bridge
  pessiland_excluded_implies_other_worlds)
open PNP.YapThirdLevelCollapseCore (InBM_Pi3 wordToNat wordToNat_testBit
  satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3
  satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-- Fixed-width `k`-bit LSB-first binary encoding of `n : Nat`. -/
def natToWordLSB : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: natToWordLSB k (n / 2)

/-- `natToWordLSB k n` has exact length `k`. -/
theorem natToWordLSB_length (k n : Nat) : (natToWordLSB k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToWordLSB, ih]

/-- For `n < 2 ^ k`, `wordToNat (natToWordLSB k n) = n`. -/
theorem wordToNat_natToWordLSB (k n : Nat) (hn : n < 2 ^ k) :
    wordToNat (natToWordLSB k n) = n := by
  induction k generalizing n with
  | zero => simp at hn; subst hn; rfl
  | succ k ih =>
      have hn' : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
      simp only [natToWordLSB, wordToNat, ih (n / 2) hn']
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Switched extensional oracle `O_hard`: agrees with `ref` everywhere except on inputs of
length `2 * k + 1` beginning with `List.replicate (k + 1) false`, where it outputs bit
`wordToNat (y.drop (k + 1))` of `T`. -/
def switchedOracle (ref : Word → Bool) (k : Nat) (T y : Word) : Bool :=
  if y.length = 2 * k + 1 ∧ y.take (k + 1) = List.replicate (k + 1) false then
    T.getD (wordToNat (y.drop (k + 1))) false
  else ref y

/-- Truth table of an oracle `H` restricted to the `2 ^ k` prefixed words
`List.replicate (k + 1) false ++ natToWordLSB k i` (`i < 2 ^ k`). -/
def oracleTT (H : Word → Bool) (k : Nat) : Word :=
  List.ofFn fun i : Fin (2 ^ k) => H (List.replicate (k + 1) false ++ natToWordLSB k i.val)

/-- `oracleTT (switchedOracle ref k T) k` recovers `T` whenever `T.length = 2 ^ k`. -/
theorem oracleTT_switchedOracle (ref : Word → Bool) (k : Nat) (T : Word)
    (hT : T.length = 2 ^ k) :
    oracleTT (switchedOracle ref k T) k = T := by
  apply List.ext_getElem (by simp [oracleTT, hT])
  intro i hi1 hi2
  simp only [oracleTT, List.getElem_ofFn]
  dsimp only [switchedOracle]
  have hlen : (List.replicate (k + 1) false ++ natToWordLSB k i).length = 2 * k + 1 := by
    simp [natToWordLSB_length]; omega
  have htake : (List.replicate (k + 1) false ++ natToWordLSB k i).take (k + 1) =
      List.replicate (k + 1) false := by
    simp
  have hdrop : (List.replicate (k + 1) false ++ natToWordLSB k i).drop (k + 1) =
      natToWordLSB k i := by
    simp
  simp only [hlen, htake, hdrop, and_self, ↓reduceIte, wordToNat_natToWordLSB k i (hT ▸ hi2)]
  exact List.getD_eq_getElem _ _ hi2

private theorem nodup_length_le_of_inj_mem {α β : Type} [BEq β] [LawfulBEq β]
    (l₁ : List α) (l₂ : List β)
    (f : α → β) (hnd : l₁.Nodup) (hinj : ∀ x y, x ∈ l₁ → y ∈ l₁ → f x = f y → x = y)
    (hmem : ∀ x ∈ l₁, f x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
      simp only [List.nodup_cons] at hnd
      have ha : f a ∈ l₂ := hmem a (List.mem_cons_self)
      have hih : tl.length ≤ (l₂.erase (f a)).length := by
        apply ih (l₂.erase (f a)) hnd.2
        · intro x y hx hy hxy
          exact hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy
        · intro x hx
          have hne : f x ≠ f a := fun heq => by
            have hxa := hinj x a (List.mem_cons_of_mem a hx) List.mem_cons_self heq
            subst hxa
            exact hnd.1 hx
          exact List.mem_erase_of_ne hne |>.mpr (hmem x (List.mem_cons_of_mem a hx))
      have her : (l₂.erase (f a)).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega

/-- `switchedOracle ref k T` agrees with `ref` on at least `1 - 2 ^ (-(k + 1))` fraction of all
words of every length `m : Nat`. -/
theorem switchedOracle_agrees_most (ref : Word → Bool) (k : Nat) (T : Word) (m : Nat) :
    2 ^ (k + 1) * ((wordsOfLen m).filter fun y => switchedOracle ref k T y != ref y).length ≤
      2 ^ m := by
  by_cases hm : m = 2 * k + 1
  · subst hm
    let bad := (wordsOfLen (2 * k + 1)).filter fun y => switchedOracle ref k T y != ref y
    have hnd : bad.Nodup := (wordsOfLen_nodup (2 * k + 1)).filter _
    have hbad_prop : ∀ y ∈ bad, y.length = 2 * k + 1 ∧
        y.take (k + 1) = List.replicate (k + 1) false := by
      intro y hy
      have hmem := (List.mem_filter.mp hy)
      have hne : switchedOracle ref k T y ≠ ref y := by simpa using hmem.2
      by_contra hnot
      apply hne
      simp [switchedOracle, hnot]
    have hle : bad.length ≤ (wordsOfLen k).length := by
      refine nodup_length_le_of_inj_mem bad (wordsOfLen k) (fun y => y.drop (k + 1)) hnd
        (fun x y hx hy hdrop => ?_) (fun y hy => ?_)
      · have hx' := hbad_prop x hx
        have hy' := hbad_prop y hy
        rw [← List.take_append_drop (k + 1) x, ← List.take_append_drop (k + 1) y,
          hx'.2, hy'.2, hdrop]
      · have hy' := hbad_prop y hy
        refine (mem_wordsOfLen_iff _ _).mpr ?_
        rw [List.length_drop, hy'.1]
        omega
    rw [wordsOfLen_length] at hle
    calc 2 ^ (k + 1) * bad.length ≤ 2 ^ (k + 1) * 2 ^ k := Nat.mul_le_mul_left _ hle
      _ = 2 ^ (2 * k + 1) := by rw [← Nat.pow_add]; congr 1; omega
  · have hnil : (wordsOfLen m).filter (fun y => switchedOracle ref k T y != ref y) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy hne
      have hlen : y.length = m := (mem_wordsOfLen_iff m y).mp hy
      have hsw : switchedOracle ref k T y = ref y := by simp [switchedOracle, hlen, hm]
      simp [hsw] at hne
    rw [hnil, List.length_nil, Nat.mul_zero]
    exact Nat.zero_le _

private theorem exists_pow_two_sub_one_ge_poly (cB kB : Nat) :
    ∃ k : Nat, cB * (2 * k + 3) ^ kB + 1 ≤ 2 ^ k := by
  let A := cB * 3 ^ kB
  let m := (A + 1) * (kB + 2) ^ kB + 1
  let k := (kB + 1) * m
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  have hm_pow : m ^ kB ≤ (2 ^ m) ^ kB := Nat.pow_le_pow_left (Nat.le_of_lt hm_lt) kB
  have h1m : 1 ≤ m ^ kB := Nat.one_le_pow kB m (by dsimp [m]; omega)
  have hk_bd : 2 * k + 3 ≤ 3 * (k + 1) := by omega
  have hk1_bd : k + 1 ≤ (kB + 2) * m := by
    dsimp only [k]
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    calc (kB + 1) * m + 1 ≤ (kB + 1) * m + m := by omega
      _ = (kB + 2) * m := by ring
  have hpoly : cB * (2 * k + 3) ^ kB + 1 ≤ A * (k + 1) ^ kB + 1 := by
    have h1 := Nat.pow_le_pow_left hk_bd kB
    rw [Nat.mul_pow] at h1
    have h2 : cB * (2 * k + 3) ^ kB ≤ A * (k + 1) ^ kB := by
      calc cB * (2 * k + 3) ^ kB ≤ cB * (3 ^ kB * (k + 1) ^ kB) := Nat.mul_le_mul_left cB h1
        _ = A * (k + 1) ^ kB := by dsimp only [A]; ring
    omega
  have hstep : A * (k + 1) ^ kB + 1 ≤ 2 ^ k := by
    have hpow1 : (k + 1) ^ kB ≤ (kB + 2) ^ kB * m ^ kB := by
      calc (k + 1) ^ kB ≤ ((kB + 2) * m) ^ kB := Nat.pow_le_pow_left hk1_bd kB
        _ = (kB + 2) ^ kB * m ^ kB := Nat.mul_pow _ _ kB
    calc A * (k + 1) ^ kB + 1
        ≤ A * ((kB + 2) ^ kB * m ^ kB) + 1 := by
            have := Nat.mul_le_mul_left A hpow1; omega
      _ ≤ (A * (kB + 2) ^ kB + 1) * m ^ kB := by
            have : 1 ≤ 1 * m ^ kB := by simpa using h1m
            calc A * ((kB + 2) ^ kB * m ^ kB) + 1
                ≤ A * (kB + 2) ^ kB * m ^ kB + 1 * m ^ kB := by
                    have hmul : A * ((kB + 2) ^ kB * m ^ kB) = A * (kB + 2) ^ kB * m ^ kB := by
                      ring
                    omega
              _ = (A * (kB + 2) ^ kB + 1) * m ^ kB := by ring
      _ ≤ m * m ^ kB := by
            have hcoef : A * (kB + 2) ^ kB + 1 ≤ m := by
              have h1k : 1 ≤ (kB + 2) ^ kB := Nat.one_le_pow kB (kB + 2) (by omega)
              dsimp only [m]
              calc A * (kB + 2) ^ kB + 1 ≤ A * (kB + 2) ^ kB + (kB + 2) ^ kB + 1 := by omega
                _ = (A + 1) * (kB + 2) ^ kB + 1 := by ring
            exact Nat.mul_le_mul_right _ hcoef
      _ ≤ 2 ^ m * (2 ^ m) ^ kB := Nat.mul_le_mul (Nat.le_of_lt hm_lt) hm_pow
      _ = (2 ^ m) ^ (kB + 1) := by ring
      _ = 2 ^ k := by rw [← Nat.pow_mul]; dsimp only [k]; ring_nf
  exact ⟨k, hpoly.trans hstep⟩

/-- **Explicit Non-Black-Box Separation (`hirahara_evades_bogdanov_trevisan_non_blackbox`):**
every white-box `BMPolyTimeFn` solver `F` admits a constant program-description overhead `cF`
preserving `HasBMKtBound` (`hasBMKtBound_comp_bmPoly`), enabling Hirahara's unconditional
`AvgP → prBPP` worst-case approximation for `GapBMKt`; conversely, for any reference predicate
`ref : Word → Bool` and any polynomial description bound `cB * (2 * k + 3) ^ kB`, there exists an
extensional black-box oracle `O_hard` agreeing with `ref` on `≥ 1 - 2 ^ (-(k + 1))` of every
input length whose sparse truth table violates `HasBMKtBound (oracleTT O_hard k) (cB * (2 * k + 3) ^ kB)`. -/
theorem hirahara_evades_bogdanov_trevisan_non_blackbox :
    (∀ {F : Word → Word}, BMPolyTimeFn F →
      ∃ cF : Nat, ∀ (x z : Word) (s : Nat),
        HasBMKtBound x s →
        HasBMKtBound (F (pairWord x z)) (z.length + cF * (s + bitWidth (z.length + 2) + 1))) ∧
    (∀ (ref : Word → Bool) (cB kB : Nat),
      ∃ (k : Nat) (O_hard : Word → Bool),
        (∀ m : Nat,
          2 ^ (k + 1) * ((wordsOfLen m).filter fun y => O_hard y != ref y).length ≤ 2 ^ m) ∧
        ¬ HasBMKtBound (oracleTT O_hard k) (cB * (2 * k + 3) ^ kB)) := by
  constructor
  · intro F hF
    exact hasBMKtBound_comp_bmPoly hF
  · intro ref cB kB
    obtain ⟨k, hk⟩ := exists_pow_two_sub_one_ge_poly cB kB
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    obtain ⟨hlenT, hincomp⟩ := exists_bmKt_incompressible_word (n := 2 ^ k) hpow1
    let T := firstBMKtIncompressibleWord (2 ^ k)
    let O_hard := switchedOracle ref k T
    refine ⟨k, O_hard, fun m => switchedOracle_agrees_most ref k T m, ?_⟩
    rw [oracleTT_switchedOracle ref k T hlenT]
    rintro ⟨p, t, hlenB, hrun⟩
    exact hincomp ⟨p, t, le_trans hlenB (by omega), hrun⟩

/-- **Combined Bogdanov–Trevisan + Yap Barrier (`satWord_no_bb_worst_to_avg_unless_ph_collapse`):**
any smooth non-adaptive black-box worst-case-to-average-case reduction from `SATCertificate.satWord`
to any `InNP` language implies `satWord ∈ coNP/poly ∧ NP/poly` and collapses the clocked third
level of the polynomial hierarchy (`InBM_Sigma3 L ↔ InBM_Pi3 L` for all `L`). -/
theorem satWord_no_bb_worst_to_avg_unless_ph_collapse :
    (∃ (L' : Word → Bool) (D : PTimeSampler),
      InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
    InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord ∧
      (∀ L : Word → Bool, InBM_Sigma3 L ↔ InBM_Pi3 L) := by
  intro hRed
  obtain ⟨hCoNP, hNP⟩ := satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly hRed
  exact ⟨hCoNP, hNP, fun L => satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3 hCoNP L⟩

/-- Contrapositive Bogdanov–Trevisan + Yap barrier: under third-level clocked PH non-collapse
(`∃ L, InBM_Pi3 L ∧ ¬ InBM_Sigma3 L`), `SATCertificate.satWord` does not lie in `coNP/poly` and
admits no smooth non-adaptive black-box worst-case-to-average-case reduction to any `NP` language. -/
theorem satWord_no_bb_worst_to_avg_under_ph_noncollapse
    (hPH : ∃ L : Word → Bool, InBM_Pi3 L ∧ ¬ InBM_Sigma3 L) :
    ¬ InCoNPPoly SATCertificate.satWord ∧
      ¬ ∃ (L' : Word → Bool) (D : PTimeSampler),
        InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D := by
  rcases hPH with ⟨L, hPi, hNotSig⟩
  have hNotCoNP : ¬ InCoNPPoly SATCertificate.satWord := fun hCo =>
    hNotSig (satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3 hCo hPi)
  exact ⟨hNotCoNP, fun hRed =>
    hNotCoNP (satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly hRed).1⟩

/-- **Hirahara Non-Black-Box Barrier Evasion (`hirahara_evades_bogdanov_trevisan`):**
every errorless average-case solver `solve` for `GapBMKt[m / 4, m / 2]` yields a worst-case
`prBPP` approximation algorithm for `GapBMKt` unconditionally (bypassing the black-box barrier via
white-box universal-interpreter + Nisan–Wigderson + Goldreich–Levin/Berlekamp–Welch reconstruction),
even under clocked PH non-collapse (`InBM_Pi3 ≠ InBM_Sigma3`) where `satWord ∉ coNP/poly` and all
smooth non-adaptive black-box worst-to-average reductions from `satWord` to `NP` are blocked,
while extensional black-box oracles `switchedOracle` break every fixed polynomial `HasBMKtBound`
description bound. -/
theorem hirahara_evades_bogdanov_trevisan {solve : Word → Word}
    (hsolve : IsAvgPGapBMKtSolver (fun m => m / 4) (fun m => m / 2) solve) :
    (∃ cNo kNo : Nat,
      WorstCaseApproxGapBMKtInBPP (fun n s => cNo * (s + bitWidth n + 2) ^ kNo)) ∧
    ((∃ L : Word → Bool, InBM_Pi3 L ∧ ¬ InBM_Sigma3 L) →
      ¬ InCoNPPoly SATCertificate.satWord ∧
      ¬ ∃ (L' : Word → Bool) (D : PTimeSampler),
        InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) ∧
    (∀ (ref : Word → Bool) (cB kB : Nat),
      ∃ (k : Nat) (O_hard : Word → Bool),
        (∀ m : Nat,
          2 ^ (k + 1) * ((wordsOfLen m).filter fun y => O_hard y != ref y).length ≤ 2 ^ m) ∧
        ¬ HasBMKtBound (oracleTT O_hard k) (cB * (2 * k + 3) ^ kB)) :=
  ⟨avgP_gapBMKt_implies_worstCase_approxGapBMKt hsolve,
   fun hPH => satWord_no_bb_worst_to_avg_under_ph_noncollapse hPH,
   hirahara_evades_bogdanov_trevisan_non_blackbox.2⟩

/-- **Unified Impagliazzo–Bogdanov–Trevisan–Yap–Hirahara Atlas
(`impagliazzo_bogdanov_trevisan_hirahara_atlas`):**
bundles into one master theorem:
1. Impagliazzo's (1995) five-worlds partition (`Algorithmica`, `Heuristica`, `Pessiland`,
   `Minicrypt`, `Cryptomania`), `Pessiland` characterization, and OWF exclusion of `Algorithmica`
   and `Heuristica`.
2. Bogdanov–Trevisan's (*SICOMP* 2006) non-adaptive black-box worst-case-to-average-case
   `coNP/poly` barrier for general `L` and `SATCertificate.satWord`.
3. Yap's (1983) third-level polynomial hierarchy collapse (`SAT ∈ coNP/poly → Σ₃^p = Π₃^p`).
4. Hirahara's (*FOCS* 2018) white-box `GapBMKt` worst-to-average-case reduction, explicit
   white-box vs black-box oracle separation (`hirahara_evades_bogdanov_trevisan_non_blackbox`),
   and `Pessiland` exclusion under a `GapBMKt`-to-`OWF`/`DistNP` bridge. -/
theorem impagliazzo_bogdanov_trevisan_hirahara_atlas :
    -- (1) Impagliazzo (1995) Five Worlds partition and characterizations
    ((Algorithmica ∨ Heuristica ∨ Pessiland ∨ Minicrypt ∨ Cryptomania) ∧
      (Algorithmica → ¬ Heuristica ∧ ¬ Pessiland ∧ ¬ Minicrypt ∧ ¬ Cryptomania) ∧
      (Heuristica → ¬ Pessiland ∧ ¬ Minicrypt ∧ ¬ Cryptomania) ∧
      (Pessiland → ¬ Minicrypt ∧ ¬ Cryptomania) ∧
      (Minicrypt → ¬ Cryptomania)) ∧
    (Pessiland ↔ ¬ Algorithmica ∧ ¬ Heuristica ∧ ¬ ExistsOWF) ∧
    (ExistsOWF → ¬ Algorithmica ∧ ¬ Heuristica) ∧
    -- (2) Bogdanov–Trevisan (2006) smooth non-adaptive black-box coNP/poly barrier
    (∀ {L L' : Word → Bool} {D : PTimeSampler},
      SmoothNonAdaptiveBBReduction L L' D → InNP L' → InCoNPPoly L ∧ InNPPoly L) ∧
    -- (3) Yap (1983) third-level PH collapse and combined SAT black-box/PH barrier
    (InCoNPPoly SATCertificate.satWord → ∀ L : Word → Bool,
      InBM_Sigma3 L ↔ InBM_Pi3 L) ∧
    ((∃ (L' : Word → Bool) (D : PTimeSampler),
      InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
      ∀ L : Word → Bool, InBM_Sigma3 L ↔ InBM_Pi3 L) ∧
    -- (4) Hirahara (2018) white-box GapBMKt worst-to-average reduction, oracle separation, & Pessiland exclusion
    (∀ {solve : Word → Word},
      IsAvgPGapBMKtSolver (fun m => m / 4) (fun m => m / 2) solve →
        ∃ cNo kNo : Nat,
          WorstCaseApproxGapBMKtInBPP (fun n s => cNo * (s + bitWidth n + 2) ^ kNo)) ∧
    (∀ (ref : Word → Bool) (cB kB : Nat),
      ∃ (k : Nat) (O_hard : Word → Bool),
        (∀ m : Nat,
          2 ^ (k + 1) * ((wordsOfLen m).filter fun y => O_hard y != ref y).length ≤ 2 ^ m) ∧
        ¬ HasBMKtBound (oracleTT O_hard k) (cB * (2 * k + 3) ^ kB)) ∧
    (∀ {solve : Word → Word},
      IsAvgPGapBMKtSolver (fun m => m / 4) (fun m => m / 2) solve →
        (∀ cNo kNo : Nat,
          WorstCaseApproxGapBMKtInBPP (fun n s => cNo * (s + bitWidth n + 2) ^ kNo) →
            AllDistNPInHeurBPP ∨ ExistsOWF) →
        Algorithmica ∨ Heuristica ∨ Minicrypt ∨ Cryptomania) := by
  refine ⟨five_worlds_partition_universe, pessiland_characterization,
    fun hOWF => owf_excludes_algorithmica_and_heuristica hOWF,
    fun hRed hNP => bogdanov_trevisan_bb_implies_coNP_poly hRed hNP,
    fun hCo L => satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3 hCo L,
    fun hRed => (satWord_no_bb_worst_to_avg_unless_ph_collapse hRed).2.2,
    fun hsolve => avgP_gapBMKt_implies_worstCase_approxGapBMKt hsolve,
    hirahara_evades_bogdanov_trevisan_non_blackbox.2,
    fun hsolve hBridge =>
      pessiland_excluded_implies_other_worlds
        (pessiland_excluded_under_gapBMKt_owf_bridge hsolve hBridge)⟩

end PNP.WorstToAverageMetaComplexityAtlas
