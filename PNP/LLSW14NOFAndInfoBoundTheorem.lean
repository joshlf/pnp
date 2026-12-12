/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.DegreeKThresholdAndCCProofCore
import PNP.MultipartyNOFAndLSProtocolCore
import PNP.BNS92SharpnessAndWitnessTheorem
import PNP.LLSW14AMGMKLDivergenceCore
import PNP.LLSW14HellingerVolumeCore

/-!
# Private-Coin NOF Information Complexity, Cut-and-Paste, & `AND_k` Bounds (`LLSW14` §§2, 4–6)

This module completes the core theorems of Troy Lee, Nikos Leonardos, Michael Saks, and Fengming
Wang, *"Hellinger volume and number-on-the-forehead communication complexity"*
(*Journal of Computer and System Sciences* 82(6):1064–1074, 2016,
`https://doi.org/10.1016/j.jcss.2016.03.005`; `arXiv:1407.5425`), including explicit formal
repairs `[LLSW14-E1]` and `[LLSW14-E2]` and direct bridges to the repository's NOF and
information-theoretic infrastructure:

1. **Private-Coin `k`-Party NOF Model & Proposition 3 (`Section 1`):**
   - Defines `PrivCoinNOFProtocol k X` over `MultipartyNOFAndLSProtocolCore.{NOFDomain, NOFView,
     nofViewOf}`, supporting adaptive transcript-dependent speaker schedules and independent private
     coins via `Dinur23HellingerAndMissingElementCore.piProbDist`.
   - Defines `IsDeltaErrorNOF`, `infoCost`, and `avgInfoCost`, proving **`Proposition 3`**
     (`prop3_infoCost_le_commCost`, `prop3_avgInfoCost_le_commCost`: `0 ≤ IC ≤ C`) via
     `Dinur23HellingerAndMissingElementCore.{mutualInfo2_nonneg, mutualInfo2_le_entropy2_snd,
     entropy2_bits_le, mutualInfo2_eq_entropy2_sub_condEntropy2, condEntropy2_nonneg}`.
   - Embeds every deterministic `DegreeKThresholdAndCCProofCore.NOFProtocol k X Bool` into a
     `0`-error `PrivCoinNOFProtocol k X` of identical cost (`detNOFToPrivCoinNOF`), and anchors
     `AND_3` to `BNS92SharpnessAndWitnessTheorem.{and3PrivateProtocol, and3PublicProtocol}`.
2. **Product Factorization (`Lemma 7`) & Cut-and-Paste (`Lemma 8`, `Section 2`):**
   - Proves **`Lemma 7`** (`lemma7_nof_transcript_product`):
     `(Π.transcriptDist z).p τ = ∏ j : Fin k, Π.partyProb j (nofViewOf j z) τ`, with explicit
     `IsCylinder` / `IsCylinderIntersection` anchors (`lemma7_partyProb_isCylinder`,
     `lemma7_agrees_isCylinderIntersection`).
   - Proves **`Lemma 8`** (`lemma8_odd_eq_even_hellingerVol`): `ψ(I_OZ) = ψ(I_EZ)` by
     exchanging finite products and invoking the coordinate-flip involution `flipCoord j`.
3. **Theorem 10 (`[LLSW14-E1..E2]`), `k = 1` Failure Witness, & Section 5 Upper Bound (`Section 3`):**
   - Defines `andK k`, the zero-supported product distribution family `zetaDist k j` (`ζ_j`),
     proving both support-on-zeroes (`zetaDist_supported_on_zeros`) and coordinate independence
     (`zetaDist_is_product`).
   - Proves **`[LLSW14-E2]`** (`two_pow_clog_lt_two_mul`: `2 ^ Nat.clog 2 k < 2 * k` for `2 ≤ k`,
     restoring the dropped factor `2 / 2^{⌈log_2 k⌉} > 1 / k`) and **`Theorem 10`**
     (`theorem10_andK_infoCost_lb_sharp`, `theorem10_andK_infoCost_lb`, with explicit
     **`[LLSW14-E1]`** guard `hk : 2 ≤ k`):
     `log_2(e) · (1 - 2 √(δ (1 - δ))) / (k^2 · 4^{k - 1}) ≤ IC_{η, δ}(AND_k)`.
   - Proves **`[LLSW14-E1]` necessity** (`theorem10_k1_counterexample`): at `k = 1`, `ζ_0` is a
     Dirac point mass on `I_0 = {0}`, forcing `I(Z; K(Z)) = 0 < log_2(e)` and `ψ(I_EZ) = 0`.
   - Constructs the exact `2`-bit `0`-error deterministic protocol `andKTwoBitProtocol k hk`
     achieving Section 5's matching upper bound `avgInfoCost = H_2(1 / 2^{k - 1}) / k`
     (`section5_andK_infoCost_ub`).
4. **Section 6 `0`-Information `AND_3` Randomness-on-the-Forehead (ROF) Protocol (`Section 4`):**
   - Formalizes the `3`-player ROF protocol (`and3ROFTranscript`, `and3ROFOut`, `and3ROFDist`),
     verifying exhaustively over all `8 × 64 = 512` states that it has exact one-sided error `1 / 2`
     (`0` error on `111`, error `1 / 2` on all `7` zero inputs), produces the exact uniform
     distribution `distToProbDist (unifDist (Fin 3 → Bool))` on every zero input, and achieves
     **exact `0` information cost** `I(X; Π(X)) = 0` under every zero-supported distribution `ζ`
     (`and3ROF_zero_info_on_any_zero_dist`), plus single-message uniformity given any other
     player's complete forehead view (`and3ROF_single_msg_uniform_decide`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LLSW14NOFAndInfoBoundTheorem

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.LLSW14AMGMKLDivergenceCore
open PNP.LLSW14HellingerVolumeCore

/-! ## Section 1: Private-Coin `k`-Party NOF Protocols, Proposition 3, & Deterministic Embedding -/

section PrivateCoinNOF

/-- **`k`-Party Fixed-Length Private-Coin NOF Protocol (`PrivCoinNOFProtocol`):**
`k` players with inputs `z : NOFDomain k X` hold independent private coins `r_i ∼ coinDist i`.
At round `t : Fin C` with prior transcript prefix `pref : Fin t → Bool`, speaker `owner t pref`
broadcasts a bit depending solely on its forehead view `nofViewOf (owner t pref) z`, its own
private coin, and `pref`; the final output `out τ` is determined by the full `C`-bit transcript. -/
structure PrivCoinNOFProtocol (k : Nat) (X : Fin k → Type) where
  -- Fixed transcript length (worst-case communication cost in bits).
  C : Nat
  -- Private coin domain for each player `i : Fin k`.
  PrivCoin : Fin k → Type
  -- Fintype witness for each player's private coin space.
  [privCoinFintype : ∀ i, Fintype (PrivCoin i)]
  -- Nonemptiness witness for each player's private coin space.
  [privCoinNonempty : ∀ i, Nonempty (PrivCoin i)]
  -- Independent private coin distribution for each player `i : Fin k`.
  coinDist : ∀ i, ProbDist (PrivCoin i)
  -- Adaptive speaker schedule: player owning round `t` given transcript prefix `pref`.
  owner : (t : Fin C) → (Fin t → Bool) → Fin k
  -- Next-bit function depending only on prefix `pref`, speaker's forehead view, and private coin.
  step : (t : Fin C) → (pref : Fin t → Bool) →
    NOFView k X (owner t pref) → PrivCoin (owner t pref) → Bool
  -- Final Boolean outcome read from the full `C`-bit transcript.
  out : (Fin C → Bool) → Bool

attribute [instance] PrivCoinNOFProtocol.privCoinFintype PrivCoinNOFProtocol.privCoinNonempty

/-- Prefix transcript generated in rounds `0, ..., m - 1` (`m ≤ prot.C`) on input `z` and
private coins `r`. -/
def PrivCoinNOFProtocol.evalPrefix {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (z : NOFDomain k X) (r : ∀ i, prot.PrivCoin i) :
    (m : Nat) → m ≤ prot.C → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
      let prev := prot.evalPrefix z r m (Nat.le_of_succ_le hm)
      let t : Fin prot.C := ⟨m, hm⟩
      let j : Fin k := prot.owner t prev
      let nextBit := prot.step t prev (nofViewOf j z) (r j)
      Fin.snoc prev nextBit

/-- Full `C`-bit transcript `prot(z, r) : Fin prot.C → Bool`. -/
def PrivCoinNOFProtocol.evalRun {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (z : NOFDomain k X) (r : ∀ i, prot.PrivCoin i) :
    Fin prot.C → Bool :=
  prot.evalPrefix z r prot.C le_rfl

/-- Transcript distribution `Π(z) : ProbDist (Fin prot.C → Bool)` induced by independent private
coins `piProbDist prot.PrivCoin prot.coinDist`. -/
noncomputable def PrivCoinNOFProtocol.transcriptDist {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (z : NOFDomain k X) : ProbDist (Fin prot.C → Bool) :=
  mapProbDist (prot.evalRun z) (piProbDist prot.PrivCoin prot.coinDist)

/-- A `PrivCoinNOFProtocol` is a `δ`-error protocol for `f : NOFDomain k X → Bool` if on every
input `z`, `Pr[Π_out(z) = f(z)] ≥ 1 - δ`. -/
def IsDeltaErrorNOF {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (f : NOFDomain k X → Bool) (δ : ℝ) : Prop :=
  ∀ z : NOFDomain k X, 1 - δ ≤ probEvent (prot.transcriptDist z) (fun τ => prot.out τ = f z)

/-- External information cost `I(Z; Π(Z))` (in bits, base `2`) of `prot` under input distribution
`ζ : ProbDist (NOFDomain k X)`. -/
noncomputable def infoCost {k : Nat} {X : Fin k → Type} [∀ i, Fintype (X i)]
    (prot : PrivCoinNOFProtocol k X) (ζ : ProbDist (NOFDomain k X)) : ℝ :=
  mutualInfo2 (jointProbDist ζ prot.transcriptDist)

/-- Average information cost `E_{j ∼ Unif(Fin m)}[I(Z; Π(Z)) | Z ∼ η j]` with respect to a
collection of `m` input distributions `η` (`LLSW14` Section 2). -/
noncomputable def avgInfoCost {k m : Nat} {X : Fin k → Type} [∀ i, Fintype (X i)]
    (prot : PrivCoinNOFProtocol k X) (η : Fin m → ProbDist (NOFDomain k X)) : ℝ :=
  (∑ j : Fin m, infoCost prot (η j)) / (m : ℝ)

/-- **`LLSW14` Proposition 3 (Single-Distribution Form):**
For every `k`-party private-coin NOF protocol `prot` and input distribution `ζ`,
`0 ≤ I(Z; Π(Z)) ≤ H_2(Π(Z)) ≤ prot.C`. -/
theorem prop3_infoCost_le_commCost {k : Nat} {X : Fin k → Type} [∀ i, Fintype (X i)]
    (prot : PrivCoinNOFProtocol k X) (ζ : ProbDist (NOFDomain k X)) :
    0 ≤ infoCost prot ζ ∧
    infoCost prot ζ = entropy2 (sndMarginal (jointProbDist ζ prot.transcriptDist)) -
      condEntropy2 (swapProbDist (jointProbDist ζ prot.transcriptDist)) ∧
    infoCost prot ζ ≤ (prot.C : ℝ) := by
  let J := jointProbDist ζ prot.transcriptDist
  have hnn : 0 ≤ infoCost prot ζ := mutualInfo2_nonneg J
  have heq : infoCost prot ζ = entropy2 (sndMarginal J) - condEntropy2 (swapProbDist J) := by
    unfold infoCost
    rw [← mutualInfo2_swap J, mutualInfo2_eq_entropy2_sub_condEntropy2]
    rfl
  have hcond_nn : 0 ≤ condEntropy2 (swapProbDist J) := condEntropy2_nonneg _
  have hle_ent : infoCost prot ζ ≤ entropy2 (sndMarginal J) := mutualInfo2_le_entropy2_snd J
  have hent_le : entropy2 (sndMarginal J) ≤ (prot.C : ℝ) := entropy2_bits_le (sndMarginal J)
  exact ⟨hnn, heq, le_trans hle_ent hent_le⟩

/-- **`LLSW14` Proposition 3 (Average-Collection Form):**
For every collection `η` of `m ≥ 1` distributions, `0 ≤ avgInfoCost prot η ≤ prot.C`. -/
theorem prop3_avgInfoCost_le_commCost {k m : Nat} (hm : 1 ≤ m) {X : Fin k → Type}
    [∀ i, Fintype (X i)] (prot : PrivCoinNOFProtocol k X)
    (η : Fin m → ProbDist (NOFDomain k X)) :
    0 ≤ avgInfoCost prot η ∧ avgInfoCost prot η ≤ (prot.C : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  unfold avgInfoCost
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (prop3_infoCost_le_commCost prot (η j)).1)
    hm_pos.le, ?_⟩
  have hsum_le : ∑ j : Fin m, infoCost prot (η j) ≤ (m : ℝ) * (prot.C : ℝ) := by
    calc ∑ j : Fin m, infoCost prot (η j)
        ≤ ∑ _j : Fin m, (prot.C : ℝ) :=
          Finset.sum_le_sum fun j _ => (prop3_infoCost_le_commCost prot (η j)).2.2
      _ = (m : ℝ) * (prot.C : ℝ) := by simp
  exact (div_le_iff₀ hm_pos).mpr (by linarith)

/-- Walk a deterministic `DegreeKThresholdAndCCProofCore.NOFProtocol` along a transcript prefix. -/
def walkNOF {k : Nat} {X : Fin k → Type} {α : Type} :
    PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X α → List Bool →
      PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X α
  | .leaf a, _ => .leaf a
  | π, [] => π
  | .speak _ _ l r, b :: bs => walkNOF (if b then r else l) bs

/-- `walkNOF` on the empty list is the identity. -/
@[simp] theorem walkNOF_nil {k : Nat} {X : Fin k → Type} {α : Type}
    (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X α) :
    walkNOF π [] = π := by
  cases π <;> rfl

/-- `walkNOF` distributes over appending a single bit. -/
theorem walkNOF_append_singleton {k : Nat} {X : Fin k → Type} {α : Type} :
    ∀ (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X α) (bs : List Bool) (b : Bool),
      walkNOF π (bs ++ [b]) = walkNOF (walkNOF π bs) [b]
  | .leaf _, _, _ => by simp [walkNOF]
  | .speak _ _ _ _, [], _ => rfl
  | .speak _ _ l r, c :: cs, b => by
      simp only [List.cons_append, walkNOF]
      exact walkNOF_append_singleton (if c then r else l) cs b

-- Helper: extract `(speaker, bitFunction)` at a prefix node without dependent match casts.
private def detNOFStepOf {k : Nat} (hk : 1 ≤ k) {X : Fin k → Type}
    (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X Bool) (bs : List Bool) :
    (j : Fin k) × (NOFView k X j → Bool) :=
  match walkNOF π bs with
  | .leaf _ => ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩, fun _ => false⟩
  | .speak j f _ _ => ⟨j, f⟩

-- Helper: read leaf value (defaulting to `false` on non-leaf nodes).
private def detNOFLeafVal {k : Nat} {X : Fin k → Type} :
    PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X Bool → Bool
  | .leaf a => a
  | .speak _ _ _ _ => false

/-- Embed any deterministic `DegreeKThresholdAndCCProofCore.NOFProtocol k X Bool` (`1 ≤ k`) into a
`0`-error `PrivCoinNOFProtocol k X` of identical cost `π.cost`. -/
noncomputable def detNOFToPrivCoinNOF {k : Nat} (hk : 1 ≤ k) {X : Fin k → Type}
    (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X Bool) : PrivCoinNOFProtocol k X where
  C := π.cost
  PrivCoin _ := Unit
  coinDist _ := diracProbDist ()
  owner _ pref := (detNOFStepOf hk π (List.ofFn pref)).1
  step _ pref v _ := (detNOFStepOf hk π (List.ofFn pref)).2 v
  out τ := detNOFLeafVal (walkNOF π (List.ofFn τ))

private theorem list_ofFn_snoc {n : Nat} {α : Type*} (f : Fin n → α) (a : α) :
    List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi1) with hlt | rfl
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      have hcast : (⟨i, hi1⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, hlt⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
    · rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
      have hlast : (⟨i, hi1⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [hlast, Fin.snoc_last]
      simp

private theorem walkNOF_det_evalPrefix {k : Nat} (hk : 1 ≤ k) {X : Fin k → Type}
    (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X Bool) (z : NOFDomain k X)
    (r : ∀ i, (detNOFToPrivCoinNOF hk π).PrivCoin i) :
    ∀ (m : Nat) (hm : m ≤ π.cost),
      let sub := walkNOF π (List.ofFn ((detNOFToPrivCoinNOF hk π).evalPrefix z r m hm))
      sub.eval z = π.eval z ∧ sub.cost + m ≤ π.cost
  | 0, _ => by
      simp [PrivCoinNOFProtocol.evalPrefix]
  | m + 1, hm => by
      have ih := walkNOF_det_evalPrefix hk π z r m (Nat.le_of_succ_le hm)
      set prev := (detNOFToPrivCoinNOF hk π).evalPrefix z r m (Nat.le_of_succ_le hm)
      set sub := walkNOF π (List.ofFn prev)
      have hsub_eval : sub.eval z = π.eval z := ih.1
      have hsub_cost : sub.cost + m ≤ π.cost := ih.2
      dsimp only [PrivCoinNOFProtocol.evalPrefix]
      rw [list_ofFn_snoc, walkNOF_append_singleton]
      change (walkNOF sub [(detNOFToPrivCoinNOF hk π).step ⟨m, hm⟩ prev _ _]).eval z = π.eval z ∧
        (walkNOF sub [(detNOFToPrivCoinNOF hk π).step ⟨m, hm⟩ prev _ _]).cost + (m + 1) ≤ π.cost
      cases hsub : sub with
      | leaf a =>
          rw [hsub] at hsub_eval
          simp only [walkNOF, PNP.DegreeKThresholdAndCCProofCore.NOFProtocol.eval,
            PNP.DegreeKThresholdAndCCProofCore.NOFProtocol.cost] at hsub_eval ⊢
          exact ⟨hsub_eval, by omega⟩
      | speak j f l r' =>
          have hbit : (detNOFToPrivCoinNOF hk π).step ⟨m, hm⟩ prev
              (nofViewOf ((detNOFToPrivCoinNOF hk π).owner ⟨m, hm⟩ prev) z)
              (r ((detNOFToPrivCoinNOF hk π).owner ⟨m, hm⟩ prev)) = f (nofViewOf j z) := by
            unfold detNOFToPrivCoinNOF detNOFStepOf
            dsimp only
            change (match walkNOF π (List.ofFn prev) with
              | .leaf _ => (⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩, fun _ => false⟩ :
                  (j : Fin k) × (NOFView k X j → Bool))
              | .speak j f _ _ => ⟨j, f⟩).2 (nofViewOf _ z) = f (nofViewOf j z)
            have hsub' : walkNOF π (List.ofFn prev) = .speak j f l r' := hsub
            rw [hsub']
          rw [hbit]
          rw [hsub] at hsub_eval hsub_cost
          unfold nofViewOf
          simp only [walkNOF, walkNOF_nil, PNP.DegreeKThresholdAndCCProofCore.NOFProtocol.eval,
            PNP.DegreeKThresholdAndCCProofCore.NOFProtocol.cost] at hsub_eval hsub_cost ⊢
          cases hf : f (fun i _ => z i)
          · simp only [hf, Bool.false_eq_true, ↓reduceIte, walkNOF_nil] at hsub_eval ⊢
            exact ⟨hsub_eval, by omega⟩
          · simp only [hf, ↓reduceIte, walkNOF_nil] at hsub_eval ⊢
            exact ⟨hsub_eval, by omega⟩

/-- Every deterministic `DegreeKThresholdAndCCProofCore.NOFProtocol k X Bool` embeds into
`PrivCoinNOFProtocol k X` with identical cost `π.cost` and `0` error. -/
theorem detNOFToPrivCoinNOF_zero_error {k : Nat} (hk : 1 ≤ k) {X : Fin k → Type}
    (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol k X Bool) :
    (detNOFToPrivCoinNOF hk π).C = π.cost ∧
    IsDeltaErrorNOF (detNOFToPrivCoinNOF hk π) π.eval 0 := by
  classical
  refine ⟨rfl, fun z => ?_⟩
  have hrun : ∀ r : ∀ i, (detNOFToPrivCoinNOF hk π).PrivCoin i,
      (detNOFToPrivCoinNOF hk π).out ((detNOFToPrivCoinNOF hk π).evalRun z r) = π.eval z := by
    intro r
    have h := walkNOF_det_evalPrefix hk π z r π.cost le_rfl
    set sub := walkNOF π (List.ofFn ((detNOFToPrivCoinNOF hk π).evalRun z r))
    have hsub_eval : sub.eval z = π.eval z := h.1
    have hsub_cost : sub.cost + π.cost ≤ π.cost := h.2
    cases hsub : sub with
    | leaf a =>
        rw [hsub] at hsub_eval
        change detNOFLeafVal sub = π.eval z
        rw [hsub]
        exact hsub_eval
    | speak _ _ l r' =>
        rw [hsub] at hsub_cost
        simp only [PNP.DegreeKThresholdAndCCProofCore.NOFProtocol.cost] at hsub_cost
        omega
  have hprob1 : probEvent ((detNOFToPrivCoinNOF hk π).transcriptDist z)
      (fun τ => (detNOFToPrivCoinNOF hk π).out τ = π.eval z) = 1 := by
    unfold PrivCoinNOFProtocol.transcriptDist probEvent mapProbDist
    dsimp only
    have h1 : ∀ τ : Fin (detNOFToPrivCoinNOF hk π).C → Bool,
        (if (detNOFToPrivCoinNOF hk π).out τ = π.eval z then
          ∑ r : (∀ i, (detNOFToPrivCoinNOF hk π).PrivCoin i),
            if (detNOFToPrivCoinNOF hk π).evalRun z r = τ then
              (piProbDist _ (detNOFToPrivCoinNOF hk π).coinDist).p r else 0
        else 0) =
        ∑ r : (∀ i, (detNOFToPrivCoinNOF hk π).PrivCoin i),
          if (detNOFToPrivCoinNOF hk π).evalRun z r = τ then
            (piProbDist _ (detNOFToPrivCoinNOF hk π).coinDist).p r else 0 := by
      intro τ
      split_ifs with h
      · rfl
      · symm
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with heq
        · subst heq; exact absurd (hrun r) h
        · rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ r : (∀ i, (detNOFToPrivCoinNOF hk π).PrivCoin i),
        (∑ τ : Fin (detNOFToPrivCoinNOF hk π).C → Bool,
          if (detNOFToPrivCoinNOF hk π).evalRun z r = τ then
            (piProbDist _ (detNOFToPrivCoinNOF hk π).coinDist).p r else 0) =
          (piProbDist _ (detNOFToPrivCoinNOF hk π).coinDist).p r := fun r => by simp
    simp_rw [hinner]
    exact (piProbDist _ (detNOFToPrivCoinNOF hk π).coinDist).sum_one
  linarith

end PrivateCoinNOF

/-! ## Section 2: Product Factorization (`Lemma 7`) & Cut-and-Paste (`Lemma 8`) -/

section Lemma7And8

/-- Local forehead-cylinder consistency predicate: party `i` seeing view `v` and holding private
coin `r_i` agrees with every round owned by `i` in transcript `τ`. -/
def PrivCoinNOFProtocol.agrees {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (i : Fin k) (v : NOFView k X i)
    (r_i : prot.PrivCoin i) (τ : Fin prot.C → Bool) : Prop :=
  ∀ t : Fin prot.C,
    let pref : Fin t → Bool := fun j => τ ⟨j.1, j.2.trans t.isLt⟩
    (h : prot.owner t pref = i) →
    τ t = prot.step t pref (h.symm ▸ v) (h.symm ▸ r_i)

private theorem evalPrefix_eq_iff {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (z : NOFDomain k X) (r : ∀ i, prot.PrivCoin i)
    (τ : Fin prot.C → Bool) :
    ∀ (m : Nat) (hm : m ≤ prot.C),
      prot.evalPrefix z r m hm = (fun j : Fin m => τ ⟨j.1, lt_of_lt_of_le j.2 hm⟩) ↔
        ∀ t : Fin prot.C, t.1 < m →
          let pref : Fin t → Bool := fun j => τ ⟨j.1, j.2.trans t.isLt⟩
          τ t = prot.step t pref (nofViewOf (prot.owner t pref) z) (r (prot.owner t pref))
  | 0, _ => by
      constructor
      · intro _ t ht; exact absurd ht (Nat.not_lt_zero t.1)
      · intro _; funext j; exact Fin.elim0 j
  | m + 1, hm => by
      have ih := evalPrefix_eq_iff prot z r τ m (Nat.le_of_succ_le hm)
      constructor
      · intro heq t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hlast
        · have hprev : prot.evalPrefix z r m (Nat.le_of_succ_le hm) =
              fun j : Fin m => τ ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ := by
            funext j
            have hj := congrFun heq j.castSucc
            dsimp only [PrivCoinNOFProtocol.evalPrefix] at hj
            simpa [Fin.snoc_castSucc] using hj
          exact ih.mp hprev t hlt
        · have ht_eq : t = ⟨m, hm⟩ := Fin.ext hlast
          subst ht_eq
          have hlast_val := congrFun heq (Fin.last m)
          dsimp only [PrivCoinNOFProtocol.evalPrefix] at hlast_val
          rw [Fin.snoc_last] at hlast_val
          have hprev : prot.evalPrefix z r m (Nat.le_of_succ_le hm) =
              fun j : Fin m => τ ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ := by
            funext j
            have hj := congrFun heq j.castSucc
            dsimp only [PrivCoinNOFProtocol.evalPrefix] at hj
            simpa [Fin.snoc_castSucc] using hj
          rw [hprev] at hlast_val
          exact hlast_val.symm
      · intro hall
        have hprev : prot.evalPrefix z r m (Nat.le_of_succ_le hm) =
            fun j : Fin m => τ ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ :=
          ih.mpr fun t hlt => hall t (Nat.lt_succ_of_lt hlt)
        funext j
        induction j using Fin.lastCases with
        | cast j =>
            dsimp only [PrivCoinNOFProtocol.evalPrefix]
            rw [Fin.snoc_castSucc, hprev]
            rfl
        | last =>
            dsimp only [PrivCoinNOFProtocol.evalPrefix]
            rw [Fin.snoc_last, hprev]
            exact (hall ⟨m, hm⟩ (Nat.lt_succ_self m)).symm

/-- Global transcript equality `prot.evalRun z r = τ` is equivalent to every player `i : Fin k`
agreeing locally on its forehead view `nofViewOf i z`. -/
theorem PrivCoinNOFProtocol.evalRun_eq_iff {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (z : NOFDomain k X) (r : ∀ i, prot.PrivCoin i)
    (τ : Fin prot.C → Bool) :
    prot.evalRun z r = τ ↔ ∀ i : Fin k, prot.agrees i (nofViewOf i z) (r i) τ := by
  have h := evalPrefix_eq_iff prot z r τ prot.C le_rfl
  have heq : (fun j : Fin prot.C => τ ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩) = τ := by
    funext ⟨j, hj⟩; rfl
  rw [heq] at h
  change prot.evalRun z r = τ ↔ _ at h
  rw [h]
  constructor
  · intro hall i t
    dsimp only [PrivCoinNOFProtocol.agrees]
    intro hown
    subst hown
    exact hall t t.isLt
  · intro hparties t _
    exact hparties (prot.owner t _) t rfl

/-- Local NOF cylinder factor `q_j(τ; z^{-j})`: probability over player `j`'s private coin that
player `j` agrees with every bit it owns in transcript `τ`. -/
noncomputable def PrivCoinNOFProtocol.partyProb {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (j : Fin k) (v : NOFView k X j)
    (τ : Fin prot.C → Bool) : ℝ := by
  classical
  exact probEvent (prot.coinDist j) (fun r_j => prot.agrees j v r_j τ)

/-- **`LLSW14` Lemma 7 (NOF Transcript Product Factorization):**
For every `k`-party private-coin NOF protocol `prot`, input `z : NOFDomain k X`, and transcript
`τ : Fin prot.C → Bool`,
`Pr[Π(z) = τ] = ∏_{j : Fin k} q_j(τ; z^{-j})`. -/
theorem lemma7_nof_transcript_product {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (z : NOFDomain k X) (τ : Fin prot.C → Bool) :
    (prot.transcriptDist z).p τ = ∏ j : Fin k, prot.partyProb j (nofViewOf j z) τ := by
  classical
  unfold PrivCoinNOFProtocol.transcriptDist mapProbDist piProbDist PrivCoinNOFProtocol.partyProb
    probEvent
  dsimp only
  have hterm : ∀ r : (∀ i, prot.PrivCoin i),
      (if prot.evalRun z r = τ then ∏ i : Fin k, (prot.coinDist i).p (r i) else 0) =
        ∏ i : Fin k,
          (if prot.agrees i (nofViewOf i z) (r i) τ then (prot.coinDist i).p (r i) else 0) := by
    intro r
    by_cases hrun : prot.evalRun z r = τ
    · have hall := (prot.evalRun_eq_iff z r τ).mp hrun
      simp only [hrun, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => by simp [hall i]
    · have hnot : ¬ ∀ i : Fin k, prot.agrees i (nofViewOf i z) (r i) τ :=
        fun hall => hrun ((prot.evalRun_eq_iff z r τ).mpr hall)
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      simp only [hrun, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]
  exact (Fintype.prod_sum (fun i r_i =>
    if prot.agrees i (nofViewOf i z) r_i τ then (prot.coinDist i).p r_i else 0)).symm

/-- `MultipartyNOFAndLSProtocolCore.IsCylinder` anchor for `Lemma 7`: every level set of
`z ↦ prot.partyProb j (nofViewOf j z) τ` is a `j`-cylinder. -/
theorem lemma7_partyProb_isCylinder {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (j : Fin k) (τ : Fin prot.C → Bool) (c : ℝ) :
    IsCylinder k X j (fun z => prot.partyProb j (nofViewOf j z) τ = c) :=
  ⟨fun v => prot.partyProb j v τ = c, fun _ => Iff.rfl⟩

/-- `MultipartyNOFAndLSProtocolCore.IsCylinderIntersection` anchor for `Lemma 7`: for fixed
private coins `r` and transcript `τ`, the fiber `{z | prot.evalRun z r = τ}` is a `k`-party
cylinder intersection. -/
theorem lemma7_agrees_isCylinderIntersection {k : Nat} {X : Fin k → Type}
    (prot : PrivCoinNOFProtocol k X) (r : ∀ i, prot.PrivCoin i) (τ : Fin prot.C → Bool) :
    IsCylinderIntersection k X (fun z => prot.evalRun z r = τ) := by
  refine ⟨fun j z => prot.agrees j (nofViewOf j z) (r j) τ,
    fun j => ⟨fun v => prot.agrees j v (r j) τ, fun _ => Iff.rfl⟩,
    fun z => prot.evalRun_eq_iff z r τ⟩

/-- Flipping coordinate `j` preserves player `j`'s forehead view `nofViewOf j`. -/
theorem nofViewOf_flipCoord {k : Nat} (j : Fin k) (z : Fin k → Bool) :
    nofViewOf (X := fun _ => Bool) j (flipCoord j z) = nofViewOf (X := fun _ => Bool) j z := by
  funext i hij
  simp [nofViewOf, flipCoord, hij]

/-- **`LLSW14` Lemma 8 (Cut-and-Paste for Hellinger Volume):**
For every `k ≥ 1` and every `k`-party private-coin NOF protocol `prot` on Boolean inputs
`{0, 1}^k`, `ψ(I_OZ) = ψ(I_EZ)`. -/
theorem lemma8_odd_eq_even_hellingerVol {k : Nat} (hk : 1 ≤ k)
    (prot : PrivCoinNOFProtocol k (fun _ => Bool)) :
    hellingerVolSet prot.transcriptDist (allOddZeroSet k) =
      hellingerVolSet prot.transcriptDist (allEvenZeroSet k) := by
  have : Nonempty (Fin k) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩⟩
  have hcard_eq : (allOddZeroSet k).card = (allEvenZeroSet k).card := by
    rw [allOddZeroSet, oddZeroSet_card Finset.univ_nonempty, allEvenZeroSet_card hk]
  unfold hellingerVolSet geomMeanSet
  rw [hcard_eq]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  calc ∏ v ∈ allOddZeroSet k, (prot.transcriptDist v).p τ
      = ∏ v ∈ allOddZeroSet k, ∏ j : Fin k, prot.partyProb j (nofViewOf j v) τ :=
        Finset.prod_congr rfl fun v _ => lemma7_nof_transcript_product prot v τ
    _ = ∏ j : Fin k, ∏ v ∈ allOddZeroSet k, prot.partyProb j (nofViewOf j v) τ :=
        Finset.prod_comm
    _ = ∏ j : Fin k, ∏ u ∈ allEvenZeroSet k, prot.partyProb j (nofViewOf j u) τ := by
        refine Finset.prod_congr rfl fun j _ => ?_
        refine Finset.prod_bij (fun v _ => flipCoord j v) ?_ ?_ ?_ ?_
        · intro v hv
          have hmod := (Finset.mem_filter.mp hv).2
          have hflip := zeroCount_flipCoord (Finset.mem_univ j) v
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro v₁ _ v₂ _ heq
          have h := congrArg (flipCoord j) heq
          simpa [flipCoord_involutive] using h
        · intro u hu
          have hmod := (Finset.mem_filter.mp hu).2
          have hflip := zeroCount_flipCoord (Finset.mem_univ j) u
          exact ⟨flipCoord j u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
            flipCoord_involutive j u⟩
        · intro v _
          rw [nofViewOf_flipCoord]
    _ = ∏ u ∈ allEvenZeroSet k, ∏ j : Fin k, prot.partyProb j (nofViewOf j u) τ :=
        Finset.prod_comm
    _ = ∏ u ∈ allEvenZeroSet k, (prot.transcriptDist u).p τ :=
        Finset.prod_congr rfl fun u _ => (lemma7_nof_transcript_product prot u τ).symm

end Lemma7And8

/-! ## Section 3: `Theorem 10` (`[LLSW14-E1..E2]`), `k = 1` Witness, & Section 5 Upper Bound -/

section Theorem10AndSection5

/-- The `k`-party Boolean conjunction `AND_k : (Fin k → Bool) → Bool`. -/
def andK (k : Nat) (z : Fin k → Bool) : Bool :=
  (List.finRange k).all (fun j => z j)

/-- Characterization of `andK k z = true`. -/
theorem andK_eq_true_iff {k : Nat} (z : Fin k → Bool) :
    andK k z = true ↔ ∀ j : Fin k, z j = true := by
  simp [andK, List.all_eq_true]

/-- All-ones input vector `1^k : Fin k → Bool`. -/
def allOnes (k : Nat) : Fin k → Bool := fun _ => true

/-- `andK k (allOnes k) = true`. -/
theorem andK_allOnes (k : Nat) : andK k (allOnes k) = true :=
  (andK_eq_true_iff _).mpr fun _ => rfl

/-- Any input `u ≠ allOnes k` satisfies `andK k u = false`. -/
theorem andK_eq_false_of_ne_allOnes {k : Nat} {u : Fin k → Bool} (hu : u ≠ allOnes k) :
    andK k u = false := by
  cases h : andK k u with
  | false => rfl
  | true =>
      exfalso
      apply hu
      funext j
      exact (andK_eq_true_iff u).mp h j

/-- `allOnes k` has `0` zeros, hence belongs to `allEvenZeroSet k`. -/
theorem allOnes_mem_allEvenZeroSet (k : Nat) : allOnes k ∈ allEvenZeroSet k :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [zeroCount, allOnes]⟩

/-- Helper witness that `coordZeroSet k j` is nonempty. -/
theorem coordZeroSet_nonempty {k : Nat} (j : Fin k) : (coordZeroSet k j).Nonempty :=
  ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Input distribution `ζ_j`: uniform over `I_j = {z ∈ {0,1}^k | z_j = 0}` (`LLSW14` Section 5). -/
noncomputable def zetaDist (k : Nat) (j : Fin k) : ProbDist (Fin k → Bool) :=
  unifSubsetProbDist (coordZeroSet k j) (coordZeroSet_nonempty j)

/-- Section 5 Remark property 1: `ζ_j` is supported strictly on zeroes of `AND_k`. -/
theorem zetaDist_supported_on_zeros {k : Nat} (j : Fin k) {z : Fin k → Bool}
    (hz : 0 < (zetaDist k j).p z) : andK k z = false := by
  unfold zetaDist unifSubsetProbDist at hz
  dsimp only at hz
  by_cases hmem : z ∈ coordZeroSet k j
  · have hzj : z j = false := (Finset.mem_filter.mp hmem).2
    refine andK_eq_false_of_ne_allOnes fun heq => ?_
    have := congrFun heq j
    simp [allOnes, hzj] at this
  · simp [hmem] at hz

/-- Section 5 Remark property 2: under `ζ_j`, coordinates are mutually independent (`Dirac false`
at `j` and `Unif Bool` at every `i ≠ j`). -/
theorem zetaDist_is_product {k : Nat} (j : Fin k) (z : Fin k → Bool) :
    (zetaDist k j).p z =
      ∏ i : Fin k, (if i = j then diracProbDist false else unifProbDist Bool).p (z i) := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j
  unfold zetaDist unifSubsetProbDist
  dsimp only
  rw [coordZeroSet_card j]
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun i : Fin k => (if i = j then diracProbDist false else unifProbDist Bool).p (z i))
    (Finset.mem_univ j)
  rw [← hsplit]
  have herase : ∏ i ∈ Finset.univ.erase j,
      (if i = j then diracProbDist false else unifProbDist Bool).p (z i) =
      ((2 : ℝ) ^ (k - 1))⁻¹ := by
    have hcongr : ∏ i ∈ Finset.univ.erase j,
        (if i = j then diracProbDist false else unifProbDist Bool).p (z i) =
        ∏ _i ∈ Finset.univ.erase j, (2 : ℝ)⁻¹ := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hij, unifProbDist]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, inv_pow]
  rw [herase]
  simp only [↓reduceIte, diracProbDist, coordZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hz : z j <;> simp [hz]

/-- **`[LLSW14-E2]` Restored `⌈log_2 k⌉` Factor:**
For every `k ≥ 2`, `2 ^ Nat.clog 2 k < 2 * k`, hence `1 / k < 2 / 2 ^ Nat.clog 2 k`. -/
theorem two_pow_clog_lt_two_mul {k : Nat} (hk : 2 ≤ k) :
    2 ^ Nat.clog 2 k < 2 * k ∧ (1 : ℝ) / (k : ℝ) < 2 / ((2 : ℝ) ^ Nat.clog 2 k) := by
  have hlt1 : 1 < k := by omega
  have hclog_pos : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide : 1 < 2) hlt1
  have hprev : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlt1
  have hnat : 2 ^ Nat.clog 2 k < 2 * k := by
    calc 2 ^ Nat.clog 2 k = 2 ^ (Nat.clog 2 k - 1 + 1) := by rw [Nat.sub_add_cancel hclog_pos]
      _ = 2 * 2 ^ (Nat.clog 2 k - 1) := pow_succ' 2 _
      _ < 2 * k := by omega
  refine ⟨hnat, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 k := by positivity
  have hnatR : ((2 : ℝ) ^ Nat.clog 2 k) < 2 * (k : ℝ) := by exact_mod_cast hnat
  rw [div_lt_div_iff₀ hk_pos hpow_pos]
  linarith

/-- **`LLSW14` Theorem 10 (Sharp `Nat.clog 2 k` Form, with `[LLSW14-E1]` guard `2 ≤ k`):**
For every `k ≥ 2`, `0 ≤ δ ≤ 1 / 2`, and `δ`-error `k`-party private-coin NOF protocol `prot` for
`AND_k`:
`log_2(e) · (1 - 2 √(δ (1 - δ))) · (2 / (k · 2^{⌈log_2 k⌉} · 4^{k - 1})) ≤ avgInfoCost prot (zetaDist k)`. -/
theorem theorem10_andK_infoCost_lb_sharp {k : Nat} (hk : 2 ≤ k) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (prot : PrivCoinNOFProtocol k (fun _ => Bool))
    (herr : IsDeltaErrorNOF prot (andK k) δ) :
    Real.logb 2 (Real.exp 1) * (1 - 2 * Real.sqrt (δ * (1 - δ))) *
        (2 / ((k : ℝ) * (2 : ℝ) ^ Nat.clog 2 k * (4 : ℝ) ^ (k - 1))) ≤
      avgInfoCost prot (zetaDist k) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloge : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  -- Step 1: Lemma 3 on each `I_j` (`|I_j| = 2^{k-1}`) averaged over `j : Fin k`.
  have hstep1 :
      (∑ j : Fin k, hellingerVolSet prot.transcriptDist (coordZeroSet k j)) /
          ((k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.log 2) ≤
        avgInfoCost prot (zetaDist k) := by
    unfold avgInfoCost
    have hsum_le :
        (∑ j : Fin k, hellingerVolSet prot.transcriptDist (coordZeroSet k j)) /
            ((2 : ℝ) ^ (k - 1) * Real.log 2) ≤
          ∑ j : Fin k, infoCost prot (zetaDist k j) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hlem3 := lemma3_hellingerVolSet_le_mutualInfo2 (coordZeroSet k j)
        (coordZeroSet_nonempty j) prot.transcriptDist
      have hcardR : ((coordZeroSet k j).card : ℝ) = (2 : ℝ) ^ (k - 1) := by
        rw [coordZeroSet_card j]; norm_cast
      rw [hcardR] at hlem3
      exact hlem3
    have hdiv := div_le_div_of_nonneg_right hsum_le hk_pos.le
    have hlhs :
        (∑ j : Fin k, hellingerVolSet prot.transcriptDist (coordZeroSet k j)) /
            ((2 : ℝ) ^ (k - 1) * Real.log 2) / (k : ℝ) =
          (∑ j : Fin k, hellingerVolSet prot.transcriptDist (coordZeroSet k j)) /
            ((k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.log 2) := by ring
    rwa [hlhs] at hdiv
  -- Step 2: Lemma 6 + Lemma 8 (`ψ(I_OZ) = ψ(I_EZ)`).
  have hlem6 := lemma6_oddZeros_sum_ge hk1 prot.transcriptDist
  have hlem8 := lemma8_odd_eq_even_hellingerVol hk1 prot
  -- Step 3: Lemma 9 on `I_EZ` (`|I_EZ| = 2^{k-1} ≥ 2` using `2 ≤ k`, `v = allOnes k`, `T = out = true`).
  have hcard_ez : (allEvenZeroSet k).card = 2 ^ (k - 1) := allEvenZeroSet_card hk1
  have ht_ge2 : 2 ≤ (allEvenZeroSet k).card := by
    rw [hcard_ez]
    have h1 : 1 ≤ k - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) h1
  have hv_prob : 1 - δ ≤ probEvent (prot.transcriptDist (allOnes k)) (fun τ => prot.out τ = true) := by
    simpa [andK_allOnes] using herr (allOnes k)
  have hu_prob : ∀ u ∈ allEvenZeroSet k, u ≠ allOnes k →
      probEvent (prot.transcriptDist u) (fun τ => prot.out τ = true) ≤ δ := by
    intro u _ hne
    have hf : andK k u = false := andK_eq_false_of_ne_allOnes hne
    have hfalse : 1 - δ ≤ probEvent (prot.transcriptDist u) (fun τ => prot.out τ = false) := by
      simpa [hf] using herr u
    have hcompl : probEvent (prot.transcriptDist u) (fun τ => prot.out τ = false) =
        1 - probEvent (prot.transcriptDist u) (fun τ => prot.out τ = true) := by
      rw [← probEvent_not (prot.transcriptDist u) (fun τ => prot.out τ = true)]
      unfold probEvent
      refine Finset.sum_congr rfl fun τ _ => by cases prot.out τ <;> simp
    linarith
  have hlem9 := lemma9_distinguishing_event_lb prot.transcriptDist ht_ge2
    (allOnes_mem_allEvenZeroSet k) (fun τ => prot.out τ = true) hδ0 hδhalf hv_prob hu_prob
  have hcard_ezR : ((allEvenZeroSet k).card : ℝ) = (2 : ℝ) ^ (k - 1) := by
    rw [hcard_ez]; norm_cast
  rw [hcard_ezR] at hlem9
  -- Combine Steps 1–3.
  have h4pow : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) = (4 : ℝ) ^ (k - 1) := by
    rw [← mul_pow]; norm_num
  have hden_pos : 0 < (k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.log 2 := by positivity
  have hcomb :
      (2 - 4 * Real.sqrt (δ * (1 - δ))) /
          ((k : ℝ) * (2 : ℝ) ^ Nat.clog 2 k * (4 : ℝ) ^ (k - 1) * Real.log 2) ≤
        (∑ j : Fin k, hellingerVolSet prot.transcriptDist (coordZeroSet k j)) /
          ((k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.log 2) := by
    have hnum : (2 - 4 * Real.sqrt (δ * (1 - δ))) / ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ Nat.clog 2 k) ≤
        ∑ j : Fin k, hellingerVolSet prot.transcriptDist (coordZeroSet k j) := by
      have hdiv9 := div_le_div_of_nonneg_right hlem9 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 k)
      rw [div_div] at hdiv9
      rw [hlem8] at hlem6
      exact le_trans hdiv9 hlem6
    have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
    have hrew :
        (2 - 4 * Real.sqrt (δ * (1 - δ))) / ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ Nat.clog 2 k) /
            ((k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.log 2) =
          (2 - 4 * Real.sqrt (δ * (1 - δ))) /
            ((k : ℝ) * (2 : ℝ) ^ Nat.clog 2 k * (4 : ℝ) ^ (k - 1) * Real.log 2) := by
      rw [div_div, ← h4pow]
      ring
    rwa [hrew] at hdiv
  have hlhs_eq :
      Real.logb 2 (Real.exp 1) * (1 - 2 * Real.sqrt (δ * (1 - δ))) *
          (2 / ((k : ℝ) * (2 : ℝ) ^ Nat.clog 2 k * (4 : ℝ) ^ (k - 1))) =
        (2 - 4 * Real.sqrt (δ * (1 - δ))) /
          ((k : ℝ) * (2 : ℝ) ^ Nat.clog 2 k * (4 : ℝ) ^ (k - 1) * Real.log 2) := by
    rw [hloge]
    ring
  rw [hlhs_eq]
  exact le_trans hcomb hstep1

/-- **`LLSW14` Theorem 10 (Printed Bound with `[LLSW14-E1]` `2 ≤ k` & `[LLSW14-E2]` Restored `1 / k`):**
For every `k ≥ 2`, `0 ≤ δ ≤ 1 / 2`, and `δ`-error `k`-party private-coin NOF protocol `prot` for
`AND_k`:
`log_2(e) · (1 - 2 √(δ (1 - δ))) / (k^2 · 4^{k - 1}) ≤ avgInfoCost prot (zetaDist k) ≤ prot.C`. -/
theorem theorem10_andK_infoCost_lb {k : Nat} (hk : 2 ≤ k) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (prot : PrivCoinNOFProtocol k (fun _ => Bool))
    (herr : IsDeltaErrorNOF prot (andK k) δ) :
    Real.logb 2 (Real.exp 1) * (1 - 2 * Real.sqrt (δ * (1 - δ))) /
        ((k : ℝ) ^ 2 * (4 : ℝ) ^ (k - 1)) ≤
      avgInfoCost prot (zetaDist k) ∧
    avgInfoCost prot (zetaDist k) ≤ (prot.C : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloge_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]; positivity
  have hfactor_nn : 0 ≤ 1 - 2 * Real.sqrt (δ * (1 - δ)) := by
    have hsq : δ * (1 - δ) ≤ (1 / 2) ^ 2 := by nlinarith
    have hle : Real.sqrt (δ * (1 - δ)) ≤ 1 / 2 := by
      calc Real.sqrt (δ * (1 - δ)) ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    linarith
  have he2 : (1 : ℝ) / (k : ℝ) ≤ 2 / (2 : ℝ) ^ Nat.clog 2 k := (two_pow_clog_lt_two_mul hk).2.le
  have hsharp := theorem10_andK_infoCost_lb_sharp hk hδ0 hδhalf prot herr
  have hmono :
      Real.logb 2 (Real.exp 1) * (1 - 2 * Real.sqrt (δ * (1 - δ))) /
          ((k : ℝ) ^ 2 * (4 : ℝ) ^ (k - 1)) ≤
        Real.logb 2 (Real.exp 1) * (1 - 2 * Real.sqrt (δ * (1 - δ))) *
          (2 / ((k : ℝ) * (2 : ℝ) ^ Nat.clog 2 k * (4 : ℝ) ^ (k - 1))) := by
    have h1 : (1 : ℝ) / ((k : ℝ) ^ 2 * (4 : ℝ) ^ (k - 1)) ≤
        2 / ((k : ℝ) * (2 : ℝ) ^ Nat.clog 2 k * (4 : ℝ) ^ (k - 1)) := by
      have hrew1 : (1 : ℝ) / ((k : ℝ) ^ 2 * (4 : ℝ) ^ (k - 1)) =
          (1 / (k : ℝ)) / ((k : ℝ) * (4 : ℝ) ^ (k - 1)) := by ring
      have hrew2 : 2 / ((k : ℝ) * (2 : ℝ) ^ Nat.clog 2 k * (4 : ℝ) ^ (k - 1)) =
          (2 / (2 : ℝ) ^ Nat.clog 2 k) / ((k : ℝ) * (4 : ℝ) ^ (k - 1)) := by ring
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_right he2 (by positivity)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hloge_pos.le hfactor_nn)
  exact ⟨le_trans hmono hsharp, (prop3_avgInfoCost_le_commCost (by omega) prot (zetaDist k)).2⟩

/-- **`[LLSW14-E1]` Necessity Witness (`k = 1` Failure of Theorem 10):**
At `k = 1`, `I_0 = {fun _ => false}` is a singleton (`|I_0| = 1`), so `zetaDist 1 0` is a Dirac
point mass, every channel `K : (Fin 1 → Bool) → ProbDist Ω` has `0` mutual information under
`zetaDist 1 0` (`0 < log_2(e)`), and `ψ(I_EZ) = 0` (`|I_EZ| = 1`). -/
theorem theorem10_k1_counterexample {Ω : Type*} [Fintype Ω]
    (K : (Fin 1 → Bool) → ProbDist Ω) :
    (coordZeroSet 1 0).card = 1 ∧
    (allEvenZeroSet 1).card = 1 ∧
    hellingerVolSet K (allEvenZeroSet 1) = 0 ∧
    mutualInfo2 (jointProbDist (zetaDist 1 0) K) = 0 ∧
    mutualInfo2 (jointProbDist (zetaDist 1 0) K) <
      Real.logb 2 (Real.exp 1) * (1 - 2 * Real.sqrt ((0 : ℝ) * (1 - 0))) /
        ((1 : ℝ) ^ 2 * (4 : ℝ) ^ (1 - 1)) := by
  have hc0 : (coordZeroSet 1 0).card = 1 := by rw [coordZeroSet_card]; norm_num
  have hcez : (allEvenZeroSet 1).card = 1 := by rw [allEvenZeroSet_card le_rfl]; norm_num
  have hez_sing : allEvenZeroSet 1 = {allOnes 1} := by
    refine (Finset.eq_singleton_iff_unique_mem.mpr ⟨allOnes_mem_allEvenZeroSet 1, fun u hu => ?_⟩)
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcez
    have h1 : allOnes 1 = w := Finset.mem_singleton.mp (hw ▸ allOnes_mem_allEvenZeroSet 1)
    have h2 : u = w := Finset.mem_singleton.mp (hw ▸ hu)
    exact h2.trans h1.symm
  have hvol0 : hellingerVolSet K (allEvenZeroSet 1) = 0 := by
    rw [hez_sing, hellingerVolSet_singleton]
  have hmi0 : mutualInfo2 (jointProbDist (zetaDist 1 0) K) = 0 := by
    have hle : mutualInfo2 (jointProbDist (zetaDist 1 0) K) ≤
        entropy2 (fstMarginal (jointProbDist (zetaDist 1 0) K)) :=
      mutualInfo2_le_entropy2_fst _
    have hge : 0 ≤ mutualInfo2 (jointProbDist (zetaDist 1 0) K) := mutualInfo2_nonneg _
    rw [fstMarginal_jointProbDist] at hle
    have hent0 : entropy2 (zetaDist 1 0) = 0 := by
      unfold entropy2 zetaDist unifSubsetProbDist
      dsimp only
      rw [hc0]
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs <;> simp
    linarith
  have hloge_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨hc0, hcez, hvol0, hmi0, ?_⟩
  rw [hmi0]
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one, zero_mul, Real.sqrt_zero, sub_zero,
    div_one]
  simpa using hloge_pos

/-- **`LLSW14` Section 5 Matching `2`-Bit `0`-Error Protocol for `AND_k` (`k ≥ 2`):**
Player `0` broadcasts `∧_{i ≠ 0} z_i`; if `true`, player `1` broadcasts `z_0`, else broadcasts `false`. -/
noncomputable abbrev andKTwoBitProtocol (k : Nat) (hk : 2 ≤ k) :
    PrivCoinNOFProtocol k (fun _ => Bool) where
  C := 2
  PrivCoin _ := Unit
  coinDist _ := diracProbDist ()
  owner t _ := if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  step t pref v _ :=
    if h0 : t.val = 0 then
      (List.finRange k).all fun i =>
        if hi : i = ⟨0, by omega⟩ then true
        else v i (by simp only [h0, ↓reduceIte]; exact hi)
    else
      if pref ⟨0, by omega⟩ then
        v ⟨0, by omega⟩ (by simp only [h0, ↓reduceIte]; exact Fin.ne_of_val_ne (by simp))
      else false
  out τ := τ ⟨0, by decide⟩ && τ ⟨1, by decide⟩

-- Helper: exact transcript bits of `andKTwoBitProtocol k hk`.
private def andKTwoBitTranscript (k : Nat) (hk : 2 ≤ k) (z : Fin k → Bool) : Fin 2 → Bool :=
  let b0 : Bool := (List.finRange k).all fun i => if i = ⟨0, by omega⟩ then true else z i
  fun t => if t.val = 0 then b0 else if b0 then z ⟨0, by omega⟩ else false

private theorem andKTwoBitProtocol_evalRun {k : Nat} (hk : 2 ≤ k) (z : Fin k → Bool)
    (r : ∀ i, (andKTwoBitProtocol k hk).PrivCoin i) :
    (andKTwoBitProtocol k hk).evalRun z r = andKTwoBitTranscript k hk z := by
  funext ⟨idx, hidx⟩
  match idx with
  | 0 =>
      dsimp only [PrivCoinNOFProtocol.evalRun, PrivCoinNOFProtocol.evalPrefix,
        andKTwoBitProtocol, andKTwoBitTranscript, nofViewOf]
      change (Fin.snoc (Fin.snoc Fin.elim0 _) _ : Fin 2 → Bool) (Fin.castSucc (Fin.last 0)) = _
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      simp only [↓reduceDIte, ↓reduceIte, dite_eq_ite]
  | 1 =>
      dsimp only [PrivCoinNOFProtocol.evalRun, PrivCoinNOFProtocol.evalPrefix,
        andKTwoBitProtocol, andKTwoBitTranscript, nofViewOf]
      change (Fin.snoc (Fin.snoc Fin.elim0 _) _ : Fin 2 → Bool) (Fin.last 1) = _
      rw [Fin.snoc_last]
      simp only [Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte]
      have h0 : (Fin.snoc Fin.elim0 ((List.finRange k).all fun i =>
          if hi : i = ⟨0, by omega⟩ then true else z i) : Fin 1 → Bool) ⟨0, by omega⟩ =
          ((List.finRange k).all fun i => if i = ⟨0, by omega⟩ then true else z i) := by
        change (Fin.snoc Fin.elim0 _ : Fin 1 → Bool) (Fin.last 0) = _
        rw [Fin.snoc_last]
        simp only [dite_eq_ite]
      rw [h0]

/-- **`LLSW14` Section 5 Exact Upper Bound (`IC_{η, 0}(AND_k) ≤ H_2(1 / 2^{k - 1}) / k`):**
`andKTwoBitProtocol k hk` has cost `2`, `0` error for `AND_k`, `0` information cost under `ζ_j`
for every `j ≠ 0`, exact information cost `H_2(1 / 2^{k - 1})` under `ζ_0`, and exact average
information cost `H_2(1 / 2^{k - 1}) / k`. -/
theorem section5_andK_infoCost_ub {k : Nat} (hk : 2 ≤ k) :
    (andKTwoBitProtocol k hk).C = 2 ∧
    IsDeltaErrorNOF (andKTwoBitProtocol k hk) (andK k) 0 ∧
    (∀ j : Fin k, j ≠ ⟨0, by omega⟩ → infoCost (andKTwoBitProtocol k hk) (zetaDist k j) = 0) ∧
    infoCost (andKTwoBitProtocol k hk) (zetaDist k ⟨0, by omega⟩) =
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy (1 / (2 : ℝ) ^ (k - 1)) ∧
    avgInfoCost (andKTwoBitProtocol k hk) (zetaDist k) =
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy (1 / (2 : ℝ) ^ (k - 1)) / (k : ℝ) := by
  classical
  have hk0 : 0 < k := by omega
  let j0 : Fin k := ⟨0, hk0⟩
  -- Deterministic transcript mass: `transcriptDist z = diracProbDist (andKTwoBitTranscript k hk z)`.
  have htd : ∀ z : Fin k → Bool,
      (andKTwoBitProtocol k hk).transcriptDist z = diracProbDist (andKTwoBitTranscript k hk z) := by
    intro z
    ext τ
    change (∑ r : (∀ i, (andKTwoBitProtocol k hk).PrivCoin i),
        if (andKTwoBitProtocol k hk).evalRun z r = τ then
          (piProbDist _ (andKTwoBitProtocol k hk).coinDist).p r else 0) =
      if τ = andKTwoBitTranscript k hk z then 1 else 0
    have huniq : ∀ r : (∀ i, (andKTwoBitProtocol k hk).PrivCoin i),
        (andKTwoBitProtocol k hk).evalRun z r = andKTwoBitTranscript k hk z :=
      fun r => andKTwoBitProtocol_evalRun hk z r
    simp_rw [huniq]
    by_cases heq : τ = andKTwoBitTranscript k hk z
    · subst heq; simp [piProbDist, diracProbDist]
    · have hne : andKTwoBitTranscript k hk z ≠ τ := Ne.symm heq
      simp [heq, hne]
  -- Exact `0`-error correctness.
  have hout : ∀ z : Fin k → Bool,
      (andKTwoBitProtocol k hk).out (andKTwoBitTranscript k hk z) = andK k z := by
    intro z
    apply Bool.eq_iff_iff.mpr
    dsimp only [andKTwoBitProtocol, andKTwoBitTranscript]
    simp only [Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, andK_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      have hall := List.all_eq_true.mp h1
      by_cases hi : i = j0
      · subst hi
        simp only [h1, ↓reduceIte] at h2
        exact h2
      · have := hall i (List.mem_finRange i)
        simpa [hi, j0] using this
    · intro hall
      have hb0 : ((List.finRange k).all fun i => if i = j0 then true else z i) = true := by
        rw [List.all_eq_true]
        intro i _
        by_cases hi : i = j0 <;> simp [hi, hall i]
      dsimp only [j0] at hb0
      refine ⟨hb0, ?_⟩
      simp only [hb0, ↓reduceIte]
      exact hall j0
  have herr : IsDeltaErrorNOF (andKTwoBitProtocol k hk) (andK k) 0 := by
    intro z
    rw [htd z]
    have h1 : probEvent (diracProbDist (andKTwoBitTranscript k hk z))
        (fun τ : Fin 2 → Bool => (andKTwoBitProtocol k hk).out τ = andK k z) = 1 := by
      unfold probEvent diracProbDist
      dsimp only
      rw [Finset.sum_eq_single (andKTwoBitTranscript k hk z)]
      · simp only [↓reduceIte]; split_ifs with h
        · rfl
        · exact absurd (hout z) h
      · intro τ _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hprob : probEvent (diracProbDist (andKTwoBitTranscript k hk z))
        (fun τ : Fin (andKTwoBitProtocol k hk).C → Bool =>
          (andKTwoBitProtocol k hk).out τ = andK k z) = 1 := by
      convert h1 using 1
    linarith
  -- Deterministic channel gives `condEntropy2 (swapProbDist (jointProbDist ζ transcriptDist)) = 0`.
  have hdet_ic : ∀ ζ : ProbDist (Fin k → Bool),
      infoCost (andKTwoBitProtocol k hk) ζ =
        entropy2 (sndMarginal (jointProbDist ζ (fun z => diracProbDist (andKTwoBitTranscript k hk z)))) := by
    intro ζ
    have hJ : jointProbDist ζ (andKTwoBitProtocol k hk).transcriptDist =
        jointProbDist ζ (fun z => diracProbDist (andKTwoBitTranscript k hk z)) := by
      congr 1; funext z; exact htd z
    have hprop := (prop3_infoCost_le_commCost (andKTwoBitProtocol k hk) ζ).2.1
    rw [hprop, hJ]
    have hcond0 : condEntropy2
        (swapProbDist (jointProbDist ζ (fun z => diracProbDist (andKTwoBitTranscript k hk z)))) = 0 := by
      unfold condEntropy2 swapProbDist sndMarginal jointProbDist
      dsimp only
      refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun z _ => ?_
      have hmarg : (∑ τ' : Fin 2 → Bool, ζ.p z * (diracProbDist (andKTwoBitTranscript k hk z)).p τ') = ζ.p z := by
        rw [← Finset.mul_sum, (diracProbDist _).sum_one, mul_one]
      rw [hmarg]
      by_cases heq : τ = andKTwoBitTranscript k hk z
      · subst heq
        simp only [diracProbDist, ↓reduceIte, mul_one]
        rcases (ζ.nonneg z).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [div_self hpos.ne', Real.logb_one, mul_zero, neg_zero]
      · simp [diracProbDist, heq]
    rw [hcond0, sub_zero]
  -- For `j ≠ 0`: `andKTwoBitTranscript k hk z = fun _ => false` on all `z ∈ coordZeroSet k j`.
  have hzero_other : ∀ j : Fin k, j ≠ j0 → infoCost (andKTwoBitProtocol k hk) (zetaDist k j) = 0 := by
    intro j hj
    rw [hdet_ic]
    let τ0 : Fin 2 → Bool := fun _ => false
    have hconst : ∀ z ∈ coordZeroSet k j, andKTwoBitTranscript k hk z = τ0 := by
      intro z hz
      have hzj : z j = false := (Finset.mem_filter.mp hz).2
      have hb0 : ((List.finRange k).all fun i => if i = j0 then true else z i) = false := by
        cases h : ((List.finRange k).all fun i => if i = j0 then true else z i) with
        | false => rfl
        | true =>
            have hall := List.all_eq_true.mp h j (List.mem_finRange j)
            simp [hj, hzj] at hall
      funext t
      unfold andKTwoBitTranscript τ0
      dsimp only [j0] at hb0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    have hdir : sndMarginal
        (jointProbDist (zetaDist k j) (fun z => diracProbDist (andKTwoBitTranscript k hk z))) =
        diracProbDist τ0 := by
      ext τ
      unfold sndMarginal jointProbDist diracProbDist
      dsimp only
      have hsub : ∑ z : Fin k → Bool,
          (zetaDist k j).p z * (if τ = andKTwoBitTranscript k hk z then (1 : ℝ) else 0) =
          ∑ z ∈ coordZeroSet k j,
          (zetaDist k j).p z * (if τ = τ0 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ (coordZeroSet k j))]
        · refine Finset.sum_congr rfl fun z hz => by rw [hconst z hz]
        · intro z _ hz; simp [zetaDist, unifSubsetProbDist, hz]
      rw [hsub, ← Finset.sum_mul]
      have hsum1 : ∑ z ∈ coordZeroSet k j, (zetaDist k j).p z = 1 := by
        have htot := (zetaDist k j).sum_one
        rw [← Finset.sum_subset (Finset.subset_univ (coordZeroSet k j))] at htot
        · exact htot
        · intro z _ hz; simp [zetaDist, unifSubsetProbDist, hz]
      rw [hsum1, one_mul]
    rw [hdir]
    unfold entropy2 diracProbDist
    dsimp only
    refine Finset.sum_eq_zero fun τ _ => by split_ifs <;> simp
  -- For `j = 0`: transcript takes `(true, false)` on the unique `z* = fun i => i ≠ 0` and `(false, false)` elsewhere.
  have hj0_ic : infoCost (andKTwoBitProtocol k hk) (zetaDist k j0) =
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy (1 / (2 : ℝ) ^ (k - 1)) := by
    rw [hdet_ic]
    let zStar : Fin k → Bool := fun i => decide (i ≠ j0)
    let τT : Fin 2 → Bool := fun t => decide (t.val = 0)
    let τF : Fin 2 → Bool := fun _ => false
    have hτ_ne : τT ≠ τF := fun h => by
      have := congrFun h ⟨0, by decide⟩
      simp [τT, τF] at this
    have hzStar_mem : zStar ∈ coordZeroSet k j0 := by
      simp [coordZeroSet, zStar]
    have htrans_j0 : ∀ z ∈ coordZeroSet k j0,
        andKTwoBitTranscript k hk z = if z = zStar then τT else τF := by
      intro z hz
      have hz0 : z j0 = false := (Finset.mem_filter.mp hz).2
      by_cases heq : z = zStar
      · subst heq
        simp only [↓reduceIte]
        have hb0 : ((List.finRange k).all fun i => if i = j0 then true else zStar i) = true := by
          rw [List.all_eq_true]
          intro i _
          by_cases hi : i = j0 <;> simp [hi, zStar]
        funext ⟨idx, hidx⟩
        unfold andKTwoBitTranscript τT
        dsimp only
        rw [hb0]
        match idx with
        | 0 => rfl
        | 1 => simp [zStar, j0]
      · simp only [heq, ↓reduceIte]
        have hb0 : ((List.finRange k).all fun i => if i = j0 then true else z i) = false := by
          cases h : ((List.finRange k).all fun i => if i = j0 then true else z i) with
          | false => rfl
          | true =>
              exfalso
              apply heq
              funext i
              by_cases hi : i = j0
              · subst hi; simp [hz0, zStar]
              · have hall := List.all_eq_true.mp h i (List.mem_finRange i)
                simp [hi, zStar] at hall ⊢
                exact hall
        funext t
        unfold andKTwoBitTranscript τF
        dsimp only [j0] at hb0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
    let M : ProbDist (Fin 2 → Bool) :=
      sndMarginal (jointProbDist (zetaDist k j0) (fun z => diracProbDist (andKTwoBitTranscript k hk z)))
    let p : ℝ := 1 / (2 : ℝ) ^ (k - 1)
    have hM_val : ∀ τ : Fin 2 → Bool, M.p τ = if τ = τT then p else if τ = τF then 1 - p else 0 := by
      intro τ
      unfold M sndMarginal jointProbDist
      dsimp only
      rw [← Finset.sum_subset (Finset.subset_univ (coordZeroSet k j0))]
      · have hsplit := Finset.add_sum_erase (coordZeroSet k j0)
          (fun z => (zetaDist k j0).p z * (diracProbDist (andKTwoBitTranscript k hk z)).p τ)
          hzStar_mem
        rw [← hsplit]
        have hfirst : (zetaDist k j0).p zStar *
            (diracProbDist (andKTwoBitTranscript k hk zStar)).p τ =
            if τ = τT then p else 0 := by
          rw [htrans_j0 zStar hzStar_mem]
          simp only [↓reduceIte, zetaDist, unifSubsetProbDist, hzStar_mem, coordZeroSet_card j0,
            diracProbDist, p]
          split_ifs <;> simp [one_div]
        have hrest : ∑ z ∈ (coordZeroSet k j0).erase zStar,
            (zetaDist k j0).p z * (diracProbDist (andKTwoBitTranscript k hk z)).p τ =
            if τ = τF then 1 - p else 0 := by
          have hcongr : ∑ z ∈ (coordZeroSet k j0).erase zStar,
              (zetaDist k j0).p z * (diracProbDist (andKTwoBitTranscript k hk z)).p τ =
              ∑ _z ∈ (coordZeroSet k j0).erase zStar,
                p * (diracProbDist τF).p τ := by
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz_mem : z ∈ coordZeroSet k j0 := Finset.mem_of_mem_erase hz
            have hz_ne : z ≠ zStar := Finset.ne_of_mem_erase hz
            rw [htrans_j0 z hz_mem]
            simp [hz_ne, zetaDist, unifSubsetProbDist, hz_mem, coordZeroSet_card j0, p, one_div]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hzStar_mem,
            coordZeroSet_card j0]
          have hpow_ge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
          have hcast : ((2 ^ (k - 1) - 1 : Nat) : ℝ) = (2 : ℝ) ^ (k - 1) - 1 := by
            rw [Nat.cast_sub hpow_ge1]; norm_cast
          rw [hcast]
          unfold diracProbDist
          dsimp only
          split_ifs
          · dsimp only [p]
            have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
            field_simp [hne]
          · simp
        rw [hfirst, hrest]
        by_cases h1 : τ = τT
        · subst h1; simp [hτ_ne]
        · by_cases h2 : τ = τF
          · subst h2; simp [h1]
          · simp [h1, h2]
      · intro z _ hz; simp [zetaDist, unifSubsetProbDist, hz]
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have h1p_pos : 0 < 1 - p := by
      dsimp only [p]
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
        have h1 : 1 ≤ k - 1 := by omega
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) h1
      have hle_half : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hge2
      linarith
    change entropy2 M = PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy p
    unfold entropy2 PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy
    simp only [hp_pos, h1p_pos, ↓reduceIte]
    have hpair : ({τT, τF} : Finset (Fin 2 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair hτ_ne, hM_val τT, hM_val τF]
      simp only [↓reduceIte, hτ_ne.symm]
      ring
    · intro τ _ hnot
      have h1 : τ ≠ τT := fun h => hnot (by simp [h])
      have h2 : τ ≠ τF := fun h => hnot (by simp [h])
      rw [hM_val τ]
      simp [h1, h2]
  -- Combine into `avgInfoCost`.
  have havg : avgInfoCost (andKTwoBitProtocol k hk) (zetaDist k) =
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy (1 / (2 : ℝ) ^ (k - 1)) / (k : ℝ) := by
    unfold avgInfoCost
    rw [Finset.sum_eq_single j0]
    · rw [hj0_ic]
    · intro j _ hj; exact hzero_other j hj
    · intro hm; exact absurd (Finset.mem_univ j0) hm
  exact ⟨rfl, herr, hzero_other, hj0_ic, havg⟩

/-- **`BNS92SharpnessAndWitnessTheorem` Anchor for `AND_3`:**
Unites `and3PrivateProtocol` (cost `1`), `and3PublicProtocol` (`= and3PrivateProtocol.toPublic`,
cost `2`), and `gip 3 1` with `andK 3` and `andKTwoBitProtocol 3` across all `8` Boolean inputs. -/
theorem and3_bns92_anchor :
    PNP.BNS92SharpnessAndWitnessTheorem.and3PrivateProtocol.cost = 1 ∧
    PNP.BNS92SharpnessAndWitnessTheorem.and3PublicProtocol.cost = 2 ∧
    PNP.BNS92SharpnessAndWitnessTheorem.and3PrivateProtocol.toPublic =
      PNP.BNS92SharpnessAndWitnessTheorem.and3PublicProtocol ∧
    (∀ z : Fin 3 → Bool,
      PNP.BNS92SharpnessAndWitnessTheorem.and3PrivateProtocol.eval (fun j _ => z j) = andK 3 z ∧
      PNP.BNS92SharpnessAndWitnessTheorem.and3PublicProtocol.eval (fun j _ => z j) = andK 3 z) := by
  refine ⟨PNP.BNS92SharpnessAndWitnessTheorem.and3PrivateProtocol_cost,
    PNP.BNS92SharpnessAndWitnessTheorem.and3PublicProtocol_cost, rfl, fun z => ?_⟩
  have hdec : ∀ a b c : Bool,
      PNP.BNS92SharpnessAndWitnessTheorem.and3PrivateProtocol.eval
        (fun j _ => match j.val with | 0 => a | 1 => b | _ => c) =
        andK 3 (fun j => match j.val with | 0 => a | 1 => b | _ => c) ∧
      PNP.BNS92SharpnessAndWitnessTheorem.and3PublicProtocol.eval
        (fun j _ => match j.val with | 0 => a | 1 => b | _ => c) =
        andK 3 (fun j => match j.val with | 0 => a | 1 => b | _ => c) := by
    decide
  have hz : z = (fun j => match j.val with | 0 => z 0 | 1 => z 1 | _ => z 2) := by
    funext ⟨j, hj⟩
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  rw [hz]
  exact hdec (z 0) (z 1) (z 2)

end Theorem10AndSection5

/-! ## Section 4: Section 6 `0`-Information `AND_3` ROF Protocol (`512`-State Exact Check) -/

section Section6ROFProtocol

/-- **`LLSW14` Section 6 `AND_3` Randomness-on-the-Forehead (ROF) Transcript:**
Player `j` sees ONLY `x_{-j}`, `a_{-j}`, `b_{-j}` (`(j+1) mod 3` and `(j+2) mod 3`) and broadcasts:
- `m_0 = if x_1 && x_2 then a_1 ⊕ a_2 else a_1 ⊕ b_2`,
- `m_1 = if x_2 && x_0 then a_2 ⊕ a_0 else a_2 ⊕ b_0`,
- `m_2 = if x_0 && x_1 then a_0 ⊕ a_1 else a_0 ⊕ b_1`. -/
def and3ROFTranscript (x a b : Fin 3 → Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => if x 1 && x 2 then xor (a 1) (a 2) else xor (a 1) (b 2)
  | ⟨1, _⟩ => if x 2 && x 0 then xor (a 2) (a 0) else xor (a 2) (b 0)
  | ⟨2, _⟩ => if x 0 && x 1 then xor (a 0) (a 1) else xor (a 0) (b 1)

/-- `LLSW14` Section 6 ROF outcome: output `true` (`1`) iff `m_0 ⊕ m_1 ⊕ m_2 = false` (`0`). -/
def and3ROFOut (m : Fin 3 → Bool) : Bool :=
  !(xor (xor (m 0) (m 1)) (m 2))

/-- Forehead-visibility verification: message `j` of `and3ROFTranscript` never depends on
`(x j, a j, b j)`. -/
theorem and3ROFTranscript_forehead_independent (j : Fin 3)
    (x x' a a' b b' : Fin 3 → Bool)
    (hx : ∀ i, i ≠ j → x i = x' i)
    (ha : ∀ i, i ≠ j → a i = a' i)
    (hb : ∀ i, i ≠ j → b i = b' i) :
    and3ROFTranscript x a b j = and3ROFTranscript x' a' b' j := by
  fin_cases j
  · simp only [and3ROFTranscript]
    rw [hx 1 (by decide), hx 2 (by decide), ha 1 (by decide), ha 2 (by decide), hb 2 (by decide)]
  · simp only [and3ROFTranscript]
    rw [hx 2 (by decide), hx 0 (by decide), ha 2 (by decide), ha 0 (by decide), hb 0 (by decide)]
  · simp only [and3ROFTranscript]
    rw [hx 0 (by decide), hx 1 (by decide), ha 0 (by decide), ha 1 (by decide), hb 1 (by decide)]

/-- Pack a triple `(c0, c1, c2) : Bool × Bool × Bool` into `Fin 3 → Bool`. -/
def mkBool3 (c0 c1 c2 : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => c1
  | ⟨2, _⟩ => c2

/-- Exhaustive `512`-state `decide` verification of `LLSW14` Section 6:
1. On `111`, `and3ROFOut = true` on all `64 / 64` forehead-coin settings (`0` error);
2. On all `7` zero inputs `x ≠ 111`, every one of the `8` transcripts `τ ∈ Bool³` occurs on
   exactly `8 / 64` coin settings (exact uniformity `Unif(Bool³)`), and `and3ROFOut = false` on
   exactly `32 / 64` coin settings (one-sided error `1 / 2`). -/
theorem and3ROF_512_state_exact_decide :
    (∀ a0 a1 a2 b0 b1 b2 : Bool,
      and3ROFOut (and3ROFTranscript (mkBool3 true true true)
        (mkBool3 a0 a1 a2) (mkBool3 b0 b1 b2)) = true) ∧
    (∀ x0 x1 x2 t0 t1 t2 : Bool,
      andK 3 (mkBool3 x0 x1 x2) = false →
      (((List.finRange 64).filter fun c =>
        let a := mkBool3 (c.val % 2 == 1) ((c.val / 2) % 2 == 1) ((c.val / 4) % 2 == 1)
        let b := mkBool3 ((c.val / 8) % 2 == 1) ((c.val / 16) % 2 == 1) ((c.val / 32) % 2 == 1)
        let m := and3ROFTranscript (mkBool3 x0 x1 x2) a b
        m 0 == t0 && m 1 == t1 && m 2 == t2).length) = 8) ∧
    (∀ x0 x1 x2 : Bool,
      andK 3 (mkBool3 x0 x1 x2) = false →
      (((List.finRange 64).filter fun c =>
        let a := mkBool3 (c.val % 2 == 1) ((c.val / 2) % 2 == 1) ((c.val / 4) % 2 == 1)
        let b := mkBool3 ((c.val / 8) % 2 == 1) ((c.val / 16) % 2 == 1) ((c.val / 32) % 2 == 1)
        and3ROFOut (and3ROFTranscript (mkBool3 x0 x1 x2) a b) == false).length) = 32) := by
  decide

/-- Single-message zero-leakage `decide` witness (`LLSW14` Section 6): for every player `j` and
every other player `i ≠ j`, fixing `x` and all forehead-visible coins `(a_{-j}, b_{-j})`, player
`i`'s broadcast bit `m_i` is `true` on exactly `2 / 4` settings of player `j`'s hidden coins
`(a_j, b_j)`. -/
theorem and3ROF_single_msg_uniform_decide :
    ∀ (x0 x1 x2 a1 a2 b1 b2 : Bool),
      (((List.finRange 4).filter fun h =>
        let a0 := h.val % 2 == 1
        let b0 := (h.val / 2) % 2 == 1
        and3ROFTranscript (mkBool3 x0 x1 x2) (mkBool3 a0 a1 a2) (mkBool3 b0 b1 b2) 1 == true).length = 2) ∧
      (((List.finRange 4).filter fun h =>
        let a0 := h.val % 2 == 1
        let b0 := (h.val / 2) % 2 == 1
        and3ROFTranscript (mkBool3 x0 x1 x2) (mkBool3 a0 a1 a2) (mkBool3 b0 b1 b2) 2 == true).length = 2) := by
  decide

-- Explicit bijection `Fin 64 ≃ (Fin 3 → Bool) × (Fin 3 → Bool)` matching `and3ROF_512_state_exact_decide`.
private def decodeCoin64 (c : Fin 64) : (Fin 3 → Bool) × (Fin 3 → Bool) :=
  (mkBool3 (c.val % 2 == 1) ((c.val / 2) % 2 == 1) ((c.val / 4) % 2 == 1),
   mkBool3 ((c.val / 8) % 2 == 1) ((c.val / 16) % 2 == 1) ((c.val / 32) % 2 == 1))

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def encodeCoin64 (p : (Fin 3 → Bool) × (Fin 3 → Bool)) : Fin 64 :=
  ⟨b2n (p.1 0) + 2 * b2n (p.1 1) + 4 * b2n (p.1 2) +
    8 * b2n (p.2 0) + 16 * b2n (p.2 1) + 32 * b2n (p.2 2), by
    cases p.1 0 <;> cases p.1 1 <;> cases p.1 2 <;>
    cases p.2 0 <;> cases p.2 1 <;> cases p.2 2 <;> decide⟩

private theorem coin64_left_inv (c : Fin 64) : encodeCoin64 (decodeCoin64 c) = c := by
  revert c; decide

private theorem coin64_right_inv (p : (Fin 3 → Bool) × (Fin 3 → Bool)) :
    decodeCoin64 (encodeCoin64 p) = p := by
  have hdec : ∀ a0 a1 a2 b0 b1 b2 : Bool,
      decodeCoin64 (encodeCoin64 (mkBool3 a0 a1 a2, mkBool3 b0 b1 b2)) =
        (mkBool3 a0 a1 a2, mkBool3 b0 b1 b2) := by
    intro a0 a1 a2 b0 b1 b2
    cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
      apply Prod.ext <;> funext ⟨i, hi⟩ <;> match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
  have hp : p = (mkBool3 (p.1 0) (p.1 1) (p.1 2), mkBool3 (p.2 0) (p.2 1) (p.2 2)) := by
    apply Prod.ext <;> funext ⟨i, hi⟩ <;> match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  rw [hp]
  exact hdec (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2)

/-- Transcript distribution `and3ROFDist x : ProbDist (Fin 3 → Bool)` of `LLSW14` Section 6's
`AND_3` ROF protocol on input `x`, anchored via `distToProbDist` to the exact rational uniform
distribution `NisanZuckermanExtractorCore.unifDist (Fin 64)`. -/
noncomputable def and3ROFDist (x : Fin 3 → Bool) : ProbDist (Fin 3 → Bool) :=
  mapProbDist (fun c : Fin 64 => let ab := decodeCoin64 c; and3ROFTranscript x ab.1 ab.2)
    (distToProbDist (PNP.NisanZuckermanExtractorCore.unifDist (Fin 64)))

/-- On every zero input of `AND_3`, `and3ROFDist x` equals the exact uniform distribution
`unifProbDist (Fin 3 → Bool)` (and equivalently `distToProbDist (unifDist (Fin 3 → Bool))`). -/
theorem and3ROFDist_eq_unif_on_zero {x : Fin 3 → Bool} (hx : andK 3 x = false) :
    and3ROFDist x = unifProbDist (Fin 3 → Bool) ∧
    and3ROFDist x = distToProbDist (PNP.NisanZuckermanExtractorCore.unifDist (Fin 3 → Bool)) := by
  have hx_eq : x = mkBool3 (x 0) (x 1) (x 2) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have hunif : and3ROFDist x = unifProbDist (Fin 3 → Bool) := by
    ext τ
    have hτ_eq : τ = mkBool3 (τ 0) (τ 1) (τ 2) := by
      funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
    unfold and3ROFDist
    rw [distToProbDist_unifDist]
    unfold mapProbDist unifProbDist
    dsimp only
    have hcnt := and3ROF_512_state_exact_decide.2.1 (x 0) (x 1) (x 2) (τ 0) (τ 1) (τ 2)
      (hx_eq ▸ hx)
    have hcard_eq : (Finset.univ.filter fun c : Fin 64 =>
        and3ROFTranscript x (decodeCoin64 c).1 (decodeCoin64 c).2 = τ).card = 8 := by
      have hfilt : (Finset.univ.filter fun c : Fin 64 =>
          and3ROFTranscript x (decodeCoin64 c).1 (decodeCoin64 c).2 = τ).card =
          ((List.finRange 64).filter fun c =>
            let a := mkBool3 (c.val % 2 == 1) ((c.val / 2) % 2 == 1) ((c.val / 4) % 2 == 1)
            let b := mkBool3 ((c.val / 8) % 2 == 1) ((c.val / 16) % 2 == 1) ((c.val / 32) % 2 == 1)
            let m := and3ROFTranscript (mkBool3 (x 0) (x 1) (x 2)) a b
            m 0 == τ 0 && m 1 == τ 1 && m 2 == τ 2).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 64).filter _)]
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_filter, List.mem_finRange, Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro heq
          rw [← hx_eq]
          exact ⟨⟨congrFun heq 0, congrFun heq 1⟩, congrFun heq 2⟩
        · rintro ⟨⟨h0, h1⟩, h2⟩
          rw [hx_eq]
          funext ⟨i, hi⟩
          match i with
          | 0 => exact h0
          | 1 => exact h1
          | 2 => exact h2
      rw [hfilt, hcnt]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_eq]
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  exact ⟨hunif, hunif.trans (distToProbDist_unifDist (Fin 3 → Bool)).symm⟩

/-- **`LLSW14` Section 6 Exact One-Sided Error & Zero External Information Cost:**
1. On `111`, `Pr[and3ROFOut = true] = 1` (`0` error);
2. On every zero input `x` (`andK 3 x = false`), `Pr[and3ROFOut = false] = 1 / 2` (one-sided error
   `1 / 2`, reducible to `2^{-r}` via `r` independent repetitions);
3. For **every** distribution `ζ : ProbDist (Fin 3 → Bool)` supported on zeroes of `AND_3`,
   `I(X; Π_ROF(X)) = 0` identically (and in particular average information cost under `η = zetaDist 3`
   is `0`). -/
theorem section6_and3_rof_zero_info :
    probEvent (and3ROFDist (allOnes 3)) (fun m => and3ROFOut m = true) = 1 ∧
    (∀ x : Fin 3 → Bool, andK 3 x = false →
      probEvent (and3ROFDist x) (fun m => and3ROFOut m = false) = 1 / 2) ∧
    (∀ ζ : ProbDist (Fin 3 → Bool), (∀ x, 0 < ζ.p x → andK 3 x = false) →
      mutualInfo2 (jointProbDist ζ and3ROFDist) = 0) ∧
    (∑ j : Fin 3, mutualInfo2 (jointProbDist (zetaDist 3 j) and3ROFDist)) / (3 : ℝ) = 0 := by
  have hones : probEvent (and3ROFDist (allOnes 3)) (fun m => and3ROFOut m = true) = 1 := by
    have hall : ∀ c : Fin 64,
        and3ROFOut (and3ROFTranscript (allOnes 3) (decodeCoin64 c).1 (decodeCoin64 c).2) = true := by
      intro c
      have h1 : allOnes 3 = mkBool3 true true true := by
        funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
      rw [h1]
      exact and3ROF_512_state_exact_decide.1 _ _ _ _ _ _
    unfold probEvent and3ROFDist
    rw [distToProbDist_unifDist]
    unfold mapProbDist
    dsimp only
    have h1 : ∀ m : Fin 3 → Bool,
        (if and3ROFOut m = true then
          ∑ c : Fin 64, if and3ROFTranscript (allOnes 3) (decodeCoin64 c).1 (decodeCoin64 c).2 = m
            then (unifProbDist (Fin 64)).p c else 0
        else 0) =
        ∑ c : Fin 64, if and3ROFTranscript (allOnes 3) (decodeCoin64 c).1 (decodeCoin64 c).2 = m
          then (unifProbDist (Fin 64)).p c else 0 := by
      intro m
      split_ifs with hm
      · rfl
      · symm
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with heq
        · subst heq; exact absurd (hall c) hm
        · rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hsum : ∀ c : Fin 64,
        (∑ m : Fin 3 → Bool,
          if and3ROFTranscript (allOnes 3) (decodeCoin64 c).1 (decodeCoin64 c).2 = m
          then (unifProbDist (Fin 64)).p c else 0) = (unifProbDist (Fin 64)).p c := fun c => by simp
    simp_rw [hsum]
    exact (unifProbDist (Fin 64)).sum_one
  have hzeros : ∀ x : Fin 3 → Bool, andK 3 x = false →
      probEvent (and3ROFDist x) (fun m => and3ROFOut m = false) = 1 / 2 := by
    intro x hx
    rw [(and3ROFDist_eq_unif_on_zero hx).1]
    unfold probEvent unifProbDist
    dsimp only
    have hcard : (Finset.univ.filter fun m : Fin 3 → Bool => and3ROFOut m = false).card = 4 := by
      decide
    rw [← Finset.sum_filter, Finset.sum_const, hcard]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hzero_mi : ∀ ζ : ProbDist (Fin 3 → Bool), (∀ x, 0 < ζ.p x → andK 3 x = false) →
      mutualInfo2 (jointProbDist ζ and3ROFDist) = 0 := by
    intro ζ hsupp
    let J := jointProbDist ζ and3ROFDist
    have hsnd : ∀ m : Fin 3 → Bool, (sndMarginal J).p m = (unifProbDist (Fin 3 → Bool)).p m := by
      intro m
      unfold sndMarginal J jointProbDist
      dsimp only
      have hterm : ∀ x : Fin 3 → Bool,
          ζ.p x * (and3ROFDist x).p m = ζ.p x * (unifProbDist (Fin 3 → Bool)).p m := by
        intro x
        rcases (ζ.nonneg x).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [(and3ROFDist_eq_unif_on_zero (hsupp x hpos)).1]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ζ.sum_one, one_mul]
    unfold mutualInfo2
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
    rw [fstMarginal_jointProbDist, hsnd m]
    dsimp only [J, jointProbDist]
    rcases (ζ.nonneg x).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [(and3ROFDist_eq_unif_on_zero (hsupp x hpos)).1]
      have hu_pos : 0 < (unifProbDist (Fin 3 → Bool)).p m := by
        unfold unifProbDist; positivity
      rw [div_self (mul_pos hpos hu_pos).ne', Real.logb_one, mul_zero]
  have havg0 : (∑ j : Fin 3, mutualInfo2 (jointProbDist (zetaDist 3 j) and3ROFDist)) / (3 : ℝ) = 0 := by
    have hsum0 : ∑ j : Fin 3, mutualInfo2 (jointProbDist (zetaDist 3 j) and3ROFDist) = 0 :=
      Finset.sum_eq_zero fun j _ => hzero_mi (zetaDist 3 j) fun x hx => zetaDist_supported_on_zeros j hx
    rw [hsum0, zero_div]
  exact ⟨hones, hzeros, hzero_mi, havg0⟩

end Section6ROFProtocol

end PNP.LLSW14NOFAndInfoBoundTheorem
