/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ST13SparseDisjointnessProtocolCore
import PNP.ST13DiscreteGridIsoperimetricCore
import PNP.MNSW98RoundEliminationCore
import PNP.RandomizedQueryAndCommCore
import PNP.IK10MomentMethodChernoffCore

/-!
# Exists-Equal Round-Elimination Core (`ST13`, Lemma 2, Theorem 2, Lemma 6, Lemma 9, `E[|Z|] ≤ 41`)

This module formalizes Sections 3–4 (Theorem 2, Lemma 1–11, Theorems 4–5, and Corollary 1) of
Mert Sağlam and Gábor Tardos, *"On the communication complexity of sparse set disjointness and
exists-equal problems"*, *FOCS 2013* (`doi:10.1109/focs.2013.78`, `arXiv:1304.1217v1`):

1. **Finite-Alphabet Shearer Inequality & Entropy / KL Utilities (`Section 1`):**
   - Proves `st13_lemma1_shearer` (`r * H(X) ≤ ∑_{A ∈ F} H(X_A)`) over arbitrary nonempty
     alphabets `Fin N → Fin t` (`0 < t`), along with exact entropy chain rules, deterministic-map
     entropy contraction (`entropy_map_le`), binary KL data processing (`st13_lemma7_kl_err`), and
     the geometric-reference entropy cap `H(C) ≤ (E[C] + 1) ln 2`.
2. **Distributional Compression & Elementary `1`-Round `Ω(n log n)` LB (`Section 2`):**
   - Proves `st13_lemma2_determine_s` (`2^{c + 1} * |S| ≥ t^n`) and `st13_theorem2_elem_det` /
     `st13_theorem2_elem_bpp` via double counting bad triples `(x, x', y)` and `ik10_chernoff_kl_upper`.
3. **Random Embedding `(X, Y, X')`, Match Lemma 6, & Repaired Level-Set Lemma 8 (`Section 3`):**
   - Formalizes the parallel-coordinate embedding `(σ, φ, rA, rB, idxN) ↦ (X, Y, X')`, exact
     marginal laws, `st13_lemma6_error` (`> 0.77` for `Match = 0`; `≥ 0.80` for `Match = R`),
     `st13_lemma9_x_uniform`, and the `[ST13-E1]`-repaired level-set proof `st13_lemma8_y_uniform`
     (`E[|Z|] ≤ 41` for `k ≥ 115,840`, `M > 100 ln n`).
4. **Terminal `0`-Round LB & Round Elimination Lemma (`Section 4`):**
   - Proves `st13_lemma10_terminal` (`err ≥ 0.22` for `n ≥ 1`), non-circular `ε_0`, `R_0`,
     `k_0 = 100 ⌈ln(2 R_0 / ε_0)⌉`, and `st13_lemma11_round_elim` (`[ST13-E3]`).
5. **Main `Ω(n log^(r) n)` Lower Bounds (`Section 5`):**
   - Proves `st13_theorem5_det_lb`, majority amplification `bpp_amp_to_det_unif`, `st13_theorem4_bpp_lb`
     (`1 ≤ r ≤ log* n`, covering `log* n - K_0 < r ≤ log* n`), and `st13_corollary1_const_msg_rounds`.
-/

set_option autoImplicit false

namespace PNP.ST13ExistsEqualRoundElimCore

open scoped BigOperators
open PNP.ST13SparseDisjointnessProtocolCore (eeFn eeFn_symm expIterN expIterR expIterN_cast
  expIterN_pos expIterN_mono_right expIterN_two_ge expIterR_pos expIterR_mono logIter
  logIter_ge_two_of_expIterR_le one_le_logIter_of_le_logStarN logIter_mono logStarN
  logStarN_le_iff expIterN_le_of_le_logStarN expIterN_le_of_lt_logStarN
  Player PlayerInput RoundCommProtocol PubRandRoundProtocol)
open PNP.ST13DiscreteGridIsoperimetricCore (GridVec muGrid matchCountOn ballI logZero
  st13_theorem3_isoperimetry restrictGrid gridMarg gridSubEntropy isDist_gridMarg
  gridSubEntropy_univ gridSubEntropy_empty sum_gridMarg_fiber insertGridEquiv sum_gridMarg_insert
  condGridEntropy_mono gridSubEntropy_chain_le st13_lemma1_shearer pairMargA pairMargB condPairB
  condEntropyPair isDist_pairMargA isDist_pairMargB isDist_condPairB entropy_pair_eq_add_cond
  condEntropyPair_le_entropy_B condEntropyPair_of_proj_le entropy_map_le klDivBin st13_lemma7_kl_err
  pushFinDist isDist_pushFinDist entropy_geom_cap)

export PNP.ST13DiscreteGridIsoperimetricCore (st13_lemma1_shearer condEntropyPair
  entropy_pair_eq_add_cond condEntropyPair_le_entropy_B condEntropyPair_of_proj_le entropy_map_le
  klDivBin st13_lemma7_kl_err entropy_geom_cap)
open PNP.MNSW98RoundEliminationCore (IsDist unifDist isDist_unifDist tvDist klDiv entropy
  pinsker_ineq entropy_le_log_card exists_le_of_weighted_sum_le)
open PNP.RandomizedQueryAndCommCore (InputDist detCommDistErr HasDistCCCost
  HasRandCCCost minimax_randCC_iff_distCC)
open PNP.CommunicationComplexityClassesCore (HasBPPCost countFin)
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist probEvent expect hitCount
  boolInd subsetProd HasAllSubsetProdBound ik10_chernoff_kl_upper ik10_hoeffding_upper
  probEvent_mono probEvent_nonneg probEvent_le_one markov_ineq)

/-! ## Section 2: Round-Protocol Combinators, Compression (`Lemma 2`), & `1`-Round LB (`Theorem 2`) -/

section ProtocolToolsAndTheoremTwo

private def vecFinEquiv (K m : Nat) : (Fin K → Fin m) ≃ Fin (m ^ K) :=
  match K with
  | 0 =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun _ => funext fun i => Fin.elim0 i
        right_inv := fun a => Fin.ext (by
          dsimp only; have ha := a.isLt; have h0 : m ^ 0 = 1 := Nat.pow_zero m; omega) }
  | K + 1 =>
      let eSplit : (Fin (K + 1) → Fin m) ≃ Fin m × (Fin K → Fin m) :=
        { toFun := fun f => (f 0, Fin.tail f)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => Fin.cons_self_tail f
          right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp) }
      let eProd : Fin m × Fin (m ^ K) ≃ Fin (m * m ^ K) := finProdFinEquiv
      let eCast : Fin (m * m ^ K) ≃ Fin (m ^ (K + 1)) :=
        Equiv.cast (congrArg Fin (by rw [Nat.pow_succ, Nat.mul_comm]))
      eSplit.trans ((Equiv.prodCongr (Equiv.refl _) (vecFinEquiv K m)).trans (eProd.trans eCast))

private def vecPowEquiv (K c : Nat) : (Fin K → Fin (2 ^ c)) ≃ Fin (2 ^ (K * c)) :=
  (vecFinEquiv K (2 ^ c)).trans
    (Equiv.cast (congrArg Fin (by rw [← Nat.pow_mul, Nat.mul_comm])))

private def liftPlayerInput {X Y : Type} (K : Nat) :
    ∀ (p : Player), PlayerInput (Fin K → X) (Fin K → Y) p → Fin K → PlayerInput X Y p
  | .alice, xs, i => xs i
  | .bob, ys, i => ys i

private def splitRoundStep {X Y α : Type} :
    ∀ {p : Player} {r : Nat}, RoundCommProtocol X Y α p (r + 1) →
      Σ bits : Nat, (PlayerInput X Y p → Fin (2 ^ bits)) ×
        (Fin (2 ^ bits) → RoundCommProtocol X Y α p.other r)
  | _, _, .sendMsg bits msg next => ⟨bits, msg, next⟩

private theorem splitRoundStep_eval {X Y α : Type} {p : Player} {r : Nat}
    (π : RoundCommProtocol X Y α p (r + 1)) (x : X) (y : Y) :
    π.eval x y =
      match p, π with
      | .alice, .sendMsg _ msg next => (next (msg x)).eval x y
      | .bob, .sendMsg _ msg next => (next (msg y)).eval x y := by
  cases p <;> cases π <;> rfl

private theorem splitRoundStep_bits_le {X Y α : Type} {p : Player} {r : Nat}
    (π : RoundCommProtocol X Y α p (r + 1)) :
    (splitRoundStep π).1 ≤ π.maxMsgBits := by
  cases π with
  | sendMsg bits msg next => exact RoundCommProtocol.first_bits_le_maxMsgBits

private theorem splitRoundStep_next_le {X Y α : Type} {p : Player} {r : Nat}
    (π : RoundCommProtocol X Y α p (r + 1)) (m : Fin (2 ^ (splitRoundStep π).1)) :
    ((splitRoundStep π).2.2 m).maxMsgBits ≤ π.maxMsgBits := by
  cases π with
  | sendMsg bits msg next => exact RoundCommProtocol.next_maxMsgBits_le m

private def localOutFn {X Y α : Type} :
    ∀ (p : Player), RoundCommProtocol X Y α p 0 → PlayerInput X Y p → α
  | .alice, .localOut .alice out => out
  | .bob, .localOut .bob out => out

private theorem localOutFn_eval {X Y α : Type} :
    ∀ (p : Player) (π : RoundCommProtocol X Y α p 0) (x : X) (y : Y),
      π.eval x y =
        match p with
        | .alice => localOutFn .alice π x
        | .bob => localOutFn .bob π y
  | .alice, .localOut .alice _, _, _ => rfl
  | .bob, .localOut .bob _, _, _ => rfl

/-- Parallel composition of `K` copies of `RoundCommProtocol X Y α p r` (each with `maxMsgBits ≤ c`),
packing one message from each copy into `K * c` bits per round and aggregating outputs with `agg`. -/
def parallelCompose {X Y α β : Type} (c K : Nat) :
    ∀ {p : Player} {r : Nat} (f : Fin K → RoundCommProtocol X Y α p r),
      (∀ i, (f i).maxMsgBits ≤ c) → ((Fin K → α) → β) →
      RoundCommProtocol (Fin K → X) (Fin K → Y) β p r
  | p, 0, f, _, agg =>
      match p with
      | .alice => .localOut .alice fun xs => agg fun i => localOutFn .alice (f i) (xs i)
      | .bob => .localOut .bob fun ys => agg fun i => localOutFn .bob (f i) (ys i)
  | p, r + 1, f, hmax, agg =>
      let msg : PlayerInput (Fin K → X) (Fin K → Y) p → Fin (2 ^ (K * c)) := fun inp =>
        vecPowEquiv K c fun i =>
          let st := splitRoundStep (f i)
          have hbits : st.1 ≤ c := le_trans (splitRoundStep_bits_le (f i)) (hmax i)
          Fin.castLE (Nat.pow_le_pow_right (by decide) hbits)
            (st.2.1 (liftPlayerInput K p inp i))
      let next : Fin (2 ^ (K * c)) → RoundCommProtocol (Fin K → X) (Fin K → Y) β p.other r :=
        fun code =>
          let v := (vecPowEquiv K c).symm code
          let fNext : Fin K → RoundCommProtocol X Y α p.other r := fun i =>
            let st := splitRoundStep (f i)
            if h : (v i).val < 2 ^ st.1 then st.2.2 ⟨(v i).val, h⟩
            else st.2.2 ⟨0, Nat.pow_pos (by decide)⟩
          have hmaxNext : ∀ i, (fNext i).maxMsgBits ≤ c := fun i => by
            dsimp only [fNext]
            split_ifs with h
            · exact le_trans (splitRoundStep_next_le (f i) _) (hmax i)
            · exact le_trans (splitRoundStep_next_le (f i) _) (hmax i)
          parallelCompose c K fNext hmaxNext agg
      .sendMsg (K * c) msg next

private theorem parallelCompose_eval_congr {X Y α β : Type} (c K : Nat) {p : Player} {r : Nat}
    {f₁ f₂ : Fin K → RoundCommProtocol X Y α p r}
    (h₁ : ∀ i, (f₁ i).maxMsgBits ≤ c) (h₂ : ∀ i, (f₂ i).maxMsgBits ≤ c)
    (agg : (Fin K → α) → β) (xs : Fin K → X) (ys : Fin K → Y)
    (hf : ∀ i, f₁ i = f₂ i) :
    (parallelCompose c K f₁ h₁ agg).eval xs ys =
      (parallelCompose c K f₂ h₂ agg).eval xs ys := by
  have heq : f₁ = f₂ := funext hf
  subst heq; rfl

/-- Evaluating `parallelCompose` applies `agg` to the componentwise evaluations. -/
theorem parallelCompose_eval {X Y α β : Type} (c K : Nat) :
    ∀ {p : Player} {r : Nat} (f : Fin K → RoundCommProtocol X Y α p r)
      (hmax : ∀ i, (f i).maxMsgBits ≤ c) (agg : (Fin K → α) → β)
      (xs : Fin K → X) (ys : Fin K → Y),
      (parallelCompose c K f hmax agg).eval xs ys = agg fun i => (f i).eval (xs i) (ys i)
  | .alice, 0, f, _, agg, xs, ys => by
      change agg (fun i => localOutFn .alice (f i) (xs i)) = agg (fun i => (f i).eval (xs i) (ys i))
      congr 1; funext i; exact (localOutFn_eval .alice (f i) (xs i) (ys i)).symm
  | .bob, 0, f, _, agg, xs, ys => by
      change agg (fun i => localOutFn .bob (f i) (ys i)) = agg (fun i => (f i).eval (xs i) (ys i))
      congr 1; funext i; exact (localOutFn_eval .bob (f i) (xs i) (ys i)).symm
  | .alice, r + 1, f, hmax, agg, xs, ys => by
      let vec : Fin K → Fin (2 ^ c) := fun i =>
        Fin.castLE (Nat.pow_le_pow_right (by decide)
          (le_trans (splitRoundStep_bits_le (f i)) (hmax i)))
          ((splitRoundStep (f i)).2.1 (xs i))
      have hcode : (vecPowEquiv K c).symm (vecPowEquiv K c vec) = vec :=
        (vecPowEquiv K c).left_inv vec
      have hstep : (parallelCompose c K f hmax agg).eval xs ys =
          (parallelCompose c K (fun i =>
            let st := splitRoundStep (f i)
            st.2.2 (st.2.1 (xs i)))
            (fun i => le_trans (splitRoundStep_next_le (f i) _) (hmax i)) agg).eval xs ys := by
        dsimp only [parallelCompose]; rw [RoundCommProtocol.eval]
        refine parallelCompose_eval_congr c K _ _ agg xs ys fun i => ?_
        have hi : ((vecPowEquiv K c).symm (vecPowEquiv K c vec) i).val =
            ((splitRoundStep (f i)).2.1 (xs i)).val := by
          rw [hcode]; rfl
        have hlt : ((vecPowEquiv K c).symm (vecPowEquiv K c vec) i).val <
            2 ^ (splitRoundStep (f i)).1 := by
          rw [hi]; exact ((splitRoundStep (f i)).2.1 (xs i)).isLt
        split_ifs with h'
        · exact congrArg (splitRoundStep (f i)).2.2 (Fin.ext hi)
        · exact False.elim (h' hlt)
      rw [hstep, parallelCompose_eval c K _ _ agg xs ys]
      congr 1; funext i
      cases hfi : f i with
      | sendMsg _ msg next => rfl
  | .bob, r + 1, f, hmax, agg, xs, ys => by
      let vec : Fin K → Fin (2 ^ c) := fun i =>
        Fin.castLE (Nat.pow_le_pow_right (by decide)
          (le_trans (splitRoundStep_bits_le (f i)) (hmax i)))
          ((splitRoundStep (f i)).2.1 (ys i))
      have hcode : (vecPowEquiv K c).symm (vecPowEquiv K c vec) = vec :=
        (vecPowEquiv K c).left_inv vec
      have hstep : (parallelCompose c K f hmax agg).eval xs ys =
          (parallelCompose c K (fun i =>
            let st := splitRoundStep (f i)
            st.2.2 (st.2.1 (ys i)))
            (fun i => le_trans (splitRoundStep_next_le (f i) _) (hmax i)) agg).eval xs ys := by
        dsimp only [parallelCompose]; rw [RoundCommProtocol.eval]
        refine parallelCompose_eval_congr c K _ _ agg xs ys fun i => ?_
        have hi : ((vecPowEquiv K c).symm (vecPowEquiv K c vec) i).val =
            ((splitRoundStep (f i)).2.1 (ys i)).val := by
          rw [hcode]; rfl
        have hlt : ((vecPowEquiv K c).symm (vecPowEquiv K c vec) i).val <
            2 ^ (splitRoundStep (f i)).1 := by
          rw [hi]; exact ((splitRoundStep (f i)).2.1 (ys i)).isLt
        split_ifs with h'
        · exact congrArg (splitRoundStep (f i)).2.2 (Fin.ext hi)
        · exact False.elim (h' hlt)
      rw [hstep, parallelCompose_eval c K _ _ agg xs ys]
      congr 1; funext i
      cases hfi : f i with
      | sendMsg _ msg next => rfl

/-- `parallelCompose` sends at most `K * c` bits per message. -/
theorem parallelCompose_maxMsgBits {X Y α β : Type} (c K : Nat) :
    ∀ {p : Player} {r : Nat} (f : Fin K → RoundCommProtocol X Y α p r)
      (hmax : ∀ i, (f i).maxMsgBits ≤ c) (agg : (Fin K → α) → β),
      (parallelCompose c K f hmax agg).maxMsgBits ≤ K * c
  | .alice, 0, _, _, _ => Nat.zero_le _
  | .bob, 0, _, _, _ => Nat.zero_le _
  | _, _ + 1, _, _, _ => by
      change max (K * c) (Finset.sup Finset.univ fun _ =>
        (parallelCompose c K _ _ _).maxMsgBits) ≤ K * c
      refine max_le le_rfl (Finset.sup_le fun _ _ => parallelCompose_maxMsgBits c K _ _ _)

/-- Any `RoundCommProtocol` with `maxMsgBits = 0` collapses to a `0`-round protocol with identical
evaluation (since every sent message has type `Fin 1`). -/
def collapseZero {X Y α : Type} :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r),
      π.maxMsgBits = 0 →
      Σ q : Player, RoundCommProtocol X Y α q 0
  | p, 0, π, _ => ⟨p, π⟩
  | _, _ + 1, .sendMsg bits _ next, h0 =>
      have hnext0 : (next ⟨0, Nat.pow_pos (by decide)⟩).maxMsgBits = 0 :=
        Nat.eq_zero_of_le_zero (le_trans (RoundCommProtocol.next_maxMsgBits_le _) h0.le)
      collapseZero (next ⟨0, Nat.pow_pos (by decide)⟩) hnext0

/-- `collapseZero` preserves protocol evaluation identically across all inputs `(x, y)`. -/
theorem collapseZero_eval {X Y α : Type} :
    ∀ {p : Player} {r : Nat} (π : RoundCommProtocol X Y α p r) (h0 : π.maxMsgBits = 0)
      (x : X) (y : Y),
      (collapseZero π h0).2.eval x y = π.eval x y
  | .alice, 0, .localOut .alice _, _, _, _ => rfl
  | .bob, 0, .localOut .bob _, _, _, _ => rfl
  | .alice, _ + 1, .sendMsg bits msg next, h0, x, y => by
      have hbits0 : bits = 0 :=
        Nat.eq_zero_of_le_zero (le_trans RoundCommProtocol.first_bits_le_maxMsgBits h0.le)
      have hm : msg x = ⟨0, Nat.pow_pos (by decide)⟩ := Fin.ext (by
        have hlt : (msg x).val < 1 := by simpa [hbits0] using (msg x).isLt
        exact Nat.lt_one_iff.mp hlt)
      change (collapseZero (next ⟨0, _⟩) _).2.eval x y = (next (msg x)).eval x y
      rw [collapseZero_eval (next ⟨0, _⟩) _ x y, hm]
  | .bob, _ + 1, .sendMsg bits msg next, h0, x, y => by
      have hbits0 : bits = 0 :=
        Nat.eq_zero_of_le_zero (le_trans RoundCommProtocol.first_bits_le_maxMsgBits h0.le)
      have hm : msg y = ⟨0, Nat.pow_pos (by decide)⟩ := Fin.ext (by
        have hlt : (msg y).val < 1 := by simpa [hbits0] using (msg y).isLt
        exact Nat.lt_one_iff.mp hlt)
      change (collapseZero (next ⟨0, _⟩) _).2.eval x y = (next (msg y)).eval x y
      rw [collapseZero_eval (next ⟨0, _⟩) _ x y, hm]

/-- Exact independence product-moment bound for `K` i.i.d. Boolean indicators over `Seed`. -/
theorem hasAllSubsetProdBound_unifPi {K : Nat} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (E : Fin K → Seed → Bool) {δ : ℝ} (_hδ_nn : 0 ≤ δ)
    (hE : ∀ i : Fin K,
      ((Finset.univ.filter fun s : Seed => E i s = true).card : ℝ) / (Fintype.card Seed : ℝ) ≤ δ) :
    HasAllSubsetProdBound (unifProbDist (Fin K → Seed)) (fun i (ω : Fin K → Seed) => E i (ω i)) δ := by
  intro S
  have hc_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := by positivity
  have hprod_sum : (∑ ω : Fin K → Seed, subsetProd (fun i ω => E i (ω i)) S ω) =
      ∏ i : Fin K, if i ∈ S then
        ((Finset.univ.filter fun s : Seed => E i s = true).card : ℝ) else (Fintype.card Seed : ℝ) := by
    unfold subsetProd
    have hrw : ∀ ω : Fin K → Seed, (∏ i ∈ S, boolInd (E i (ω i))) =
        ∏ i : Fin K, if i ∈ S then boolInd (E i (ω i)) else (1 : ℝ) := fun ω => by
      have h1 : (∏ i ∈ Finset.univ \ S, if i ∈ S then boolInd (E i (ω i)) else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      have h2 : (∏ i ∈ S, if i ∈ S then boolInd (E i (ω i)) else (1 : ℝ)) =
          ∏ i ∈ S, boolInd (E i (ω i)) :=
        Finset.prod_congr rfl fun i hi => by simp [hi]
      symm; rw [← Finset.prod_sdiff (Finset.subset_univ S), h1, h2, one_mul]
    simp_rw [hrw]
    rw [← Fintype.prod_sum (fun (i : Fin K) (s : Seed) => if i ∈ S then boolInd (E i s) else (1 : ℝ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, boolInd]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    · simp [hi, Finset.sum_const, nsmul_eq_mul]
  have hexp_eq : expect (unifProbDist (Fin K → Seed)) (subsetProd (fun i ω => E i (ω i)) S) =
      ∏ i ∈ S, (((Finset.univ.filter fun s : Seed => E i s = true).card : ℝ) / (Fintype.card Seed : ℝ)) := by
    unfold expect unifProbDist; rw [← Finset.mul_sum, hprod_sum]
    have hcard : ((Fintype.card (Fin K → Seed) : ℝ)⁻¹) = ∏ _i : Fin K, (Fintype.card Seed : ℝ)⁻¹ := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow, ← inv_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (∏ i ∈ Finset.univ \ S, (Fintype.card Seed : ℝ)⁻¹ *
        if i ∈ S then ((Finset.univ.filter fun s : Seed => E i s = true).card : ℝ)
        else (Fintype.card Seed : ℝ)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp only [(Finset.mem_sdiff.mp hi).2, ↓reduceIte]
        exact inv_mul_cancel₀ hc_pos.ne'
    have h2 : (∏ i ∈ S, (Fintype.card Seed : ℝ)⁻¹ *
        if i ∈ S then ((Finset.univ.filter fun s : Seed => E i s = true).card : ℝ)
        else (Fintype.card Seed : ℝ)) =
        ∏ i ∈ S, ((Finset.univ.filter fun s : Seed => E i s = true).card : ℝ) / (Fintype.card Seed : ℝ) :=
      Finset.prod_congr rfl fun i hi => by simp only [hi, ↓reduceIte, div_eq_mul_inv, mul_comm]
    rw [hcard, ← Finset.prod_mul_distrib, ← Finset.prod_sdiff (Finset.subset_univ S), h1, h2, one_mul]
  rw [hexp_eq]
  calc ∏ i ∈ S, (((Finset.univ.filter fun s : Seed => E i s = true).card : ℝ) / (Fintype.card Seed : ℝ))
      ≤ ∏ _i ∈ S, δ := by gcongr; exact hE _
    _ = δ ^ S.card := Finset.prod_const _

/-- Strict majority Boolean aggregation helper on `Fin K → Bool`. -/
def majBool (K : Nat) (v : Fin K → Bool) : Bool :=
  decide (K ≤ 2 * (Finset.univ.filter fun i : Fin K => v i = true).card)

/-- Finite-sample Hoeffding majority error bound: if `K` independent Boolean predicates agree
with target `b` except with probability `≤ δ ≤ 1/2`, then `majBool` errs with probability
`≤ exp(-2 * (1/2 - δ)^2 * K)`. -/
theorem coin_maj_hoeffding_le {K : Nat} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (b : Bool) (out : Fin K → Seed → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ12 : δ ≤ 1 / 2)
    (hE : ∀ i : Fin K,
      ((Finset.univ.filter fun s : Seed => out i s != b).card : ℝ) / (Fintype.card Seed : ℝ) ≤ δ) :
    probEvent (unifProbDist (Fin K → Seed)) (fun ω => majBool K (fun i => out i (ω i)) != b) ≤
      Real.exp (-2 * (1 / 2 - δ) ^ 2 * (K : ℝ)) := by
  let X : Fin K → (Fin K → Seed) → Bool := fun i ω => out i (ω i) != b
  refine le_trans (probEvent_mono _ fun ω hω => ?_) (ik10_hoeffding_upper (unifProbDist (Fin K → Seed)) X
    hδ0 hδ12 (by norm_num) (hasAllSubsetProdBound_unifPi (fun i s => out i s != b) hδ0 hE))
  have hlt_split : (Finset.univ.filter fun i : Fin K => out i (ω i) = b).card + hitCount X ω = K := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin K => out i (ω i) = b)
        (Finset.univ.filter fun i : Fin K => X i ω = true) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, X] at h1 h2; rw [h1.2] at h2; simp at h2
    have hu : (Finset.univ.filter fun i : Fin K => out i (ω i) = b) ∪
        (Finset.univ.filter fun i : Fin K => X i ω = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, X]
      cases out i (ω i) <;> cases b <;> simp
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hu, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm
  have hhit_ge : K ≤ 2 * hitCount X ω := by
    cases b
    · have hm : majBool K (fun i => out i (ω i)) = true := by simpa using hω
      simp only [majBool, decide_eq_true_eq] at hm
      have hbad : (Finset.univ.filter fun i : Fin K => out i (ω i) = true).card ≤ hitCount X ω := by
        unfold hitCount IK10MomentMethodChernoffCore.hitSet
        exact Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, X] at hi ⊢; rw [hi]; decide
      omega
    · have hm : majBool K (fun i => out i (ω i)) = false := by simpa using hω
      simp only [majBool, decide_eq_false_iff_not] at hm; omega
  exact_mod_cast (by linarith [show (K : ℝ) ≤ 2 * (hitCount X ω : ℝ) by exact_mod_cast hhit_ge] :
    (1 / 2 : ℝ) * (K : ℝ) ≤ (hitCount X ω : ℝ))

/-- Row error rate `Pr_{y ~ unif}[P.eval x y ≠ eeFn t n x y]` for fixed Alice vector `x`. -/
noncomputable def eeRowErr {t n r : Nat} {p : Player}
    (P : RoundCommProtocol (GridVec t n) (GridVec t n) Bool p r) (x : GridVec t n) : ℝ :=
  ((Finset.univ.filter fun y : GridVec t n => P.eval x y ≠ eeFn t n x y).card : ℝ) / ((t : ℝ) ^ n)

/-- Uniform distributional error `Pr_{(x, y) ~ ν_n}[P.eval x y ≠ eeFn t n x y]`. -/
noncomputable def eeUnifErrAny {t n r : Nat} {p : Player}
    (P : RoundCommProtocol (GridVec t n) (GridVec t n) Bool p r) : ℝ :=
  ((Finset.univ.filter fun xy : GridVec t n × GridVec t n =>
    P.eval xy.1 xy.2 ≠ eeFn t n xy.1 xy.2).card : ℝ) / ((t : ℝ) ^ n * (t : ℝ) ^ n)

/-- Specialization of `eeUnifErrAny` for Alice-first protocols. -/
noncomputable abbrev eeUnifErr {t n r : Nat}
    (P : RoundCommProtocol (GridVec t n) (GridVec t n) Bool .alice r) : ℝ :=
  eeUnifErrAny P

/-- `swapPlayers` preserves uniform distributional error on `eeFn` by symmetry. -/
theorem eeUnifErrAny_swapPlayers {t n r : Nat} {p : Player}
    (P : RoundCommProtocol (GridVec t n) (GridVec t n) Bool p r) :
    eeUnifErrAny P.swapPlayers = eeUnifErrAny P := by
  unfold eeUnifErrAny
  congr 1
  congr 1
  refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    rw [RoundCommProtocol.swapPlayers_eval] at hxy
    rw [eeFn_symm t n y x]; exact hxy
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    have hx := congrArg Prod.snd heq; have hy := congrArg Prod.fst heq
    exact Prod.ext hx hy
  · intro ⟨x, y⟩ hxy
    refine ⟨(y, x), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    rw [RoundCommProtocol.swapPlayers_eval, eeFn_symm t n y x]
    exact hxy

/-- Averaging identity `eeUnifErrAny P = (∑ x, eeRowErr P x) / t^n`. -/
theorem eeUnifErrAny_eq_avg_rowErr {t n r : Nat} {p : Player} [NeZero t]
    (P : RoundCommProtocol (GridVec t n) (GridVec t n) Bool p r) :
    eeUnifErrAny P = (∑ x : GridVec t n, eeRowErr P x) / ((t : ℝ) ^ n) := by
  unfold eeUnifErrAny eeRowErr
  rw [← Finset.sum_div, div_div]
  congr 1
  have hcard_eq : (Finset.univ.filter fun xy : GridVec t n × GridVec t n =>
      P.eval xy.1 xy.2 ≠ eeFn t n xy.1 xy.2).card =
      ∑ x : GridVec t n, (Finset.univ.filter fun y : GridVec t n =>
        P.eval x y ≠ eeFn t n x y).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [hcard_eq, Nat.cast_sum]

/-- **`ST13` Lemma 2 (`lem:determine-s`, Large Constant-First-Message Low-Error Subset):**
If `P` sends `≤ c` bits per round (`1 ≤ r`) and has `≤ ε` error on `ν_n`, then there exist a fixed
first message `m₀` (with continuation `Q_bob`) and `S ⊆ [t]^n` with `|S| * 2^{c + 1} ≥ t^n` such that
every `x ∈ S` matches `Q_bob.eval x y = P.eval x y` and has row error `≤ 2 * ε`. -/
theorem st13_lemma2_determine_s {t n r : Nat} [NeZero t] (hr : 1 ≤ r)
    (P : RoundCommProtocol (GridVec t n) (GridVec t n) Bool .alice r)
    (c : Nat) (hc : P.maxMsgBits ≤ c) {ε : ℝ} (hε0 : 0 ≤ ε) (herr : eeUnifErr P ≤ ε) :
    ∃ (S : Finset (GridVec t n))
      (Q_bob : RoundCommProtocol (GridVec t n) (GridVec t n) Bool .bob (r - 1)),
      S.Nonempty ∧
      Q_bob.maxMsgBits ≤ c ∧
      t ^ n ≤ 2 ^ (c + 1) * S.card ∧
      (∀ x ∈ S, (∀ y, P.eval x y = Q_bob.eval x y) ∧ eeRowErr P x ≤ 2 * ε) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  cases P with
  | sendMsg bits msg next =>
      have ht_pos : 0 < t := NeZero.pos t
      have hbits_le : bits ≤ c := le_trans RoundCommProtocol.first_bits_le_maxMsgBits hc
      have hnext_le : ∀ m, (next m).maxMsgBits ≤ c := fun m =>
        le_trans (RoundCommProtocol.next_maxMsgBits_le m) hc
      let G := Finset.univ.filter fun x : GridVec t n => eeRowErr (.sendMsg bits msg next) x ≤ 2 * ε
      have hsum_le : ∑ x : GridVec t n, eeRowErr (.sendMsg bits msg next) x ≤ ε * (t : ℝ) ^ n := by
        have hdiv := eeUnifErrAny_eq_avg_rowErr (.sendMsg bits msg next)
        have herrA : eeUnifErrAny (.sendMsg bits msg next) ≤ ε := herr
        rwa [hdiv, div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ n)] at herrA
      have hG_ge : t ^ n ≤ 2 * G.card := by
        by_cases hε0' : ε = 0
        · have havg : (∑ x : GridVec t n, eeRowErr (.sendMsg bits msg next) x) = 0 :=
            le_antisymm (by simpa [hε0'] using hsum_le)
              (Finset.sum_nonneg fun _ _ => by unfold eeRowErr; positivity)
          have hG_univ : G = Finset.univ := by
            ext x; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hε0', mul_zero]
            rw [← havg]
            exact Finset.single_le_sum (fun _ _ => by unfold eeRowErr; positivity) (Finset.mem_univ x)
          rw [hG_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega
        · have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε0')
          let B := Finset.univ.filter fun x : GridVec t n => 2 * ε < eeRowErr (.sendMsg bits msg next) x
          have hmarkov : (B.card : ℝ) * (2 * ε) ≤ ε * ((t : ℝ) ^ n) :=
            calc (B.card : ℝ) * (2 * ε) ≤ ∑ x ∈ B, eeRowErr (.sendMsg bits msg next) x := by
                  rw [← nsmul_eq_mul, ← Finset.sum_const]
                  exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
              _ ≤ ∑ x : GridVec t n, eeRowErr (.sendMsg bits msg next) x :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => by unfold eeRowErr; positivity
              _ ≤ ε * ((t : ℝ) ^ n) := hsum_le
          have hB_le : 2 * B.card ≤ t ^ n := by exact_mod_cast (by nlinarith : (2 * B.card : ℝ) ≤ (t : ℝ) ^ n)
          have hpart : G.card + B.card = t ^ n := by
            have hdisj : Disjoint G B := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [G, B, Finset.mem_filter] at hx1 hx2; linarith
            have hu : G ∪ B = Finset.univ := by
              ext x; simp only [G, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              exact iff_true_intro (le_or_gt _ _)
            have hc_sum := Finset.card_union_of_disjoint hdisj
            rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc_sum; exact hc_sum.symm
          omega
      have hpig : ∃ m0 : Fin (2 ^ bits), G.card ≤ 2 ^ bits * (G.filter fun x => msg x = m0).card := by
        have hsum : (∑ m : Fin (2 ^ bits), (G.filter fun x => msg x = m).card) = G.card := by
          simp_rw [Finset.card_eq_sum_ones]
          exact Finset.sum_fiberwise_of_maps_to (s := G) (t := Finset.univ) (g := msg)
            (fun _ _ => Finset.mem_univ _) _
        by_contra hnone; push Not at hnone
        have hne_fin : (Finset.univ : Finset (Fin (2 ^ bits))).Nonempty :=
          ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        have hsum_mul : 2 ^ bits * (∑ m : Fin (2 ^ bits), (G.filter fun x => msg x = m).card) <
            ∑ _m : Fin (2 ^ bits), G.card := by
          rw [Finset.mul_sum]; exact Finset.sum_lt_sum_of_nonempty hne_fin fun m _ => hnone m
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hsum_mul; omega
      obtain ⟨m0, hm0⟩ := hpig
      let S := G.filter fun x => msg x = m0
      have hS_bound : t ^ n ≤ 2 ^ (c + 1) * S.card :=
        calc t ^ n ≤ 2 * G.card := hG_ge
          _ ≤ 2 * (2 ^ bits * S.card) := Nat.mul_le_mul_left 2 hm0
          _ ≤ 2 * (2 ^ c * S.card) := Nat.mul_le_mul_left 2
              (Nat.mul_le_mul_right S.card (Nat.pow_le_pow_right (by decide) hbits_le))
          _ = 2 ^ (c + 1) * S.card := by rw [Nat.pow_succ]; ring
      have hS_ne : S.Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
        rw [hE, Finset.card_empty, mul_zero] at hS_bound; have := pow_pos ht_pos n; omega
      refine ⟨S, next m0, hS_ne, hnext_le m0, hS_bound, fun x hx => ?_⟩
      refine ⟨fun y => ?_, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩
      change (next (msg x)).eval x y = (next m0).eval x y; rw [(Finset.mem_filter.mp hx).2]

private theorem card_grid_mem {N t : Nat} (dom : Fin N → Finset (Fin t)) :
    (Finset.univ.filter fun x : GridVec t N => ∀ i : Fin N, x i ∈ dom i).card = ∏ i : Fin N, (dom i).card := by
  rw [← Fintype.card_coe]
  have hpi : Fintype.card ↥(Finset.univ.filter fun x : GridVec t N => ∀ i : Fin N, x i ∈ dom i) =
      Fintype.card (∀ i : Fin N, ↥(dom i)) :=
    Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ i => ⟨y i, (Finset.mem_filter.mp hy).2 i⟩
        invFun := fun g => ⟨fun i => (g i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  rw [hpi, Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => Fintype.card_coe (dom j)

/-- Number of `[t]^N` vectors agreeing with `f` on `J`. -/
theorem card_grid_eqOn {N t : Nat} (J : Finset (Fin N)) (f : Fin N → Fin t) :
    (Finset.univ.filter fun x : GridVec t N => ∀ i ∈ J, x i = f i).card = t ^ (N - J.card) := by
  let dom : Fin N → Finset (Fin t) := fun i => if i ∈ J then {f i} else Finset.univ
  have heq : (Finset.univ.filter fun x : GridVec t N => ∀ i ∈ J, x i = f i) =
      Finset.univ.filter fun x : GridVec t N => ∀ i, x i ∈ dom i := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, dom]
    exact ⟨fun h i => by by_cases hi : i ∈ J <;> simp [hi, h], fun h i hi => by simpa [hi] using h i⟩
  rw [heq, card_grid_mem, ← Finset.prod_sdiff (Finset.subset_univ J)]
  have h1 : ∏ i ∈ J, (dom i).card = 1 := Finset.prod_eq_one fun i hi => by simp [dom, hi]
  have hc : (Finset.univ \ J).card = N - J.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ i ∈ Finset.univ \ J, (dom i).card = t ^ (N - J.card) := by
    calc ∏ i ∈ Finset.univ \ J, (dom i).card
        = ∏ _i ∈ Finset.univ \ J, t := Finset.prod_congr rfl fun i hi => by
            simp [dom, (Finset.mem_sdiff.mp hi).2]
      _ = t ^ (N - J.card) := by rw [Finset.prod_const, hc]
  rw [h2, h1, mul_one]

private theorem pow_div_three_le_factorial (R : Nat) : ((R : ℝ) / 3) ^ R ≤ (Nat.factorial R : ℝ) := by
  induction R with
  | zero => norm_num
  | succ R ih =>
      rcases Nat.eq_zero_or_pos R with rfl | hR_pos
      · norm_num
      have h1e : (1 + 1 / (R : ℝ)) ^ R ≤ Real.exp 1 := by
        have h1 : 1 + 1 / (R : ℝ) ≤ Real.exp (1 / (R : ℝ)) := by linarith [Real.add_one_le_exp (1 / (R : ℝ))]
        calc (1 + 1 / (R : ℝ)) ^ R ≤ (Real.exp (1 / (R : ℝ))) ^ R := pow_le_pow_left₀ (by positivity) h1 R
          _ = Real.exp ((R : ℝ) * (1 / (R : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp 1 := by congr 1; field_simp [(Nat.cast_pos.mpr hR_pos).ne']
      have hratio : ((R + 1 : Nat) : ℝ) ^ R / (R : ℝ) ^ R ≤ 3 := by
        have : ((R + 1 : Nat) : ℝ) ^ R / (R : ℝ) ^ R = (1 + 1 / (R : ℝ)) ^ R := by
          rw [← div_pow]; congr 1; push_cast; field_simp [(Nat.cast_pos.mpr hR_pos).ne']
        rw [this]; linarith [h1e, Real.exp_one_lt_d9]
      have hrpow : ((R + 1 : Nat) : ℝ) ^ R ≤ 3 * (R : ℝ) ^ R :=
        (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hR_pos) R)).mp hratio
      have hstep : (((R + 1 : Nat) : ℝ) / 3) ^ (R + 1) ≤ ((R + 1 : Nat) : ℝ) * ((R : ℝ) / 3) ^ R := by
        rw [pow_succ, div_pow, div_pow, show ((R + 1 : Nat) : ℝ) = ((R : ℝ) + 1) by push_cast; ring]
        rw [show (((R : ℝ) + 1) ^ R / 3 ^ R) * (((R : ℝ) + 1) / 3) =
            ((R : ℝ) + 1) * (((R : ℝ) + 1) ^ R / (3 ^ R * 3)) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast at hrpow; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) R]
      calc (((R + 1 : Nat) : ℝ) / 3) ^ (R + 1) ≤ ((R + 1 : Nat) : ℝ) * ((R : ℝ) / 3) ^ R := hstep
        _ ≤ ((R + 1 : Nat) : ℝ) * (Nat.factorial R : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (Nat.factorial (R + 1) : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring

/-- Binomial upper bound `choose m R ≤ (3m/R)^R` (`1 ≤ R`). -/
theorem choose_le_three_div_pow {m R : Nat} (hR : 1 ≤ R) :
    (Nat.choose m R : ℝ) ≤ (3 * (m : ℝ) / (R : ℝ)) ^ R := by
  have hmul_r : (Nat.factorial R : ℝ) * (Nat.choose m R : ℝ) ≤ (m : ℝ) ^ R := by
    exact_mod_cast (by rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow m R)
  have hpow_pos : (0 : ℝ) < ((R : ℝ) / 3) ^ R := pow_pos (div_pos (by exact_mod_cast hR) (by norm_num)) R
  have hle : ((R : ℝ) / 3) ^ R * (Nat.choose m R : ℝ) ≤ (m : ℝ) ^ R :=
    (mul_le_mul_of_nonneg_right (pow_div_three_le_factorial R) (Nat.cast_nonneg _)).trans hmul_r
  refine ((le_div_iff₀' hpow_pos).mpr hle).trans_eq ?_
  rw [div_pow, div_pow, div_div_eq_mul_div, ← mul_pow]; congr 1; ring

private theorem card_ballI_match_le {N t m R : Nat} (I : Finset (Fin N)) (hI : I.card = m)
    (x' : GridVec t N) :
    (Finset.univ.filter fun x : GridVec t N => R ≤ matchCountOn I x x').card ≤
      Nat.choose m R * t ^ (N - R) := by
  by_cases hRm : R ≤ m
  · let cover := (I.powersetCard R).biUnion fun J => Finset.univ.filter fun x : GridVec t N =>
        ∀ i ∈ J, x i = x' i
    have hsub : (Finset.univ.filter fun x : GridVec t N => R ≤ matchCountOn I x x') ⊆ cover := by
      intro x hx
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr
        ⟨fun i hi => (Finset.mem_filter.mp (hJsub hi)).1, hJcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.mp (hJsub hi)).2⟩⟩
    calc (Finset.univ.filter fun x : GridVec t N => R ≤ matchCountOn I x x').card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ J ∈ I.powersetCard R, (Finset.univ.filter fun x : GridVec t N => ∀ i ∈ J, x i = x' i).card :=
          Finset.card_biUnion_le
      _ = ∑ J ∈ I.powersetCard R, t ^ (N - R) := Finset.sum_congr rfl fun J hJ => by
          rw [card_grid_eqOn, (Finset.mem_powersetCard.mp hJ).2]
      _ = Nat.choose m R * t ^ (N - R) := by rw [Finset.sum_const, Finset.card_powersetCard, hI, smul_eq_mul]
  · have he : (Finset.univ.filter fun x : GridVec t N => R ≤ matchCountOn I x x') = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x _
      have hle : matchCountOn I x x' ≤ m := hI ▸ Finset.card_filter_le _ _
      omega
    rw [he, Finset.card_empty]; exact Nat.zero_le _

/-- Lower/upper bounds `(3/4) ≤ (1 - 1/(4n))^n ≤ exp(-1/4)`. -/
theorem one_sub_inv4_pow_bounds {n : Nat} (hn : 1 ≤ n) :
    (3 : ℝ) / 4 ≤ (1 - 1 / (4 * (n : ℝ))) ^ n ∧
      (1 - 1 / (4 * (n : ℝ))) ^ n ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1_4n : (1 : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * n)
  have hneg : -(2 : ℝ) ≤ -(1 / (4 * (n : ℝ))) := by linarith [(div_le_one (by positivity : (0 : ℝ) < 4 * n)).mpr h1_4n]
  have hlo : (3 : ℝ) / 4 ≤ (1 - 1 / (4 * (n : ℝ))) ^ n := by
    have h1 := one_add_mul_le_pow hneg n
    have hmul : (n : ℝ) * -(1 / (4 * (n : ℝ))) = -(1 / 4 : ℝ) := by field_simp [hn_ne]
    calc (3 : ℝ) / 4 = 1 + (n : ℝ) * -(1 / (4 * (n : ℝ))) := by rw [hmul]; ring
      _ ≤ (1 + -(1 / (4 * (n : ℝ)))) ^ n := h1
      _ = (1 - 1 / (4 * (n : ℝ))) ^ n := by rw [sub_eq_add_neg]
  have hbase_nn : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact h1_4n
  have hle_exp : 1 - 1 / (4 * (n : ℝ)) ≤ Real.exp (-(1 / (4 * (n : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (4 * (n : ℝ))))]
  have hhi : (1 - 1 / (4 * (n : ℝ))) ^ n ≤ Real.exp (-(1 / 4 : ℝ)) :=
    calc (1 - 1 / (4 * (n : ℝ))) ^ n ≤ (Real.exp (-(1 / (4 * (n : ℝ))))) ^ n :=
          pow_le_pow_left₀ hbase_nn hle_exp n
      _ = Real.exp ((n : ℝ) * -(1 / (4 * (n : ℝ)))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-(1 / 4 : ℝ)) := by congr 1; field_simp [hn_ne]
  exact ⟨hlo, hhi⟩

/-- Lower bound `77/100 < ((t - 1)/t)^N` for `5 ≤ N` and `4N ≤ t`. -/
theorem pow_one_sub_gt_77 {t N : Nat} (hN : 5 ≤ N) (ht : 4 * N ≤ t) :
    (77 : ℝ) / 100 < (((t - 1 : Nat) : ℝ) / (t : ℝ)) ^ N := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hbase : 1 - 1 / (4 * (N : ℝ)) ≤ ((t - 1 : Nat) : ℝ) / (t : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), sub_div, Nat.cast_one, div_self ht_pos.ne', sub_le_sub_iff_left]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ht)
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by
    rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 4 * N)) hbase N)
  by_cases hN_lt : N < 11
  · interval_cases N <;> norm_num
  · have hN11 : 11 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hx_pos : 0 < 1 - 1 / (4 * (N : ℝ)) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < 4 * N)
    have hrec : (1 - 1 / (4 * (N : ℝ)))⁻¹ = 1 + 1 / (4 * (N : ℝ) - 1) := by
      field_simp [hN_pos.ne', (by linarith [show (11 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN11] : 4 * (N : ℝ) - 1 ≠ 0)]
      ring
    have hexp_bound : (1 - 1 / (4 * (N : ℝ)))⁻¹ ^ N ≤ Real.exp ((11 : ℝ) / 43) :=
      calc _ ≤ (Real.exp (1 / (4 * (N : ℝ) - 1))) ^ N :=
            pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le)
              (by rw [hrec]; linarith [Real.add_one_le_exp (1 / (4 * (N : ℝ) - 1))]) N
        _ = Real.exp ((N : ℝ) / (4 * (N : ℝ) - 1)) := by rw [← Real.exp_nat_mul, mul_one_div]
        _ ≤ Real.exp ((11 : ℝ) / 43) := Real.exp_le_exp.mpr (by
            rw [div_le_div_iff₀ (by linarith [show (11 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN11]) (by norm_num)]
            linarith [show (11 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN11])
    have h100 : Real.exp ((11 : ℝ) / 43) < 100 / 77 := by
      have hp43 : (Real.exp ((11 : ℝ) / 43)) ^ 43 < (100 / 77 : ℝ) ^ 43 := by
        rw [← Real.exp_nat_mul, show (43 : Nat) * ((11 : ℝ) / 43) = (11 : Nat) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
              pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
          _ < (100 / 77 : ℝ) ^ 43 := by norm_num
      exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by norm_num : 43 ≠ 0)).mp hp43
    have hinv := inv_strictAnti₀ (pow_pos (inv_pos.mpr hx_pos) N) (lt_of_le_of_lt hexp_bound h100)
    rw [inv_pow, inv_inv] at hinv; linarith

/-- **`ST13` Zero-Round / Terminal Lower Bound Helper (`lem:terminal`):**
For every `n ≥ 1` and every `0`-round protocol `Q` (Alice- or Bob-local) on `EE_n` (`t = 4 * n`),
`eeUnifErrAny Q ≥ 0.22`. -/
theorem zeroRound_elem_err_ge_022 {n : Nat} (hn : 1 ≤ n) {p : Player}
    (Q : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool p 0) :
    (22 : ℝ) / 100 ≤ eeUnifErrAny Q := by
  have herr_eq : ∀ Q0 : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .bob 0,
      (22 : ℝ) / 100 ≤ eeUnifErrAny Q0 := by
    intro Q0; cases Q0 with
    | localOut _ f =>
        have hdisj_card : ∀ y : GridVec (4 * n) n,
            (Finset.univ.filter fun x : GridVec (4 * n) n => eeFn (4 * n) n x y = false).card = (4 * n - 1) ^ n := by
          intro y
          rw [show (Finset.univ.filter fun x : GridVec (4 * n) n => eeFn (4 * n) n x y = false) =
              Finset.univ.filter fun x : GridVec (4 * n) n => ∀ i : Fin n, x i ∈ Finset.univ.erase (y i) by
            ext x; unfold eeFn; simp [Finset.mem_erase, eq_comm], card_grid_mem,
            Finset.prod_congr rfl fun i _ =>
              by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin],
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hsub : (((4 * n - 1 : Nat) : ℝ)) = ((4 * n : Nat) : ℝ) * (1 - 1 / (4 * (n : ℝ))) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 4 * n)]; push_cast
          field_simp [(by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)]
        have hpow_b := one_sub_inv4_pow_bounds hn
        have hexp_14 : Real.exp (-(1 / 4 : ℝ)) < 78 / 100 := by
          have h128 : (12821 / 10000 : ℝ) ^ 4 < Real.exp 1 :=
            lt_trans (by norm_num) Real.exp_one_gt_d9
          have hpow : (Real.exp (-(1 / 4 : ℝ))) ^ 4 < (10000 / 12821 : ℝ) ^ 4 := by
            rw [← Real.exp_nat_mul, show (4 : Nat) * (-(1 / 4 : ℝ)) = -1 by norm_num, Real.exp_neg,
              show (10000 / 12821 : ℝ) ^ 4 = ((12821 / 10000 : ℝ) ^ 4)⁻¹ by norm_num]
            exact inv_strictAnti₀ (by positivity) h128
          linarith [(pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by norm_num : 4 ≠ 0)).mp hpow]
        have hlo : (3 : ℝ) / 4 * ((4 * n : Nat) : ℝ) ^ n ≤ (((4 * n - 1 : Nat) : ℝ)) ^ n := by
          rw [hsub, mul_pow, mul_comm (3 / 4 : ℝ)]; exact mul_le_mul_of_nonneg_left hpow_b.1 (by positivity)
        have hhi : (((4 * n - 1 : Nat) : ℝ)) ^ n ≤ ((78 : ℝ) / 100) * ((4 * n : Nat) : ℝ) ^ n := by
          rw [hsub, mul_pow, mul_comm ((78 : ℝ) / 100)]
          exact mul_le_mul_of_nonneg_left (hpow_b.2.trans hexp_14.le) (by positivity)
        have hcol : ∀ y : GridVec (4 * n) n, ((22 : ℝ) / 100) * ((4 * n : Nat) : ℝ) ^ n ≤
            ((Finset.univ.filter fun x : GridVec (4 * n) n =>
              (RoundCommProtocol.localOut .bob f).eval x y ≠ eeFn (4 * n) n x y).card : ℝ) := fun y => by
          cases hfy : f y
          · have hc : (Finset.univ.filter fun x : GridVec (4 * n) n =>
                (RoundCommProtocol.localOut .bob f).eval x y ≠ eeFn (4 * n) n x y) =
                Finset.univ \ (Finset.univ.filter fun x : GridVec (4 * n) n => eeFn (4 * n) n x y = false) := by
              ext x; simp [RoundCommProtocol.eval, hfy]
            rw [hc, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, hdisj_card y, Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) n),
              Nat.cast_pow, Nat.cast_pow]; linarith
          · rw [show (Finset.univ.filter fun x : GridVec (4 * n) n =>
                (RoundCommProtocol.localOut .bob f).eval x y ≠ eeFn (4 * n) n x y).card = (4 * n - 1) ^ n by
              rw [← hdisj_card y]; congr 1; ext x; simp [RoundCommProtocol.eval, hfy], Nat.cast_pow]
            exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (22 : ℝ) / 100 ≤ 3 / 4) (by positivity)) hlo
        unfold eeUnifErrAny; rw [le_div_iff₀ (by positivity)]
        have hsum_card : ((Finset.univ.filter fun xy : GridVec (4 * n) n × GridVec (4 * n) n =>
            (RoundCommProtocol.localOut .bob f).eval xy.1 xy.2 ≠ eeFn (4 * n) n xy.1 xy.2).card : ℝ) =
            ∑ y : GridVec (4 * n) n, ((Finset.univ.filter fun x : GridVec (4 * n) n =>
              (RoundCommProtocol.localOut .bob f).eval x y ≠ eeFn (4 * n) n x y).card : ℝ) := by
          rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm, Nat.cast_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
        rw [hsum_card]
        calc ((22 : ℝ) / 100) * (((4 * n : Nat) : ℝ) ^ n * ((4 * n : Nat) : ℝ) ^ n)
            = ∑ _y : GridVec (4 * n) n, ((22 : ℝ) / 100) * ((4 * n : Nat) : ℝ) ^ n := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]; ring
          _ ≤ _ := Finset.sum_le_sum fun y _ => hcol y
  cases p
  · rw [← eeUnifErrAny_swapPlayers Q]; exact herr_eq Q.swapPlayers
  · exact herr_eq Q

/-- **`ST13` Theorem 2 (`thm:singleround`, Deterministic `1`-Round `Ω(n log n)` Lower Bound):**
Every `1`-round deterministic protocol for `EE_n` (`t = 4 * n`, `n ≥ 1`) with error `≤ 1 / 56` on
`ν_n` sends at least `(n / 2) * log₂ n - 2` bits. -/
theorem st13_theorem2_elem_det {n c : Nat} (hn : 1 ≤ n)
    (P : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice 1)
    (hc : P.maxMsgBits ≤ c) (herr : eeUnifErr P ≤ (1 : ℝ) / 56) :
    (n : ℝ) / 2 * Real.logb 2 (n : ℝ) - 2 ≤ (c : ℝ) := by
  have hc1 : 1 ≤ c := by
    by_contra hc0; have h0 : P.maxMsgBits = 0 := by omega
    have hzero := zeroRound_elem_err_ge_022 hn (collapseZero P h0).2
    have hsame : eeUnifErrAny (collapseZero P h0).2 = eeUnifErr P := by
      unfold eeUnifErrAny eeUnifErr; congr 1; congr 1
      exact congrArg Finset.card (by ext xy; simp [collapseZero_eval P h0 xy.1 xy.2])
    linarith
  by_cases hn4 : n < 4
  · have hlog_le : Real.logb 2 (n : ℝ) ≤ 2 :=
      calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 4 :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn) (by exact_mod_cast (by omega : n ≤ 4))
        _ = Real.logb 2 ((2 : ℝ) ^ (2 : Nat)) := by norm_num
        _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (n : ℝ) / 2)
    have : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
    have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
    linarith
  · have hn_ge4 : 4 ≤ n := by omega
    have : NeZero (4 * n) := ⟨by omega⟩
    let t := 4 * n
    obtain ⟨S, Q_bob, hS_ne, _, hS_bound, hS_prop⟩ :=
      st13_lemma2_determine_s (t := t) (n := n) (r := 1) le_rfl P c hc (by norm_num) herr
    cases hQb : Q_bob with
    | localOut _ f =>
        have hf_eq : ∀ x ∈ S, ∀ y, P.eval x y = f y := fun x hx y => by rw [(hS_prop x hx).1 y, hQb]; rfl
        let B := (S ×ˢ (Finset.univ : Finset (GridVec t n))).filter fun xy => f xy.2 ≠ eeFn t n xy.1 xy.2
        have hB_le : (B.card : ℝ) ≤ (2 / 56 : ℝ) * (S.card : ℝ) * ((t : ℝ) ^ n) := by
          have hsum_row : (B.card : ℝ) = ∑ x ∈ S, ((Finset.univ.filter fun y => f y ≠ eeFn t n x y).card : ℝ) := by
            exact_mod_cast (by rw [Finset.card_filter, Finset.sum_product]
                               exact Finset.sum_congr rfl fun _ _ => by rw [Finset.card_filter])
          rw [hsum_row]
          have hrow_le : ∀ x ∈ S, ((Finset.univ.filter fun y => f y ≠ eeFn t n x y).card : ℝ) ≤
              (2 / 56 : ℝ) * ((t : ℝ) ^ n) := fun x hx => by
            have hrx := (hS_prop x hx).2
            rw [show (Finset.univ.filter fun y => f y ≠ eeFn t n x y) =
                Finset.univ.filter fun y => P.eval x y ≠ eeFn t n x y by ext y; simp [hf_eq x hx y]]
            unfold eeRowErr at hrx; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ n)] at hrx; linarith
          calc ∑ x ∈ S, _ ≤ ∑ _x ∈ S, (2 / 56 : ℝ) * ((t : ℝ) ^ n) := Finset.sum_le_sum hrow_le
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        let Z := (S ×ˢ (S ×ˢ (Finset.univ : Finset (GridVec t n)))).filter
          fun xxy => eeFn t n xxy.1 xxy.2.2 = true ∧ eeFn t n xxy.2.1 xxy.2.2 = false
        have hZ_ub : Z.card ≤ B.card * S.card := by
          rw [← Finset.card_product]
          refine Finset.card_le_card_of_injOn
            (fun xxy => if f xxy.2.2 = false then ((xxy.1, xxy.2.2), xxy.2.1) else ((xxy.2.1, xxy.2.2), xxy.1)) ?_ ?_
          · intro xxy hx
            rcases Finset.mem_filter.mp hx with ⟨hp, hee1, hee2⟩
            rcases Finset.mem_product.mp hp with ⟨hx1, hx23⟩; rcases Finset.mem_product.mp hx23 with ⟨hx2, _⟩
            dsimp only; split_ifs with hf0
            · exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hx1, Finset.mem_univ _⟩, by rw [hf0, hee1]; decide⟩, hx2⟩)
            · have hf1 := Bool.eq_true_of_not_eq_false hf0
              exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hx2, Finset.mem_univ _⟩, by rw [hf1, hee2]; decide⟩, hx1⟩)
          · intro a ha b hb heq
            have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2
            dsimp only at heq; split_ifs at heq with hfa hfb
            · exact Prod.ext (congrArg (·.1.1) heq) (Prod.ext (congrArg (·.2) heq) (congrArg (·.1.2) heq))
            · have h1 := congrArg (·.1.1) heq; have h3 := congrArg (·.1.2) heq
              have := ha2.1; rw [h1, h3] at this; rw [this] at hb2; exact absurd hb2.2 (by decide)
            · have h1 := congrArg (·.1.1) heq; have h3 := congrArg (·.1.2) heq
              have := hb2.1; rw [← h1, ← h3] at this; rw [this] at ha2; exact absurd ha2.2 (by decide)
            · exact Prod.ext (congrArg (·.2) heq) (Prod.ext (congrArg (·.1.1) heq) (congrArg (·.1.2) heq))
        have hpair_lb : ∀ x x' : GridVec t n, matchCountOn Finset.univ x x' ≤ n / 2 →
            ((t : ℝ) ^ n) / 14 < ((Finset.univ.filter fun y : GridVec t n =>
              eeFn t n x y = true ∧ eeFn t n x' y = false).card : ℝ) := fun x x' hm => by
          let diffs := Finset.univ.filter fun i : Fin n => x i ≠ x' i
          have hdiffs_card : diffs.card + matchCountOn Finset.univ x x' = n := by
            unfold matchCountOn
            have hdisj : Disjoint diffs (Finset.univ.filter fun i : Fin n => x i = x' i) := by
              rw [Finset.disjoint_left]; intro i h1 h2; simp only [diffs, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
            have hu : diffs ∪ (Finset.univ.filter fun i : Fin n => x i = x' i) = Finset.univ := by
              ext i; simp only [diffs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              exact iff_true_intro (ne_or_eq _ _)
            rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
          let goodY (i : Fin n) := Finset.univ.filter fun y : GridVec t n =>
            y i = x i ∧ ∀ j : Fin n, j ≠ i → y j ≠ x j ∧ y j ≠ x' j
          have hgoodY_sub : ∀ i ∈ diffs, goodY i ⊆ Finset.univ.filter fun y : GridVec t n =>
              eeFn t n x y = true ∧ eeFn t n x' y = false := fun i hi y hy => by
            simp only [diffs, Finset.mem_filter] at hi
            simp only [goodY, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            refine ⟨by unfold eeFn; simpa using ⟨i, hy.1.symm⟩, ?_⟩
            unfold eeFn; simp only [decide_eq_false_iff_not, not_exists]; intro j
            by_cases hji : j = i
            · subst hji; rw [hy.1]; exact Ne.symm hi.2
            · exact (hy.2 j hji).2.symm
          have hgoodY_disj : Set.PairwiseDisjoint (diffs : Set (Fin n)) goodY := fun _ _ i₂ _ hne => by
            rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂
            exact ((Finset.mem_filter.mp hy₁).2.2 i₂ hne.symm).1 (Finset.mem_filter.mp hy₂).2.1
          have hgoodY_card : ∀ i : Fin n, (t - 2) ^ (n - 1) ≤ (goodY i).card := fun i => by
            let dom : Fin n → Finset (Fin t) := fun j => if j = i then {x i} else Finset.univ \ {x j, x' j}
            have hbi : (Finset.univ.filter fun y : GridVec t n => ∀ j : Fin n, y j ∈ dom j) ⊆ goodY i :=
              fun y hy => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, dom] at hy
              simp only [goodY, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by have hi := hy i; simpa using hi, fun j hji => ?_⟩
              have hj := hy j
              simp only [hji, ↓reduceIte, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              exact hj.2
            refine le_trans ?_ (Finset.card_le_card hbi); rw [card_grid_mem]
            rw [← Finset.prod_erase_mul _ (fun j => (dom j).card) (Finset.mem_univ i),
              show (dom i).card = 1 by simp [dom], mul_one]
            calc (t - 2) ^ (n - 1) = ∏ _j ∈ Finset.univ.erase i, (t - 2) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                    Finset.card_univ, Fintype.card_fin]
              _ ≤ ∏ j ∈ Finset.univ.erase i, (dom j).card := by
                  gcongr with j hj
                  simp only [dom, (Finset.mem_erase.mp hj).1, ↓reduceIte,
                    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                  have : ({x j, x' j} : Finset (Fin t)).card ≤ 2 := Finset.card_le_two; omega
          have hcard_le_union : diffs.card * (t - 2) ^ (n - 1) ≤
              (Finset.univ.filter fun y : GridVec t n => eeFn t n x y = true ∧ eeFn t n x' y = false).card :=
            calc diffs.card * (t - 2) ^ (n - 1) = ∑ _i ∈ diffs, (t - 2) ^ (n - 1) :=
                  by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ i ∈ diffs, (goodY i).card := Finset.sum_le_sum fun i _ => hgoodY_card i
              _ = (diffs.biUnion goodY).card := (Finset.card_biUnion hgoodY_disj).symm
              _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr hgoodY_sub)
          have h47 : (4 : ℝ) / 7 < (1 - 1 / (2 * (n : ℝ))) ^ (n - 1) := by
            have hexp_half : (4 : ℝ) / 7 < Real.exp (-(1 / 2 : ℝ)) := by
              have hpow : (4 / 7 : ℝ) ^ 2 < (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
                rw [← Real.exp_nat_mul, show (2 : Nat) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.exp_neg,
                  show (4 / 7 : ℝ) ^ 2 = ((7 / 4 : ℝ) ^ 2)⁻¹ by norm_num]
                exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
              exact (pow_lt_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num : 2 ≠ 0)).mp hpow
            have hx_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
              rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < 2 * n)
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
            have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
            have hrec : (1 - 1 / (2 * (n : ℝ)))⁻¹ = 1 + 1 / (2 * (n : ℝ) - 1) := by field_simp [hn_ne, hden]; ring
            have hle_exp : (1 - 1 / (2 * (n : ℝ)))⁻¹ ^ (n - 1) ≤ Real.exp (1 / 2 : ℝ) :=
              calc _ ≤ (Real.exp (1 / (2 * (n : ℝ) - 1))) ^ (n - 1) := pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le)
                    (by rw [hrec]; linarith [Real.add_one_le_exp (1 / (2 * (n : ℝ) - 1))]) (n - 1)
                _ = Real.exp (((n - 1 : Nat) : ℝ) / (2 * (n : ℝ) - 1)) := by rw [← Real.exp_nat_mul, mul_one_div]
                _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by
                    rw [div_le_div_iff₀ (by linarith) (by norm_num), Nat.cast_sub (by omega : 1 ≤ n)]
                    push_cast; linarith)
            rw [inv_pow] at hle_exp
            have h1 := inv_anti₀ (by positivity : 0 < ((1 - 1 / (2 * (n : ℝ))) ^ (n - 1))⁻¹) hle_exp
            rw [inv_inv, ← Real.exp_neg] at h1; exact lt_of_lt_of_le hexp_half h1
          have ht2_eq : ((t - 2 : Nat) : ℝ) = (t : ℝ) * (1 - 1 / (2 * (n : ℝ))) := by
            rw [Nat.cast_sub (by omega : 2 ≤ t), show (t : ℝ) = 4 * (n : ℝ) by push_cast [t]; ring]
            field_simp [(by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)]; ring
          have hdiff_r : (n : ℝ) / 2 ≤ (diffs.card : ℝ) := by
            have h2d : (n : ℝ) ≤ 2 * (diffs.card : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * diffs.card)
            linarith
          have hnum : ((t : ℝ) ^ n) / 14 < (diffs.card : ℝ) * (((t - 2 : Nat) : ℝ) ^ (n - 1)) := by
            have htn_split : (t : ℝ) ^ n = (t : ℝ) * (t : ℝ) ^ (n - 1) := by
              conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
            calc ((t : ℝ) ^ n) / 14 = ((n : ℝ) / 2) * ((t : ℝ) ^ (n - 1)) * (4 / 7) := by
                  rw [htn_split, show (t : ℝ) = 4 * (n : ℝ) by push_cast [t]; ring]; ring
              _ < (diffs.card : ℝ) * ((t : ℝ) ^ (n - 1)) * (1 - 1 / (2 * (n : ℝ))) ^ (n - 1) := by
                  have hd_pos : 0 < (diffs.card : ℝ) := by linarith [show (0 : ℝ) < (n : ℝ) / 2 by positivity]
                  have : 0 < (diffs.card : ℝ) * ((t : ℝ) ^ (n - 1)) := by positivity
                  nlinarith [mul_le_mul_of_nonneg_right hdiff_r (by positivity : 0 ≤ (t : ℝ) ^ (n - 1))]
              _ = (diffs.card : ℝ) * (((t - 2 : Nat) : ℝ) ^ (n - 1)) := by rw [ht2_eq, mul_pow]; ring
          exact lt_of_lt_of_le hnum (by exact_mod_cast hcard_le_union)
        let k0 := n / 2 + 1
        have hball_ub : ∀ x : GridVec t n,
            (Finset.univ.filter fun x' : GridVec t n => n / 2 < matchCountOn Finset.univ x x').card ≤
              2 ^ n * t ^ (n - k0) := fun x => by
          have hc := card_ballI_match_le (Finset.univ : Finset (Fin n)) (Finset.card_fin n) x (R := k0)
          have hch : Nat.choose n k0 ≤ 2 ^ n := by
            rw [← Nat.sum_range_choose n]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          have hrw : (Finset.univ.filter fun x' : GridVec t n => n / 2 < matchCountOn Finset.univ x x') =
              Finset.univ.filter fun x' : GridVec t n => k0 ≤ matchCountOn Finset.univ x' x := by
            ext x'; simp only [k0, Finset.mem_filter, Finset.mem_univ, true_and]
            have hsym : matchCountOn Finset.univ x x' = matchCountOn Finset.univ x' x := by
              unfold matchCountOn; congr 1; ext i; simp [eq_comm]
            rw [hsym]; exact Nat.succ_le_iff
          rw [hrw]; exact hc.trans (Nat.mul_le_mul_right _ hch)
        have hZ_lb : (S.card : ℝ) * ((S.card : ℝ) - ((2 ^ n * t ^ (n - k0) : Nat) : ℝ)) *
              (((t : ℝ) ^ n) / 14) ≤ (Z.card : ℝ) := by
          have hsumZ : (Z.card : ℝ) = ∑ x ∈ S, ∑ x' ∈ S, ((Finset.univ.filter fun y : GridVec t n =>
              eeFn t n x y = true ∧ eeFn t n x' y = false).card : ℝ) := by
            exact_mod_cast (by
              rw [Finset.card_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_product]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.card_filter])
          rw [hsumZ]
          have hrow : ∀ x ∈ S, ((S.card : ℝ) - ((2 ^ n * t ^ (n - k0) : Nat) : ℝ)) * (((t : ℝ) ^ n) / 14) ≤
              ∑ x' ∈ S, ((Finset.univ.filter fun y : GridVec t n =>
                eeFn t n x y = true ∧ eeFn t n x' y = false).card : ℝ) := fun x _ => by
            let Sgood := S.filter fun x' => matchCountOn Finset.univ x x' ≤ n / 2
            have hSg_ge : (S.card : ℝ) - ((2 ^ n * t ^ (n - k0) : Nat) : ℝ) ≤ (Sgood.card : ℝ) := by
              have hbad : (S.filter fun x' => n / 2 < matchCountOn Finset.univ x x').card ≤ 2 ^ n * t ^ (n - k0) :=
                (Finset.card_le_card fun x' hx' => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢; exact hx'.2).trans (hball_ub x)
              have hsplit : Sgood.card + (S.filter fun x' => n / 2 < matchCountOn Finset.univ x x').card = S.card := by
                have hdisj : Disjoint Sgood (S.filter fun x' => n / 2 < matchCountOn Finset.univ x x') := by
                  rw [Finset.disjoint_left]; intro x' h1 h2; simp only [Sgood, Finset.mem_filter] at h1 h2; omega
                have hu : Sgood ∪ (S.filter fun x' => n / 2 < matchCountOn Finset.univ x x') = S := by
                  ext x'; simp only [Sgood, Finset.mem_union, Finset.mem_filter]
                  exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h =>
                    (le_or_gt (matchCountOn Finset.univ x x') (n / 2)).elim (fun hl => Or.inl ⟨h, hl⟩)
                      (fun hg => Or.inr ⟨h, hg⟩)⟩
                rw [← Finset.card_union_of_disjoint hdisj, hu]
              have : (S.card : ℝ) ≤ (Sgood.card : ℝ) + ((2 ^ n * t ^ (n - k0) : Nat) : ℝ) :=
                by exact_mod_cast (by omega : S.card ≤ Sgood.card + 2 ^ n * t ^ (n - k0))
              linarith
            calc _ ≤ (Sgood.card : ℝ) * (((t : ℝ) ^ n) / 14) := mul_le_mul_of_nonneg_right hSg_ge (by positivity)
              _ = ∑ _x' ∈ Sgood, (((t : ℝ) ^ n) / 14) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ x' ∈ Sgood, ((Finset.univ.filter fun y : GridVec t n =>
                    eeFn t n x y = true ∧ eeFn t n x' y = false).card : ℝ) :=
                  Finset.sum_le_sum fun x' hx' => (hpair_lb x x' (Finset.mem_filter.mp hx').2).le
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
          calc _ = ∑ _x ∈ S, ((S.card : ℝ) - ((2 ^ n * t ^ (n - k0) : Nat) : ℝ)) * (((t : ℝ) ^ n) / 14) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ _ := Finset.sum_le_sum hrow
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
        have htn_pos' : (0 : ℝ) < (t : ℝ) ^ n := by positivity
        have hZ_comb : (S.card : ℝ) * ((S.card : ℝ) - ((2 ^ n * t ^ (n - k0) : Nat) : ℝ)) *
              (((t : ℝ) ^ n) / 14) ≤ (2 / 56 : ℝ) * (S.card : ℝ) * (S.card : ℝ) * ((t : ℝ) ^ n) :=
          hZ_lb.trans ((by exact_mod_cast hZ_ub : (Z.card : ℝ) ≤ (B.card : ℝ) * (S.card : ℝ)).trans
            (by linarith [mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg S.card)]))
        have hS_le2 : S.card ≤ 2 * (2 ^ n * t ^ (n - k0)) := by
          have hdiv1 := le_of_mul_le_mul_right (by linarith :
            (((S.card : ℝ) - ((2 ^ n * t ^ (n - k0) : Nat) : ℝ)) / 14) * ((S.card : ℝ) * (t : ℝ) ^ n) ≤
              ((2 / 56 : ℝ) * (S.card : ℝ)) * ((S.card : ℝ) * (t : ℝ) ^ n)) (mul_pos hS_pos htn_pos')
          exact_mod_cast (by linarith : (S.card : ℝ) ≤ 2 * ((2 ^ n * t ^ (n - k0) : Nat) : ℝ))
        have hpow_nat : t ^ k0 ≤ 2 ^ (c + 2 + n) := by
          have h1 : t ^ n ≤ 2 ^ (c + 2 + n) * t ^ (n - k0) :=
            calc t ^ n ≤ 2 ^ (c + 1) * S.card := hS_bound
              _ ≤ 2 ^ (c + 1) * (2 * (2 ^ n * t ^ (n - k0))) := Nat.mul_le_mul_left _ hS_le2
              _ = 2 ^ (c + 2 + n) * t ^ (n - k0) := by
                  rw [show c + 2 + n = (c + 1) + 1 + n by omega, pow_add, pow_add, pow_one]; ring
          rw [show t ^ n = t ^ k0 * t ^ (n - k0) by rw [← pow_add, Nat.add_sub_cancel' (by omega : k0 ≤ n)]] at h1
          exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega : 0 < t))
        have hn_pow : n ^ k0 ≤ 2 ^ (c + 1) := by
          have h4k0 : 2 ^ (n + 1) ≤ 4 ^ k0 := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by dsimp only [k0]; omega)
          have hmul : 2 ^ (n + 1) * n ^ k0 ≤ 2 ^ (n + 1) * 2 ^ (c + 1) :=
            calc 2 ^ (n + 1) * n ^ k0 ≤ 4 ^ k0 * n ^ k0 := Nat.mul_le_mul_right _ h4k0
              _ = (4 * n) ^ k0 := by rw [← mul_pow]
              _ ≤ 2 ^ (c + 2 + n) := hpow_nat
              _ = 2 ^ (n + 1) * 2 ^ (c + 1) := by rw [← pow_add]; congr 1; omega
          exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
        have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (pow_pos (by exact_mod_cast hn) k0) (by exact_mod_cast hn_pow : (n : ℝ) ^ k0 ≤ (2 : ℝ) ^ (c + 1))
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlb; push_cast at hlb
        have hn2_le : (n : ℝ) / 2 ≤ (k0 : ℝ) := by
          exact_mod_cast (by linarith [show (n : ℝ) ≤ 2 * (k0 : ℝ) by exact_mod_cast (by dsimp only [k0]; omega)] :
            (n : ℝ) / 2 ≤ (k0 : ℝ))
        have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
        have := mul_le_mul_of_nonneg_right hn2_le hlog_nn
        linarith

/-- **`ST13` Theorem 2 (`thm:singleround`, Public-Coin Randomized `1`-Round `Ω(n log n)` LB):**
Any `1`-round public-coin protocol `P` for `EE_n` (`t = 4 * n`, `n ≥ 1`) with error `≤ 1 / 3` and
message length `≤ c` satisfies `(n * log₂ n - 4) / 200 ≤ c` (`c = Ω(n log n)`). -/
theorem st13_theorem2_elem_bpp {n c : Nat} (hn : 1 ≤ n)
    (P : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice 1)
    (hc : P.maxMsgBound ≤ c)
    (herr : ∀ x y : GridVec (4 * n) n,
      3 * countFin (fun s : Fin P.R => (P.prot s).eval x y != eeFn (4 * n) n x y) ≤ P.R) :
    ((n : ℝ) * Real.logb 2 (n : ℝ) - 4) / 200 ≤ (c : ℝ) := by
  have : Nonempty (Fin P.R) := ⟨⟨0, P.hR⟩⟩
  have h156 : Real.exp (-(50 : ℝ) / 9) ≤ (1 : ℝ) / 56 := by
    have hgt : (56 : ℝ) ≤ Real.exp ((50 : ℝ) / 9) :=
      calc (56 : ℝ) ≤ (2.71 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
        _ = Real.exp (5 : Nat) := (Real.exp_nat_mul 1 5).symm |>.trans (by simp)
        _ ≤ Real.exp ((50 : ℝ) / 9) := Real.exp_le_exp.mpr (by norm_num)
    have hr := inv_anti₀ (by norm_num : (0 : ℝ) < 56) hgt
    rw [← Real.exp_neg, ← neg_div] at hr; exact hr.trans (by norm_num)
  let ampProt : (Fin 100 → Fin P.R) → RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice 1 :=
    fun ω => (parallelCompose c 100 (fun i => P.prot (ω i)) (fun i => le_trans (P.maxMsg_le (ω i)) hc)
      (majBool 100)).pullback (fun x _ => x) (fun y _ => y)
  have herr_pt : ∀ x y : GridVec (4 * n) n,
      probEvent (unifProbDist (Fin 100 → Fin P.R)) (fun ω => (ampProt ω).eval x y != eeFn (4 * n) n x y) ≤
        (1 : ℝ) / 56 := fun x y => by
    have hE : ∀ _i : Fin 100, ((Finset.univ.filter fun s : Fin P.R =>
        (P.prot s).eval x y != eeFn (4 * n) n x y).card : ℝ) / (Fintype.card (Fin P.R) : ℝ) ≤ 1 / 3 := fun _ => by
      rw [Fintype.card_fin, div_le_iff₀ (by exact_mod_cast P.hR)]
      have h3 : (3 * countFin (fun s : Fin P.R => (P.prot s).eval x y != eeFn (4 * n) n x y) : ℝ) ≤ (P.R : ℝ) :=
        by exact_mod_cast herr x y
      unfold countFin at h3; push_cast at h3; linarith
    have hcoin := coin_maj_hoeffding_le (K := 100) (eeFn (4 * n) n x y) (fun _ s => (P.prot s).eval x y)
      (by norm_num) (by norm_num) hE
    rw [show -2 * ((1 : ℝ) / 2 - 1 / 3) ^ 2 * ((100 : Nat) : ℝ) = -(50 : ℝ) / 9 by norm_num] at hcoin
    simp_rw [show ∀ ω, (ampProt ω).eval x y = majBool 100 (fun i => (P.prot (ω i)).eval x y) by
      intro ω; simp [ampProt, RoundCommProtocol.pullback_eval, parallelCompose_eval]]
    exact hcoin.trans h156
  have hsum_avg : (∑ ω : Fin 100 → Fin P.R, unifDist ω * eeUnifErr (ampProt ω)) ≤ (1 : ℝ) / 56 := by
    have htn_pos : (0 : ℝ) < ((4 * n : Nat) : ℝ) ^ n * ((4 * n : Nat) : ℝ) ^ n := by positivity
    have hswap : (∑ ω : Fin 100 → Fin P.R, unifDist ω * eeUnifErr (ampProt ω)) =
        (∑ xy : GridVec (4 * n) n × GridVec (4 * n) n, probEvent (unifProbDist (Fin 100 → Fin P.R))
          (fun ω => (ampProt ω).eval xy.1 xy.2 != eeFn (4 * n) n xy.1 xy.2)) /
          (((4 * n : Nat) : ℝ) ^ n * ((4 * n : Nat) : ℝ) ^ n) := by
      have hLHS : ∀ ω, unifDist ω * eeUnifErr (ampProt ω) =
          ∑ xy : GridVec (4 * n) n × GridVec (4 * n) n,
            if ((ampProt ω).eval xy.1 xy.2 != eeFn (4 * n) n xy.1 xy.2) = true then
              unifDist ω / (((4 * n : Nat) : ℝ) ^ n * ((4 * n : Nat) : ℝ) ^ n) else 0 := fun ω => by
        unfold eeUnifErr eeUnifErrAny; rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hb : (ampProt ω).eval xy.1 xy.2 = eeFn (4 * n) n xy.1 xy.2
        · simp [hb]
        · simp [hb, div_eq_mul_inv]
      simp_rw [hLHS]; rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun xy _ => ?_
      unfold probEvent unifProbDist unifDist; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp [div_eq_mul_inv, mul_comm]
    rw [hswap, div_le_iff₀ htn_pos]
    calc _ ≤ ∑ _xy : GridVec (4 * n) n × GridVec (4 * n) n, (1 : ℝ) / 56 :=
          Finset.sum_le_sum fun xy _ => herr_pt xy.1 xy.2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  obtain ⟨ω0, hω0⟩ := exists_le_of_weighted_sum_le isDist_unifDist hsum_avg
  have hmax0 : (ampProt ω0).maxMsgBits ≤ 100 * c :=
    le_trans (le_of_eq (RoundCommProtocol.pullback_bounds _ _ _).1) (parallelCompose_maxMsgBits c 100 _ _ _)
  have hdet := st13_theorem2_elem_det hn (ampProt ω0) hmax0 hω0
  push_cast at hdet; linarith

end ProtocolToolsAndTheoremTwo

/-! ## Section 3: Random Embedding `(X, Y, X')`, Match `Lemma 6`, & `[ST13-E1]` `Lemma 8` -/

section EmbeddingAndEntropies

/-- Parameter bundle for ST13 parallel-coordinate embedding `(u, v) ∈ [t']^{n'} ↦ (X', Y) ∈ [t]^{5m}`. -/
structure EmbedCtx where
  -- Alphabet size `t` of the target `EE_{5m}` problem (`t ≥ 20 * m`).
  t : Nat
  -- Block count `m` (`n₀ = 5 * m`).
  m : Nat
  -- Product base `k` from `st13_theorem3_isoperimetry` (`|T| = k^m`).
  k : Nat
  -- Overlap threshold `M` (`ballI I M x ∩ T`).
  M : Nat
  -- Target small-instance match count `R` (`1 ≤ R ≤ n'`).
  R : Nat
  -- Repetition factor `m_rep` of small input coordinates into `I`.
  m_rep : Nat
  -- Subproblem vector dimension `n'`.
  n' : Nat
  -- Subproblem alphabet size `t'`.
  t' : Nat
  -- Alphabet positivity invariants (`hm : 1 ≤ m`, `ht : 20 * m ≤ t`, `ht' : 1 ≤ t'`).
  hm : 1 ≤ m
  ht : 20 * m ≤ t
  ht' : 1 ≤ t'
  hk1 : 1 ≤ k
  hM1 : 1 ≤ M
  hMm : M ≤ m
  hR1 : 1 ≤ R
  hn'1 : 1 ≤ n'
  hRn' : R ≤ n'
  hm_rep1 : 1 ≤ m_rep
  hrep_le : m_rep * n' ≤ m
  -- Isoperimetric subset `T ⊆ [t]^{5m}`, outside witness `x_e`, and dense index block `I`.
  T : Finset (GridVec t (5 * m))
  x_e : GridVec t (5 * m)
  I : Finset (Fin (5 * m))
  hI : I.card = m
  hT_card : T.card = k ^ m
  hx_e : x_e ∉ T

/-- Canonical `NeZero ctx.t` instance from `EmbedCtx.ht` (`20 * m ≤ t`, `1 ≤ m`). -/
instance EmbedCtx.instNeZeroT (ctx : EmbedCtx) : NeZero ctx.t :=
  ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by have := ctx.hm; omega) ctx.ht)⟩

/-- Canonical `NeZero ctx.t'` instance from `EmbedCtx.ht'` (`1 ≤ t'`). -/
instance EmbedCtx.instNeZeroT' (ctx : EmbedCtx) : NeZero ctx.t' :=
  ⟨Nat.ne_of_gt ctx.ht'⟩

/-- Canonical `NeZero (Nat.factorial (ctx.k ^ ctx.m))` instance. -/
instance EmbedCtx.instNeZeroFact (ctx : EmbedCtx) :
    NeZero (Nat.factorial (ctx.k ^ ctx.m)) :=
  ⟨Nat.factorial_ne_zero _⟩

/-- Coordinate neighborhood `N_x := B_{I, M}(x) ∩ T` used to sample `X'` from `X`. -/
def EmbedCtx.nx (ctx : EmbedCtx) (x : GridVec ctx.t (5 * ctx.m)) :
    Finset (GridVec ctx.t (5 * ctx.m)) :=
  ballI ctx.I ctx.M x ∩ ctx.T

/-- Every vector in `N_x(x)` belongs to `T` and matches `x` on at least `M` positions in `I`. -/
theorem EmbedCtx.mem_nx_iff {ctx : EmbedCtx} (x z : GridVec ctx.t (5 * ctx.m)) :
    z ∈ ctx.nx x ↔ z ∈ ctx.T ∧ ctx.M ≤ matchCountOn ctx.I x z := by
  unfold EmbedCtx.nx ballI
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

/-- Uniformly sample `X' ∈ N_x(x)` using seed `rN : Fin ((k^m)!)`, falling back to `x_e` if `N_x(x) = ∅`. -/
noncomputable def EmbedCtx.sampleNx (ctx : EmbedCtx) (x : GridVec ctx.t (5 * ctx.m))
    (rN : Fin (Nat.factorial (ctx.k ^ ctx.m))) : GridVec ctx.t (5 * ctx.m) :=
  if h : (ctx.nx x).Nonempty then
    ((Fintype.equivFin ↥(ctx.nx x)).symm
      (Fin.cast (Fintype.card_coe (ctx.nx x)).symm
        ⟨rN.val % (ctx.nx x).card, Nat.mod_lt _ h.card_pos⟩)).1
  else ctx.x_e

/-- `sampleNx` always takes values in `insert ctx.x_e ctx.T`, and in `ctx.nx x` whenever nonempty. -/
theorem EmbedCtx.sampleNx_mem {ctx : EmbedCtx} (x : GridVec ctx.t (5 * ctx.m))
    (rN : Fin (Nat.factorial (ctx.k ^ ctx.m))) :
    ctx.sampleNx x rN ∈ insert ctx.x_e ctx.T ∧
      ((ctx.nx x).Nonempty → ctx.sampleNx x rN ∈ ctx.nx x) := by
  by_cases h : (ctx.nx x).Nonempty
  · have hm : ctx.sampleNx x rN ∈ ctx.nx x := by
      unfold EmbedCtx.sampleNx; simp only [h, ↓reduceDIte]; exact Subtype.prop _
    exact ⟨Finset.mem_insert_of_mem ((ctx.mem_nx_iff x _).mp hm).1, fun _ => hm⟩
  · refine ⟨?_, fun hne => absurd hne h⟩
    unfold EmbedCtx.sampleNx; simp only [h, ↓reduceDIte]; exact Finset.mem_insert_self _ _

private theorem card_mod_eq_of_dvd {N d : Nat} (hd : 0 < d) (hdvd : d ∣ N) (a : Fin d) :
    (Finset.univ.filter fun r : Fin N => r.val % d = a.val).card = N / d := by
  obtain ⟨q, hN⟩ := hdvd
  have hdiv : N / d = q := by rw [hN, Nat.mul_div_cancel_left _ hd]
  rw [hdiv]
  refine Finset.card_eq_of_bijective
    (fun k hk => ⟨k * d + a.val, by
      have hk1 : k + 1 ≤ q := hk
      calc k * d + a.val < k * d + d := Nat.add_lt_add_left a.isLt _
        _ = (k + 1) * d := by ring
        _ ≤ q * d := Nat.mul_le_mul_right d hk1
        _ = d * q := Nat.mul_comm q d
        _ = N := hN.symm⟩) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r.val / d, Nat.div_lt_of_lt_mul (by rw [← hN]; exact r.isLt), Fin.ext ?_⟩
    dsimp only
    have := Nat.div_add_mod r.val d
    rw [hr] at this
    linarith
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mul_comm k d, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  · intro k₁ k₂ _ _ heq
    have hk_eq : k₁ * d + a.val = k₂ * d + a.val := by simpa using congrArg Fin.val heq
    have hmul_eq : k₁ * d = k₂ * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd hmul_eq

/-- Exact conditional law of `sampleNx x rN` given `x`: uniform on `N_x(x)` when nonempty, and
deterministic `x_e` when `N_x(x) = ∅`. -/
theorem EmbedCtx.sampleNx_fiber_card {ctx : EmbedCtx} (x x' : GridVec ctx.t (5 * ctx.m)) :
    (Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
      ctx.sampleNx x rN = x').card =
      if (ctx.nx x).Nonempty then
        if x' ∈ ctx.nx x then Nat.factorial (ctx.k ^ ctx.m) / (ctx.nx x).card else 0
      else if x' = ctx.x_e then Nat.factorial (ctx.k ^ ctx.m) else 0 := by
  by_cases hne : (ctx.nx x).Nonempty
  · simp only [hne, ↓reduceIte]
    by_cases hx' : x' ∈ ctx.nx x
    · simp only [hx', ↓reduceIte]
      have hcard_le : (ctx.nx x).card ≤ ctx.k ^ ctx.m := by
        rw [← ctx.hT_card]; exact Finset.card_le_card Finset.inter_subset_right
      have hdvd : (ctx.nx x).card ∣ Nat.factorial (ctx.k ^ ctx.m) :=
        Nat.dvd_factorial hne.card_pos hcard_le
      let e := Fintype.equivFin ↥(ctx.nx x)
      have heq_f : (Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
            ctx.sampleNx x rN = x') =
          Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
            rN.val % (ctx.nx x).card = (e ⟨x', hx'⟩).val := by
        ext rN
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, EmbedCtx.sampleNx, hne, ↓reduceDIte]
        constructor
        · intro h
          have hs : (e.symm (Fin.cast (Fintype.card_coe (ctx.nx x)).symm
              ⟨rN.val % (ctx.nx x).card, Nat.mod_lt _ hne.card_pos⟩)) = ⟨x', hx'⟩ :=
            Subtype.ext h
          have he := congrArg e hs
          rw [e.apply_symm_apply] at he
          exact congrArg Fin.val he
        · intro h
          have hfin : Fin.cast (Fintype.card_coe (ctx.nx x)).symm
              ⟨rN.val % (ctx.nx x).card, Nat.mod_lt _ hne.card_pos⟩ = e ⟨x', hx'⟩ := by
            apply Fin.ext; exact h
          have := congrArg (fun a => (e.symm a).1) hfin
          simpa using this
      rw [heq_f]
      exact card_mod_eq_of_dvd hne.card_pos hdvd
        ⟨(e ⟨x', hx'⟩).val, by simpa [Fintype.card_coe] using (e ⟨x', hx'⟩).isLt⟩
    · simp only [hx', ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro rN _ h
      exact hx' (h ▸ ((ctx.sampleNx_mem x rN).2 hne))
  · simp only [hne, ↓reduceIte]
    by_cases hx' : x' = ctx.x_e
    · subst hx'; simp [EmbedCtx.sampleNx, hne]
    · simp only [hx', ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro rN _ h
      simp only [EmbedCtx.sampleNx, hne, ↓reduceDIte] at h
      exact hx' h.symm

/-- Small-coordinate index `a % n'` inside the `m_rep`-fold repetition `Fin (m_rep * n')`. -/
def EmbedCtx.repIdx (ctx : EmbedCtx) (a : Fin (ctx.m_rep * ctx.n')) : Fin ctx.n' :=
  ⟨a.val % ctx.n', Nat.mod_lt _ ctx.hn'1⟩

/-- Embedding coordinate in `I` selected by `σ : Equiv.Perm (Fin m)` for `a : Fin (m_rep * n')`. -/
def EmbedCtx.embCoord (ctx : EmbedCtx) (σ : Equiv.Perm (Fin ctx.m))
    (a : Fin (ctx.m_rep * ctx.n')) : Fin (5 * ctx.m) :=
  ctx.I.orderEmbOfFin ctx.hI (σ ⟨a.val, lt_of_lt_of_le a.isLt ctx.hrep_le⟩)

/-- `embCoord ctx σ` is injective and maps every `a` into `ctx.I`. -/
theorem EmbedCtx.embCoord_inj {ctx : EmbedCtx} (σ : Equiv.Perm (Fin ctx.m)) :
    Function.Injective (ctx.embCoord σ) := by
  intro a₁ a₂ h
  have h1 := (ctx.I.orderEmbOfFin ctx.hI).injective h
  have h2 := σ.injective h1
  exact Fin.ext (Fin.mk.inj h2)

/-- Every coordinate `embCoord ctx σ a` lies inside `ctx.I`. -/
theorem EmbedCtx.embCoord_mem {ctx : EmbedCtx} (σ : Equiv.Perm (Fin ctx.m))
    (a : Fin (ctx.m_rep * ctx.n')) : ctx.embCoord σ a ∈ ctx.I :=
  Finset.orderEmbOfFin_mem ctx.I ctx.hI _

/-- Inverse lookup of `a` from `i : Fin (5 * m)` under `embCoord ctx σ`. -/
noncomputable def EmbedCtx.invEmb (ctx : EmbedCtx) (σ : Equiv.Perm (Fin ctx.m))
    (i : Fin (5 * ctx.m)) : Option (Fin (ctx.m_rep * ctx.n')) := by
  classical
  exact if h : ∃ a, ctx.embCoord σ a = i then some (Classical.choose h) else none

/-- `invEmb` is left inverse to `embCoord`. -/
theorem EmbedCtx.invEmb_embCoord {ctx : EmbedCtx} (σ : Equiv.Perm (Fin ctx.m))
    (a : Fin (ctx.m_rep * ctx.n')) : ctx.invEmb σ (ctx.embCoord σ a) = some a := by
  classical
  unfold EmbedCtx.invEmb
  have hex : ∃ a', ctx.embCoord σ a' = ctx.embCoord σ a := ⟨a, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg some (ctx.embCoord_inj σ (Classical.choose_spec hex))

/-- If `invEmb σ i = some a`, then `embCoord σ a = i`. -/
theorem EmbedCtx.embCoord_of_invEmb {ctx : EmbedCtx} (σ : Equiv.Perm (Fin ctx.m))
    {i : Fin (5 * ctx.m)} {a : Fin (ctx.m_rep * ctx.n')}
    (h : ctx.invEmb σ i = some a) : ctx.embCoord σ a = i := by
  classical
  unfold EmbedCtx.invEmb at h
  by_cases hex : ∃ a', ctx.embCoord σ a' = i
  · simp only [hex, ↓reduceDIte] at h
    cases h
    exact Classical.choose_spec hex
  · simp only [hex, ↓reduceDIte] at h; cases h

/-- Full seed space `(σ, φ, rA, rB, rN)` for the randomized ST13 embedding. -/
abbrev EmbedRawSeed (ctx : EmbedCtx) : Type :=
  Equiv.Perm (Fin ctx.m) × (Fin (ctx.m_rep * ctx.n') → Fin ctx.t' → Fin ctx.t) ×
    GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))

-- Nonempty witness for `EmbedRawSeed`.
noncomputable instance EmbedCtx.instNonemptyRaw (ctx : EmbedCtx) : Nonempty (EmbedRawSeed ctx) :=
  ⟨⟨1, fun _ _ => ⟨0, Nat.lt_of_lt_of_le (by have := ctx.hm; omega) ctx.ht⟩,
    fun _ => ⟨0, Nat.lt_of_lt_of_le (by have := ctx.hm; omega) ctx.ht⟩,
    fun _ => ⟨0, Nat.lt_of_lt_of_le (by have := ctx.hm; omega) ctx.ht⟩, ⟨0, Nat.factorial_pos _⟩⟩⟩

/-- Alice's intermediate vector `X ∈ [t]^{5m}` before sampling `X' ∈ N_X`. -/
noncomputable def EmbedCtx.embedX (ctx : EmbedCtx) (u : GridVec ctx.t' ctx.n')
    (σ : Equiv.Perm (Fin ctx.m)) (φ : Fin (ctx.m_rep * ctx.n') → Fin ctx.t' → Fin ctx.t)
    (rA : GridVec ctx.t (5 * ctx.m)) : GridVec ctx.t (5 * ctx.m) :=
  fun i => match ctx.invEmb σ i with
    | some a => φ a (u (ctx.repIdx a))
    | none => rA i

/-- Bob's embedded vector `Y ∈ [t]^{5m}`. -/
noncomputable def EmbedCtx.embedY (ctx : EmbedCtx) (v : GridVec ctx.t' ctx.n')
    (σ : Equiv.Perm (Fin ctx.m)) (φ : Fin (ctx.m_rep * ctx.n') → Fin ctx.t' → Fin ctx.t)
    (rB : GridVec ctx.t (5 * ctx.m)) : GridVec ctx.t (5 * ctx.m) :=
  fun i => match ctx.invEmb σ i with
    | some a => φ a (v (ctx.repIdx a))
    | none => rB i

/-- Alice's final vector `X' ∈ T ∪ {x_e}` sampled uniformly from `N_X`. -/
noncomputable def EmbedCtx.embedX' (ctx : EmbedCtx) (u : GridVec ctx.t' ctx.n')
    (σ : Equiv.Perm (Fin ctx.m)) (φ : Fin (ctx.m_rep * ctx.n') → Fin ctx.t' → Fin ctx.t)
    (rA : GridVec ctx.t (5 * ctx.m)) (rN : Fin (Nat.factorial (ctx.k ^ ctx.m))) :
    GridVec ctx.t (5 * ctx.m) :=
  ctx.sampleNx (ctx.embedX u σ φ rA) rN

private noncomputable def rawMatchEquiv (ctx : EmbedCtx) (u v : GridVec ctx.t' ctx.n')
    (σ : Equiv.Perm (Fin ctx.m)) :
    ((Fin (ctx.m_rep * ctx.n') → Fin ctx.t' → Fin ctx.t) ×
      GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)) ≃
    ((GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)) ×
      (((a : Fin (ctx.m_rep * ctx.n')) →
          { w : Fin ctx.t' // w ≠ u (ctx.repIdx a) ∧ w ≠ v (ctx.repIdx a) } → Fin ctx.t) ×
        (Fin (ctx.m_rep * ctx.n') → Fin ctx.t) ×
        ({ a : Fin (ctx.m_rep * ctx.n') // u (ctx.repIdx a) ≠ v (ctx.repIdx a) } → Fin ctx.t))) :=
  { toFun := fun ⟨φ, rA, rB⟩ =>
      ⟨⟨ctx.embedX u σ φ rA,
        fun i => match ctx.invEmb σ i with
          | some a => if u (ctx.repIdx a) = v (ctx.repIdx a) then rB i else φ a (v (ctx.repIdx a))
          | none => rB i⟩,
        ⟨fun a w => φ a w.1, fun a => rA (ctx.embCoord σ a), fun a => rB (ctx.embCoord σ a.1)⟩⟩
    invFun := fun ⟨⟨x, yAux⟩, ⟨φ0, rA0, rB0⟩⟩ =>
      ⟨fun a w =>
          if hwu : w = u (ctx.repIdx a) then x (ctx.embCoord σ a)
          else if hwv : w = v (ctx.repIdx a) then yAux (ctx.embCoord σ a)
          else φ0 a ⟨w, hwu, hwv⟩,
        fun i => match ctx.invEmb σ i with | some a => rA0 a | none => x i,
        fun i => match ctx.invEmb σ i with
          | some a => if h : u (ctx.repIdx a) = v (ctx.repIdx a) then yAux i else rB0 ⟨a, h⟩
          | none => yAux i⟩
    left_inv := fun ⟨φ, rA, rB⟩ => by
      dsimp only
      refine Prod.ext (funext fun a => funext fun w => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · by_cases hwu : w = u (ctx.repIdx a)
        · subst hwu; simp [EmbedCtx.embedX, ctx.invEmb_embCoord σ a]
        · by_cases hwv : w = v (ctx.repIdx a)
          · have hne : u (ctx.repIdx a) ≠ v (ctx.repIdx a) := fun h => hwu (hwv.trans h.symm)
            subst hwv; simp [hwu, hne, ctx.invEmb_embCoord σ a]
          · simp [hwu, hwv]
      · cases hi : ctx.invEmb σ i with
        | none => simp [EmbedCtx.embedX, hi]
        | some a => have hc := ctx.embCoord_of_invEmb σ hi; simp [← hc, ctx.invEmb_embCoord σ a]
      · cases hi : ctx.invEmb σ i with
        | none => simp [hi]
        | some a =>
            by_cases h : u (ctx.repIdx a) = v (ctx.repIdx a)
            · simp [hi, h]
            · have hc := ctx.embCoord_of_invEmb σ hi; simp [← hc, ctx.invEmb_embCoord σ a, h]
    right_inv := fun ⟨⟨x, yAux⟩, ⟨φ0, rA0, rB0⟩⟩ => by
      dsimp only
      refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
        (Prod.ext (funext fun a => funext fun w => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_)))
      · cases hi : ctx.invEmb σ i with
        | none => simp [EmbedCtx.embedX, hi]
        | some a => have hc := ctx.embCoord_of_invEmb σ hi; simp [EmbedCtx.embedX, hi, hc]
      · cases hi : ctx.invEmb σ i with
        | none => simp [hi]
        | some a =>
            have hc := ctx.embCoord_of_invEmb σ hi
            by_cases h : u (ctx.repIdx a) = v (ctx.repIdx a)
            · simp [hi, h]
            · simp [hi, h, hc, Ne.symm h]
      · simp [w.2.1, w.2.2]
      · simp [ctx.invEmb_embCoord σ a]
      · simp [ctx.invEmb_embCoord σ a.1, a.2] }

/-- Exact pushforward law for `Match(u, v) = 0`: `(X, Y, rN)` is uniformly distributed on
`[t]^{5m} × [t]^{5m} × Fin ((k^m)!)`. -/
theorem EmbedCtx.disj_expect_eq {ctx : EmbedCtx} (u v : GridVec ctx.t' ctx.n')
    (h0 : matchCountOn Finset.univ u v = 0)
    (f : GridVec ctx.t (5 * ctx.m) → GridVec ctx.t (5 * ctx.m) → Fin (Nat.factorial (ctx.k ^ ctx.m)) → ℝ) :
    expect (unifProbDist (EmbedRawSeed ctx))
      (fun s => f (ctx.embedX u s.1 s.2.1 s.2.2.1) (ctx.embedY v s.1 s.2.1 s.2.2.2.1) s.2.2.2.2) =
      expect (unifProbDist (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
        Fin (Nat.factorial (ctx.k ^ ctx.m)))) (fun p => f p.1 p.2.1 p.2.2) := by
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  have : Nonempty (Fin ctx.t) := ⟨⟨0, ht_pos⟩⟩
  have : Nonempty (Fin ctx.t') := ⟨⟨0, ctx.ht'⟩⟩
  let Res := (((a : Fin (ctx.m_rep * ctx.n')) →
    { w : Fin ctx.t' // w ≠ u (ctx.repIdx a) ∧ w ≠ v (ctx.repIdx a) } → Fin ctx.t) ×
      (Fin (ctx.m_rep * ctx.n') → Fin ctx.t) ×
      ({ a : Fin (ctx.m_rep * ctx.n') // u (ctx.repIdx a) ≠ v (ctx.repIdx a) } → Fin ctx.t))
  let Dom := (Fin (ctx.m_rep * ctx.n') → Fin ctx.t' → Fin ctx.t) ×
    GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)
  have huv : ∀ a : Fin (ctx.m_rep * ctx.n'), u (ctx.repIdx a) ≠ v (ctx.repIdx a) := fun a heq => by
    unfold matchCountOn at h0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ (ctx.repIdx a)) heq
  have hY_eq : ∀ σ φ rB, (fun i => match ctx.invEmb σ i with
      | some a => if u (ctx.repIdx a) = v (ctx.repIdx a) then rB i else φ a (v (ctx.repIdx a))
      | none => rB i) = ctx.embedY v σ φ rB := fun σ φ rB => by
    funext i; cases hinv : ctx.invEmb σ i with
    | none => simp [EmbedCtx.embedY, hinv]
    | some a => simp [EmbedCtx.embedY, hinv, huv a]
  have hcard_dom : Fintype.card Dom =
      Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)) * Fintype.card Res := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr (rawMatchEquiv ctx u v 1)
  have hsum_inner : ∀ σ rN, (∑ d : Dom, f (ctx.embedX u σ d.1 d.2.1) (ctx.embedY v σ d.1 d.2.2) rN) =
      (Fintype.card Res : ℝ) * ∑ xy : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m), f xy.1 xy.2 rN := by
    intro σ rN
    have he := Fintype.sum_equiv (rawMatchEquiv ctx u v σ)
      (fun d : Dom => f (ctx.embedX u σ d.1 d.2.1) (ctx.embedY v σ d.1 d.2.2) rN)
      (fun t => f t.1.1 t.1.2 rN) (fun ⟨φ, rA, rB⟩ => by
        dsimp only [rawMatchEquiv, Equiv.coe_fn_mk]
        rw [hY_eq σ φ rB])
    rw [he, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    change (∑ _y : Res, f xy.1 xy.2 rN) = _; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  unfold expect unifProbDist; simp_rw [← Finset.mul_sum]
  let eSeed : EmbedRawSeed ctx ≃ Equiv.Perm (Fin ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) × Dom :=
    { toFun := fun ⟨σ, φ, rA, rB, rN⟩ => ⟨σ, rN, ⟨φ, rA, rB⟩⟩
      invFun := fun ⟨σ, rN, ⟨φ, rA, rB⟩⟩ => ⟨σ, φ, rA, rB, rN⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, ⟨_, _, _⟩⟩ => rfl }
  have hsum_tot : (∑ s : EmbedRawSeed ctx,
        f (ctx.embedX u s.1 s.2.1 s.2.2.1) (ctx.embedY v s.1 s.2.1 s.2.2.2.1) s.2.2.2.2) =
      (Fintype.card (Equiv.Perm (Fin ctx.m)) : ℝ) * (Fintype.card Res : ℝ) *
        ∑ p : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m)), f p.1 p.2.1 p.2.2 := by
    have he := Fintype.sum_equiv eSeed
      (fun s : EmbedRawSeed ctx => f (ctx.embedX u s.1 s.2.1 s.2.2.1) (ctx.embedY v s.1 s.2.1 s.2.2.2.1) s.2.2.2.2)
      (fun p => f (ctx.embedX u p.1 p.2.2.1 p.2.2.2.1) (ctx.embedY v p.1 p.2.2.1 p.2.2.2.2) p.2.1)
      (fun _ => rfl)
    have hprod_f : (∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
          ∑ xy : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m), f xy.1 xy.2 rN) =
        ∑ p : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m)), f p.1 p.2.1 p.2.2 := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p :
        (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m)) => f p.1.1 p.1.2 p.2)]
      exact Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ fun _ => rfl
    rw [he, Fintype.sum_prod_type]
    have hper : ∀ σ : Equiv.Perm (Fin ctx.m),
        (∑ x : Fin (Nat.factorial (ctx.k ^ ctx.m)) × Dom,
          f (ctx.embedX u σ x.2.1 x.2.2.1) (ctx.embedY v σ x.2.1 x.2.2.2) x.1) =
        (Fintype.card Res : ℝ) * ∑ p : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m)), f p.1 p.2.1 p.2.2 := fun σ => by
      rw [Fintype.sum_prod_type]; simp_rw [hsum_inner σ, ← Finset.mul_sum, hprod_f]
    simp_rw [hper, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hcard_seed : (Fintype.card (EmbedRawSeed ctx) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin ctx.m)) : ℝ) * (Fintype.card Res : ℝ) *
        (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) := by
    rw [Fintype.card_congr eSeed, Fintype.card_prod, Fintype.card_prod, hcard_dom]
    simp only [Fintype.card_prod]; push_cast; ring
  have hc1 : (Fintype.card (Equiv.Perm (Fin ctx.m)) : ℝ) ≠ 0 := by positivity
  have hc2 : (Fintype.card Res : ℝ) ≠ 0 := by
    have : Nonempty Res := ⟨⟨fun _ _ => ⟨0, ht_pos⟩, fun _ => ⟨0, ht_pos⟩, fun _ => ⟨0, ht_pos⟩⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc3 : (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
      Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum_tot, hcard_seed]; field_simp [hc1, hc2, hc3]

/-- Match positions inside `Fin (m_rep * n')` where `u_rep a = v_rep a`. -/
def EmbedCtx.matchPos (ctx : EmbedCtx) (u v : GridVec ctx.t' ctx.n') :
    Finset (Fin (ctx.m_rep * ctx.n')) :=
  Finset.univ.filter fun a => u (ctx.repIdx a) = v (ctx.repIdx a)

/-- When `Match(u, v) = R`, the repeated vector `u^{m_rep}` matches `v^{m_rep}` on `m_rep * R` sites. -/
theorem EmbedCtx.matchPos_card {ctx : EmbedCtx} (u v : GridVec ctx.t' ctx.n')
    (hR : matchCountOn Finset.univ u v = ctx.R) :
    (ctx.matchPos u v).card = ctx.m_rep * ctx.R := by
  let e : Fin (ctx.m_rep * ctx.n') ≃ Fin ctx.m_rep × Fin ctx.n' := finProdFinEquiv.symm
  have hrep : ∀ a : Fin (ctx.m_rep * ctx.n'), ctx.repIdx a = (e a).2 := fun _ => Fin.ext rfl
  have himg : (Finset.univ.filter fun a : Fin (ctx.m_rep * ctx.n') => u (ctx.repIdx a) = v (ctx.repIdx a)).card =
      (Finset.univ.filter fun p : Fin ctx.m_rep × Fin ctx.n' => u p.2 = v p.2).card :=
    Finset.card_bij (fun a _ => e a)
      (fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; rwa [← hrep a])
      (fun _ _ _ _ h => e.injective h)
      (fun p hp => ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hrep, e.apply_symm_apply]; exact (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
  unfold EmbedCtx.matchPos; rw [himg]
  rw [show (Finset.univ.filter fun p : Fin ctx.m_rep × Fin ctx.n' => u p.2 = v p.2) =
      (Finset.univ : Finset (Fin ctx.m_rep)) ×ˢ (Finset.univ.filter fun j : Fin ctx.n' => u j = v j) by
    ext ⟨q, j⟩; simp, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact congrArg (ctx.m_rep * ·) hR

/-- `L`-set image in `Fin m` of `matchPos` under `σ`. -/
def EmbedCtx.matchFinSet (ctx : EmbedCtx) (u v : GridVec ctx.t' ctx.n')
    (σ : Equiv.Perm (Fin ctx.m)) : Finset (Fin ctx.m) :=
  (ctx.matchPos u v).image fun a => σ ⟨a.val, lt_of_lt_of_le a.isLt ctx.hrep_le⟩

/-- Lift `L ⊆ Fin m` back into `I ⊆ Fin (5 * m)` via `orderEmbOfFin`. -/
def EmbedCtx.matchGridSet (ctx : EmbedCtx) (L : Finset (Fin ctx.m)) : Finset (Fin (5 * ctx.m)) :=
  L.image (ctx.I.orderEmbOfFin ctx.hI)

/-- `matchGridSet` preserves cardinality. -/
theorem EmbedCtx.matchGridSet_card {ctx : EmbedCtx} (L : Finset (Fin ctx.m)) :
    (ctx.matchGridSet L).card = L.card :=
  Finset.card_image_of_injective L (ctx.I.orderEmbOfFin ctx.hI).injective

/-- `matchGridSet L` lies inside `ctx.I`. -/
theorem EmbedCtx.matchGridSet_sub {ctx : EmbedCtx} (L : Finset (Fin ctx.m)) :
    ctx.matchGridSet L ⊆ ctx.I := by
  intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.orderEmbOfFin_mem ctx.I ctx.hI j

/-- When `Match(u, v) = R`, `matchFinSet` has exact cardinality `m_rep * R`. -/
theorem EmbedCtx.matchFinSet_card {ctx : EmbedCtx} (u v : GridVec ctx.t' ctx.n')
    (hR : matchCountOn Finset.univ u v = ctx.R) (σ : Equiv.Perm (Fin ctx.m)) :
    (ctx.matchFinSet u v σ).card = ctx.m_rep * ctx.R := by
  unfold EmbedCtx.matchFinSet
  rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj (σ.injective h))),
    ctx.matchPos_card u v hR]

/-- `matchGridSet (matchFinSet u v σ)` equals `(matchPos u v).image (embCoord σ)`. -/
theorem EmbedCtx.matchGridSet_matchFinSet {ctx : EmbedCtx} (u v : GridVec ctx.t' ctx.n')
    (σ : Equiv.Perm (Fin ctx.m)) :
    ctx.matchGridSet (ctx.matchFinSet u v σ) = (ctx.matchPos u v).image (ctx.embCoord σ) := by
  unfold EmbedCtx.matchGridSet EmbedCtx.matchFinSet EmbedCtx.embCoord
  ext i; simp only [Finset.mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

/-- Under `rawMatchEquiv`, `embedY` is obtained by overriding `yAux` with `X` on `matchGridSet (matchFinSet u v σ)`. -/
theorem rawMatchEquiv_embedY (ctx : EmbedCtx) (u v : GridVec ctx.t' ctx.n')
    (σ : Equiv.Perm (Fin ctx.m)) (φ : Fin (ctx.m_rep * ctx.n') → Fin ctx.t' → Fin ctx.t)
    (rA rB : GridVec ctx.t (5 * ctx.m)) :
    let yAux := ((rawMatchEquiv ctx u v σ ⟨φ, rA, rB⟩).1).2
    let I_L := ctx.matchGridSet (ctx.matchFinSet u v σ)
    ctx.embedY v σ φ rB = fun i =>
      if i ∈ I_L then ctx.embedX u σ φ rA i else yAux i := by
  intro yAux I_L; funext i; simp only [I_L, ctx.matchGridSet_matchFinSet]
  by_cases hi : i ∈ (ctx.matchPos u v).image (ctx.embCoord σ)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    simp [hi, EmbedCtx.embedY, EmbedCtx.embedX, ctx.invEmb_embCoord σ a, (Finset.mem_filter.mp ha).2]
  · simp only [hi, ↓reduceIte]
    cases hinv : ctx.invEmb σ i with
    | none => simp [EmbedCtx.embedY, yAux, rawMatchEquiv, hinv]
    | some a =>
        have hne : u (ctx.repIdx a) ≠ v (ctx.repIdx a) := fun heq => hi (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, ctx.embCoord_of_invEmb σ hinv⟩)
        simp [EmbedCtx.embedY, yAux, rawMatchEquiv, hinv, hne]

private noncomputable def permSubsetTransport {m : Nat} (A B : Finset (Fin m))
    (hcard : A.card = B.card) : Equiv.Perm (Fin m) :=
  let eA := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe] : Fintype.card ↥A = A.card)).symm
  let eB := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe] : Fintype.card ↥B = B.card)).symm
  let eAc := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin])).symm
  let eBc := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin])).symm
  let fIn : ↥A ≃ ↥B := (eA.symm.trans (Equiv.cast (congrArg Fin hcard))).trans eB
  let fOut : ↥(Finset.univ \ A) ≃ ↥(Finset.univ \ B) :=
    (eAc.symm.trans (Equiv.cast (congrArg Fin (by rw [hcard])))).trans eBc
  { toFun := fun x =>
      if h : x ∈ A then (fIn ⟨x, h⟩).1 else (fOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
    invFun := fun y =>
      if h : y ∈ B then (fIn.symm ⟨y, h⟩).1 else (fOut.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
    left_inv := fun x => by
      dsimp only; by_cases h : x ∈ A
      · simp [h, (fIn ⟨x, h⟩).2, fIn.symm_apply_apply]
      · simp [h, (Finset.mem_sdiff.mp (fOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2).2,
          fOut.symm_apply_apply]
    right_inv := fun y => by
      dsimp only; by_cases h : y ∈ B
      · simp [h, (fIn.symm ⟨y, h⟩).2, fIn.apply_symm_apply]
      · simp [h, (Finset.mem_sdiff.mp (fOut.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2).2,
          fOut.apply_symm_apply] }

private theorem permSubsetTransport_image {m : Nat} (A B : Finset (Fin m)) (hcard : A.card = B.card) :
    A.image (permSubsetTransport A B hcard) = B := by
  ext y; simp only [Finset.mem_image, permSubsetTransport]; constructor
  · rintro ⟨x, hx, rfl⟩; simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]; exact Subtype.prop _
  · intro hy
    let fIn : ↥A ≃ ↥B := ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm.symm.trans
      (Equiv.cast (congrArg Fin hcard))).trans (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
    refine ⟨(fIn.symm ⟨y, hy⟩).1, (fIn.symm ⟨y, hy⟩).2, ?_⟩
    simp only [Equiv.coe_fn_mk, (fIn.symm ⟨y, hy⟩).2, ↓reduceDIte]
    exact congrArg Subtype.val (fIn.apply_symm_apply ⟨y, hy⟩)

/-- Canonical `s_L`-subset type `L ⊆ Fin m` for `Match(u, v) = R`. -/
abbrev LSubSet (m sL : Nat) : Type :=
  { L : Finset (Fin m) // L.card = sL }

/-- Nonemptiness of `LSubSet ctx.m (ctx.m_rep * ctx.R)` for `ctx : EmbedCtx`. -/
instance EmbedCtx.instNonemptyLSubSet (ctx : EmbedCtx) :
    Nonempty (LSubSet ctx.m (ctx.m_rep * ctx.R)) :=
  ⟨⟨Finset.univ.filter (fun j : Fin ctx.m => j.val < ctx.m_rep * ctx.R), by
    rw [Finset.card_eq_of_bijective (fun k hk => ⟨k, lt_of_lt_of_le hk
      (le_trans (Nat.mul_le_mul_left _ ctx.hRn') ctx.hrep_le)⟩) ?_ ?_ ?_]
    · intro j hj; simp only [Finset.mem_filter] at hj; exact ⟨j.val, hj.2, Fin.ext rfl⟩
    · intro k hk; simp [hk]
    · intro k₁ _ k₂ _ heq; exact congrArg Fin.val heq⟩⟩

/-- Pushforward of `σ ~ unif(Perm (Fin m))` to `L = matchFinSet u v σ` is exact uniform on `LSubSet m (m_rep * R)`. -/
theorem EmbedCtx.matchFinSet_fiber_card {ctx : EmbedCtx} (u v : GridVec ctx.t' ctx.n')
    (hR : matchCountOn Finset.univ u v = ctx.R)
    (L : LSubSet ctx.m (ctx.m_rep * ctx.R)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) =>
        ctx.matchFinSet u v σ = L.1).card * Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) =
      Fintype.card (Equiv.Perm (Fin ctx.m)) := by
  let S₀ : Finset (Fin ctx.m) := (ctx.matchPos u v).image fun a => ⟨a.val, lt_of_lt_of_le a.isLt ctx.hrep_le⟩
  have hS₀_card : S₀.card = ctx.m_rep * ctx.R := by
    dsimp only [S₀]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj h)), ctx.matchPos_card u v hR]
  have himg_mul : ∀ (τ : Equiv.Perm (Fin ctx.m)) σ, ctx.matchFinSet u v (τ * σ) = (ctx.matchFinSet u v σ).image τ := by
    intro τ σ; unfold EmbedCtx.matchFinSet; ext j; simp only [Finset.mem_image]; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  have hL_eq : ∀ L' : LSubSet ctx.m (ctx.m_rep * ctx.R),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L'.1).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = S₀).card := fun L' => by
    let τ := permSubsetTransport S₀ L'.1 (hS₀_card.trans L'.2.symm)
    have hτ := permSubsetTransport_image S₀ L'.1 (hS₀_card.trans L'.2.symm)
    refine Finset.card_bij (fun σ _ => τ.symm * σ) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [himg_mul, hσ, ← hτ]; ext j; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        change τ.symm (τ w) ∈ S₀; simpa using hw
      · intro hj; exact ⟨τ j, ⟨j, hj, rfl⟩, τ.symm_apply_apply j⟩
    · intro σ hσ; refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext j; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; rw [himg_mul, hσ, hτ]
  have hsum : (∑ L' : LSubSet ctx.m (ctx.m_rep * ctx.R),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L'.1).card) =
      Fintype.card (Equiv.Perm (Fin ctx.m)) := by
    have heq : (∑ L' : LSubSet ctx.m (ctx.m_rep * ctx.R),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L'.1).card) =
        ∑ L' : LSubSet ctx.m (ctx.m_rep * ctx.R), ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin ctx.m) =>
          (⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ : LSubSet ctx.m (ctx.m_rep * ctx.R)) = L'), 1 :=
      Finset.sum_congr rfl fun L' _ => by
        rw [Finset.card_eq_sum_ones]; congr 1; ext σ; simp [Subtype.ext_iff]
    rw [heq, Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  calc _ = ∑ _L' : LSubSet ctx.m (ctx.m_rep * ctx.R),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = S₀).card := by
        rw [hL_eq L, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
    _ = ∑ L' : LSubSet ctx.m (ctx.m_rep * ctx.R),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L'.1).card :=
        Finset.sum_congr rfl fun L' _ => (hL_eq L').symm
    _ = Fintype.card (Equiv.Perm (Fin ctx.m)) := hsum

/-- Canonical decoupled seed space `LSet × X × rN × Y_aux` for the `Match(u, v) = R` regime. -/
abbrev MatchSimSeed (ctx : EmbedCtx) (R : Nat) : Type :=
  LSubSet ctx.m (ctx.m_rep * R) × GridVec ctx.t (5 * ctx.m) ×
    Fin (Nat.factorial (ctx.k ^ ctx.m)) × GridVec ctx.t (5 * ctx.m)

/-- Coupled Bob vector generated from `(L, x, yAux)` in `MatchSimSeed`. -/
def EmbedCtx.matchSimY (ctx : EmbedCtx) (R : Nat) (s : MatchSimSeed ctx R) : GridVec ctx.t (5 * ctx.m) :=
  fun i => if i ∈ ctx.matchGridSet s.1.1 then s.2.1 i else s.2.2.2 i

/-- Exact pushforward law for `Match(u, v) = R`: pushing `RawSeed` forward to `(L, X, rN, Y_aux)`
yields the exact uniform product `unifProbDist (MatchSimSeed ctx ctx.R)`. -/
theorem EmbedCtx.match_expect_eq {ctx : EmbedCtx} (u v : GridVec ctx.t' ctx.n')
    (hR : matchCountOn Finset.univ u v = ctx.R)
    (f : LSubSet ctx.m (ctx.m_rep * ctx.R) → GridVec ctx.t (5 * ctx.m) →
      Fin (Nat.factorial (ctx.k ^ ctx.m)) → GridVec ctx.t (5 * ctx.m) → ℝ) :
    expect (unifProbDist (EmbedRawSeed ctx)) (fun s =>
      f ⟨ctx.matchFinSet u v s.1, ctx.matchFinSet_card u v hR s.1⟩
        (ctx.embedX u s.1 s.2.1 s.2.2.1) s.2.2.2.2 (ctx.embedY v s.1 s.2.1 s.2.2.2.1)) =
      expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s => f s.1 s.2.1 s.2.2.1 (ctx.matchSimY ctx.R s)) := by
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  have : Nonempty (Fin ctx.t) := ⟨⟨0, ht_pos⟩⟩
  have : Nonempty (Fin ctx.t') := ⟨⟨0, ctx.ht'⟩⟩
  let Res := (((a : Fin (ctx.m_rep * ctx.n')) →
    { w : Fin ctx.t' // w ≠ u (ctx.repIdx a) ∧ w ≠ v (ctx.repIdx a) } → Fin ctx.t) ×
      (Fin (ctx.m_rep * ctx.n') → Fin ctx.t) ×
      ({ a : Fin (ctx.m_rep * ctx.n') // u (ctx.repIdx a) ≠ v (ctx.repIdx a) } → Fin ctx.t))
  let Dom := (Fin (ctx.m_rep * ctx.n') → Fin ctx.t' → Fin ctx.t) ×
    GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)
  have hcard_dom : Fintype.card Dom =
      Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)) * Fintype.card Res := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr (rawMatchEquiv ctx u v 1)
  let G (L : LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ :=
    ∑ x : GridVec ctx.t (5 * ctx.m), ∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
      ∑ y : GridVec ctx.t (5 * ctx.m), f L x rN (fun i => if i ∈ ctx.matchGridSet L.1 then x i else y i)
  have hsum_inner : ∀ σ : Equiv.Perm (Fin ctx.m), ∀ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
      (∑ d : Dom, f ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩
          (ctx.embedX u σ d.1 d.2.1) rN (ctx.embedY v σ d.1 d.2.2)) =
        (Fintype.card Res : ℝ) * ∑ xy : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m),
          f ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ xy.1 rN
            (fun i => if i ∈ ctx.matchGridSet (ctx.matchFinSet u v σ) then xy.1 i else xy.2 i) := fun σ rN => by
    have he := Fintype.sum_equiv (rawMatchEquiv ctx u v σ)
      (fun d : Dom => f ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩
        (ctx.embedX u σ d.1 d.2.1) rN (ctx.embedY v σ d.1 d.2.2))
      (fun t => f ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ t.1.1 rN
        (fun i => if i ∈ ctx.matchGridSet (ctx.matchFinSet u v σ) then t.1.1 i else t.1.2 i))
      (fun ⟨φ, rA, rB⟩ => by
        have hY := rawMatchEquiv_embedY ctx u v σ φ rA rB; dsimp only at hY; rw [hY]; rfl)
    rw [he, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    change (∑ _y : Res, f ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ xy.1 rN
        (fun i => if i ∈ ctx.matchGridSet (ctx.matchFinSet u v σ) then xy.1 i else xy.2 i)) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  unfold expect unifProbDist; simp_rw [← Finset.mul_sum]
  let eSeed : EmbedRawSeed ctx ≃ Equiv.Perm (Fin ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) × Dom :=
    { toFun := fun ⟨σ, φ, rA, rB, rN⟩ => ⟨σ, rN, ⟨φ, rA, rB⟩⟩
      invFun := fun ⟨σ, rN, ⟨φ, rA, rB⟩⟩ => ⟨σ, φ, rA, rB, rN⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, ⟨_, _, _⟩⟩ => rfl }
  have hLHS : (∑ s : EmbedRawSeed ctx, f ⟨ctx.matchFinSet u v s.1, ctx.matchFinSet_card u v hR s.1⟩
        (ctx.embedX u s.1 s.2.1 s.2.2.1) s.2.2.2.2 (ctx.embedY v s.1 s.2.1 s.2.2.2.1)) =
      (Fintype.card Res : ℝ) * ∑ σ : Equiv.Perm (Fin ctx.m),
        G ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ := by
    have he := Fintype.sum_equiv eSeed
      (fun s : EmbedRawSeed ctx => f ⟨ctx.matchFinSet u v s.1, ctx.matchFinSet_card u v hR s.1⟩
        (ctx.embedX u s.1 s.2.1 s.2.2.1) s.2.2.2.2 (ctx.embedY v s.1 s.2.1 s.2.2.2.1))
      (fun p => f ⟨ctx.matchFinSet u v p.1, ctx.matchFinSet_card u v hR p.1⟩
        (ctx.embedX u p.1 p.2.2.1 p.2.2.2.1) p.2.1 (ctx.embedY v p.1 p.2.2.1 p.2.2.2.2)) (fun _ => rfl)
    rw [he, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type]; simp_rw [hsum_inner σ, ← Finset.mul_sum]
    congr 1; dsimp only [G]; simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
  have hsum_perm : (∑ σ : Equiv.Perm (Fin ctx.m), G ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩) *
        (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin ctx.m)) : ℝ) * ∑ L : LSubSet ctx.m (ctx.m_rep * ctx.R), G L := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ => (⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ :
        LSubSet ctx.m (ctx.m_rep * ctx.R))) (fun _ _ => Finset.mem_univ _), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hconst : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L.1),
          G ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L.1).card : ℝ) * G L := by
      have hL_eq : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L.1),
          G ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ = G L := fun σ hσ => by
        have hLσ : (⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ :
            LSubSet ctx.m (ctx.m_rep * ctx.R)) = L := Subtype.ext (Finset.mem_filter.mp hσ).2
        rw [hLσ]
      rw [Finset.sum_congr rfl hL_eq, Finset.sum_const, nsmul_eq_mul]
    have hfc : ((Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L.1).card : ℝ) *
        (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) = (Fintype.card (Equiv.Perm (Fin ctx.m)) : ℝ) :=
      by exact_mod_cast ctx.matchFinSet_fiber_card u v hR L
    calc (∑ σ with (⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩ :
            LSubSet ctx.m (ctx.m_rep * ctx.R)) = L,
            G ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩) *
            (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ)
        = (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L.1),
            G ⟨ctx.matchFinSet u v σ, ctx.matchFinSet_card u v hR σ⟩) *
            (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) := by
          congr 2; ext σ; simp [Subtype.ext_iff]
      _ = ((Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L.1).card : ℝ) *
            G L * (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) := by rw [hconst]
      _ = ((Finset.univ.filter fun σ : Equiv.Perm (Fin ctx.m) => ctx.matchFinSet u v σ = L.1).card : ℝ) *
            (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) * G L := by ring
      _ = (Fintype.card (Equiv.Perm (Fin ctx.m)) : ℝ) * G L := by rw [hfc]
  have hG_sum : (∑ L : LSubSet ctx.m (ctx.m_rep * ctx.R), G L) =
      ∑ s : MatchSimSeed ctx ctx.R, f s.1 s.2.1 s.2.2.1 (ctx.matchSimY ctx.R s) := by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun L _ => by
      dsimp only [G]; simp_rw [Fintype.sum_prod_type]; rfl
  have hcard_raw : (Fintype.card (EmbedRawSeed ctx) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin ctx.m)) : ℝ) * (Fintype.card Res : ℝ) *
        (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)) : ℝ) *
        (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) := by
    rw [Fintype.card_congr eSeed, Fintype.card_prod, Fintype.card_prod, hcard_dom]; push_cast; ring
  have hcard_sim : (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ) =
      (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) *
        (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)) : ℝ) *
        (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) := by
    simp only [Fintype.card_prod]; push_cast; ring
  have hcPerm : (Fintype.card (Equiv.Perm (Fin ctx.m)) : ℝ) ≠ 0 := by positivity
  have hcL : (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcRes : (Fintype.card Res : ℝ) ≠ 0 := by
    have : Nonempty Res := ⟨⟨fun _ _ => ⟨0, ht_pos⟩, fun _ => ⟨0, ht_pos⟩, fun _ => ⟨0, ht_pos⟩⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcG : (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcFac : (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hLHS, hcard_raw, hcard_sim, ← hG_sum, (eq_div_iff hcL).mpr hsum_perm]
  field_simp [hcPerm, hcL, hcRes, hcG, hcFac]

/-- Event probability equals indicator expectation. -/
theorem probEvent_eq_expect_ite {α : Type} [Fintype α] [Nonempty α]
    (μ : ProbDist α) (E : α → Prop) [DecidablePred E] :
    probEvent μ E = expect μ (fun x => if E x then 1 else 0) := by
  unfold probEvent expect; exact Finset.sum_congr rfl fun x _ => by dsimp only; split_ifs <;> ring

/-- True/false partition of `probEvent` sums to `1`. -/
theorem probEvent_bool_add {α : Type} [Fintype α] [Nonempty α]
    (μ : ProbDist α) (g : α → Bool) :
    probEvent μ (fun s => g s = true) + probEvent μ (fun s => g s = false) = 1 := by
  rw [probEvent_eq_expect_ite, probEvent_eq_expect_ite]; unfold expect; rw [← Finset.sum_add_distrib]
  calc _ = ∑ s : α, μ.p s := Finset.sum_congr rfl fun s _ => by cases h : g s <;> simp [h]
    _ = 1 := μ.sum_one

private theorem card_ee_false_eq (t N : Nat) (x : GridVec t N) :
    (Finset.univ.filter fun y : GridVec t N => eeFn t N x y = false).card = (t - 1) ^ N := by
  rw [show (Finset.univ.filter fun y : GridVec t N => eeFn t N x y = false) =
      Finset.univ.filter fun y : GridVec t N => ∀ i : Fin N, y i ∈ Finset.univ.erase (x i) by
    ext y; unfold eeFn; simp [Finset.mem_erase, eq_comm]]
  rw [card_grid_mem, Finset.prod_congr rfl fun i _ =>
    by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin],
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem choose_sub_div_choose_le (M s m : Nat) (hm : 1 ≤ m) (hMm : M ≤ m) :
    ((Nat.choose (m - M) s : ℝ) / (Nat.choose m s : ℝ)) ≤ (((m - M : Nat) : ℝ) / (m : ℝ)) ^ s := by
  by_cases hs : s ≤ m - M
  · have hmul : ∀ k : Nat, k ≤ m - M →
        ((Nat.descFactorial (m - M) k : ℝ) / (Nat.descFactorial m k : ℝ)) ≤
          (((m - M : Nat) : ℝ) / (m : ℝ)) ^ k := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hmk_pos : (0 : ℝ) < ((m - k : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m - k)
          have hstep : (((m - M - k : Nat) : ℝ) / ((m - k : Nat) : ℝ)) ≤ ((m - M : Nat) : ℝ) / (m : ℝ) := by
            rw [div_le_div_iff₀ hmk_pos hm_pos]
            have hnat : (m - M - k) * m ≤ (m - M) * (m - k) := by
              zify [hMm, show k ≤ m - M by omega, show k ≤ m by omega]
              nlinarith [show (0 : Int) ≤ (M : Int) * (k : Int) by positivity]
            exact_mod_cast hnat
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]; push_cast
          rw [mul_div_mul_comm, mul_comm ((((m - M : Nat) : ℝ) / (m : ℝ)) ^ k)]
          exact mul_le_mul hstep (ih (Nat.le_of_succ_le hk)) (by positivity) (by positivity)
    have hfac_ne : ((Nat.factorial s : Nat) : ℝ) ≠ 0 := by positivity
    have hc1_nat : Nat.choose (m - M) s * Nat.factorial s = Nat.descFactorial (m - M) s := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have hc2_nat : Nat.choose m s * Nat.factorial s = Nat.descFactorial m s := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have hc1 : (Nat.choose (m - M) s : ℝ) = (Nat.descFactorial (m - M) s : ℝ) / (Nat.factorial s : ℝ) :=
      eq_div_of_mul_eq hfac_ne (by exact_mod_cast hc1_nat)
    have hc2 : (Nat.choose m s : ℝ) = (Nat.descFactorial m s : ℝ) / (Nat.factorial s : ℝ) :=
      eq_div_of_mul_eq hfac_ne (by exact_mod_cast hc2_nat)
    rw [hc1, hc2, div_div_div_cancel_right₀ hfac_ne]
    exact hmul s hs
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp only [Nat.cast_zero, zero_div]; positivity

/-- Ratio `choose (m - a) (s - a) / choose m s ≤ (s / m)^a`. -/
theorem choose_sub_both_div_le (a s m : Nat) (ha : a ≤ s) (hs : s ≤ m) :
    ((Nat.choose (m - a) (s - a) : ℝ) / (Nat.choose m s : ℝ)) ≤ ((s : ℝ) / (m : ℝ)) ^ a := by
  induction a generalizing s m with
  | zero => simp only [Nat.sub_zero, pow_zero]; exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)
  | succ a ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · omega
      have ha' : a ≤ s - 1 := by omega
      have hs' : s - 1 ≤ m - 1 := by omega
      have ih1 := ih (s - 1) (m - 1) ha' hs'
      have hratio : ((Nat.choose (m - 1) (s - 1) : ℝ) / (Nat.choose m s : ℝ)) = (s : ℝ) / (m : ℝ) := by
        have hid : m * Nat.choose (m - 1) (s - 1) = Nat.choose m s * s := by
          calc m * Nat.choose (m - 1) (s - 1)
              = ((m - 1) + 1) * Nat.choose (m - 1) (s - 1) := by rw [Nat.sub_add_cancel hm_pos]
            _ = Nat.choose ((m - 1) + 1) ((s - 1) + 1) * ((s - 1) + 1) := Nat.add_one_mul_choose_eq (m - 1) (s - 1)
            _ = Nat.choose m s * s := by rw [Nat.sub_add_cancel hm_pos, Nat.sub_add_cancel (by omega : 1 ≤ s)]
        have hcr : (m : ℝ) * (Nat.choose (m - 1) (s - 1) : ℝ) = (Nat.choose m s : ℝ) * (s : ℝ) := by
          exact_mod_cast hid
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
        have hc_ne : (Nat.choose m s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
        field_simp [hm_ne, hc_ne]; linarith
      have hs_le : ((s - 1 : Nat) : ℝ) / ((m - 1 : Nat) : ℝ) ≤ (s : ℝ) / (m : ℝ) := by
        rcases eq_or_ne (m - 1) 0 with hm1 | hm1
        · have : s - 1 = 0 := by omega
          simp [hm1, this]; positivity
        · rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm1) (by exact_mod_cast hm_pos)]
          have hnat : (s - 1) * m ≤ s * (m - 1) := by
            zify [show 1 ≤ s by omega, show 1 ≤ m by omega]
            nlinarith [show (s : Int) ≤ (m : Int) by exact_mod_cast hs]
          exact_mod_cast hnat
      have hpow_le := pow_le_pow_left₀ (by positivity) hs_le a
      have hc_ne : (Nat.choose (m - 1) (s - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs').ne'
      rw [show m - (a + 1) = (m - 1) - a by omega, show s - (a + 1) = (s - 1) - a by omega, pow_succ]
      calc ((Nat.choose (m - 1 - a) (s - 1 - a) : ℝ) / (Nat.choose m s : ℝ))
          = ((Nat.choose (m - 1 - a) (s - 1 - a) : ℝ) / (Nat.choose (m - 1) (s - 1) : ℝ)) *
              ((Nat.choose (m - 1) (s - 1) : ℝ) / (Nat.choose m s : ℝ)) := by field_simp [hc_ne]
        _ ≤ (((s - 1 : Nat) : ℝ) / ((m - 1 : Nat) : ℝ)) ^ a * ((s : ℝ) / (m : ℝ)) := by
            rw [hratio]; exact mul_le_mul_of_nonneg_right ih1 (by positivity)
        _ ≤ ((s : ℝ) / (m : ℝ)) ^ a * ((s : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)

/-- Cardinality of fixed-size `s_L`-subsets is `choose m s_L`. -/
theorem card_lSubset (m sL : Nat) :
    Fintype.card (LSubSet m sL) = Nat.choose m sL := by
  have heq : Fintype.card (LSubSet m sL) = (Finset.powersetCard sL (Finset.univ : Finset (Fin m))).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun L _ => L.1)
      (fun L _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, L.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun S hS => ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Entropy is at most `log |S|` when supported on nonempty `S`. -/
theorem entropy_le_log_support {α : Type} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : IsDist p) (S : Finset α) (hS : S.Nonempty) (hsupp : ∀ x, x ∉ S → p x = 0) :
    entropy p ≤ Real.log (S.card : ℝ) := by
  have : Nonempty ↥S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let q : ↥S → ℝ := fun x => p x.1
  have hq : IsDist q := ⟨fun x => hp.nonneg x.1, by
    rw [Finset.sum_coe_sort S p, Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsupp x hx]
    exact hp.sum_eq_one⟩
  have hent : entropy p = entropy q := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hsupp x hx],
      ← Finset.sum_coe_sort S (fun x => Real.negMulLog (p x))]
  rw [hent, ← Fintype.card_coe S]
  exact entropy_le_log_card hq

/-- Match count on `ctx.I` expressed along `ctx.I.orderEmbOfFin`. -/
theorem EmbedCtx.matchCountOn_orderEmb {ctx : EmbedCtx} (x x' : GridVec ctx.t (5 * ctx.m)) :
    matchCountOn ctx.I x x' =
      (Finset.univ.filter fun j : Fin ctx.m =>
        x' (ctx.I.orderEmbOfFin ctx.hI j) = x (ctx.I.orderEmbOfFin ctx.hI j)).card := by
  unfold matchCountOn
  have himg_eq : Finset.univ.image (ctx.I.orderEmbOfFin ctx.hI) = ctx.I :=
    Finset.eq_of_subset_of_card_le
      (fun _ hi => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.orderEmbOfFin_mem _ _ j)
      (by rw [Finset.card_image_of_injective _ (ctx.I.orderEmbOfFin ctx.hI).injective,
        Finset.card_univ, Fintype.card_fin, ctx.hI])
  symm
  refine Finset.card_bij (fun j _ => ctx.I.orderEmbOfFin ctx.hI j)
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨Finset.orderEmbOfFin_mem ctx.I ctx.hI j, hj.symm⟩)
    (fun _ _ _ _ h => (ctx.I.orderEmbOfFin ctx.hI).injective h)
    (fun i hi => by
      have hiI : i ∈ Finset.univ.image (ctx.I.orderEmbOfFin ctx.hI) := by
        rw [himg_eq]; exact (Finset.mem_filter.mp hi).1
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hiI
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.symm⟩, rfl⟩)

/-- **`ST13` Lemma 6 (`lem:error`, Disjoint & Matching Success Probabilities of Embedding):**
For `u, v ∈ [t']^{n'}`:
(i) if `Match(u, v) = 0`, then `Pr[EE(X', Y) = 0] > 0.77`;
(ii) if `Match(u, v) = R`, `2 ≤ M`, `99 * m ≤ 10 * (m_rep * R * M)`, and `Pr[N_x = ∅] ≤ 5^{-M}`,
then `Pr[EE(X', Y) = 1] ≥ 0.80`. -/
theorem st13_lemma6_error {ctx : EmbedCtx} (u v : GridVec ctx.t' ctx.n') :
    (matchCountOn Finset.univ u v = 0 →
      (77 : ℝ) / 100 < probEvent (unifProbDist (EmbedRawSeed ctx)) fun s =>
        eeFn ctx.t (5 * ctx.m) (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
          (ctx.embedY v s.1 s.2.1 s.2.2.2.1) = false) ∧
    (matchCountOn Finset.univ u v = ctx.R → 2 ≤ ctx.M →
      99 * ctx.m ≤ 10 * (ctx.m_rep * ctx.R * ctx.M) →
      probEvent (unifProbDist (GridVec ctx.t (5 * ctx.m))) (fun x => (ctx.nx x).card = 0) ≤
        (5 : ℝ) ^ (-(ctx.M : ℝ)) →
      (80 : ℝ) / 100 ≤ probEvent (unifProbDist (EmbedRawSeed ctx)) fun s =>
        eeFn ctx.t (5 * ctx.m) (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
          (ctx.embedY v s.1 s.2.1 s.2.2.2.1) = true) := by
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  constructor
  · intro h0
    let f : GridVec ctx.t (5 * ctx.m) → GridVec ctx.t (5 * ctx.m) →
        Fin (Nat.factorial (ctx.k ^ ctx.m)) → ℝ :=
      fun x y rN => if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx x rN) y = false then 1 else 0
    have heq_f : probEvent (unifProbDist (EmbedRawSeed ctx)) (fun s =>
        eeFn ctx.t (5 * ctx.m) (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
          (ctx.embedY v s.1 s.2.1 s.2.2.2.1) = false) =
        (((ctx.t - 1 : Nat) : ℝ) / (ctx.t : ℝ)) ^ (5 * ctx.m) := by
      rw [probEvent_eq_expect_ite]; unfold EmbedCtx.embedX'
      change expect (unifProbDist (EmbedRawSeed ctx)) (fun s =>
          f (ctx.embedX u s.1 s.2.1 s.2.2.1) (ctx.embedY v s.1 s.2.1 s.2.2.2.1) s.2.2.2.2) = _
      rw [ctx.disj_expect_eq u v h0 f]; unfold expect unifProbDist; dsimp only [f]
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      have hx : ∀ x, (∑ yr : GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)),
            if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx x yr.2) yr.1 = false then (1 : ℝ) else 0) =
          (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) *
            ((ctx.t - 1 : Nat) : ℝ) ^ (5 * ctx.m) := fun x => by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hr : ∀ rN, (∑ y : GridVec ctx.t (5 * ctx.m),
            if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx x rN) y = false then (1 : ℝ) else 0) =
            ((ctx.t - 1 : Nat) : ℝ) ^ (5 * ctx.m) := fun rN => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
            card_ee_false_eq ctx.t (5 * ctx.m), Nat.cast_pow]
        simp_rw [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin]; push_cast
      rw [div_pow]; field_simp [(by positivity : (ctx.t : ℝ) ^ (5 * ctx.m) ≠ 0),
        (by positivity : (Nat.factorial (ctx.k ^ ctx.m) : ℝ) ≠ 0)]
    rw [heq_f]; exact pow_one_sub_gt_77 (by have := ctx.hm; omega) (by have := ctx.ht; omega)
  · intro hR hM2 hL_lb hiso1
    have herr_le : probEvent (unifProbDist (EmbedRawSeed ctx)) (fun s =>
        eeFn ctx.t (5 * ctx.m) (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
          (ctx.embedY v s.1 s.2.1 s.2.2.2.1) = false) ≤ (20 : ℝ) / 100 := by
      let ind : LSubSet ctx.m (ctx.m_rep * ctx.R) → GridVec ctx.t (5 * ctx.m) →
          Fin (Nat.factorial (ctx.k ^ ctx.m)) → GridVec ctx.t (5 * ctx.m) → ℝ :=
        fun _ x rN y => if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx x rN) y = false then 1 else 0
      rw [probEvent_eq_expect_ite]; unfold EmbedCtx.embedX'
      change expect (unifProbDist (EmbedRawSeed ctx)) (fun s =>
          ind ⟨ctx.matchFinSet u v s.1, ctx.matchFinSet_card u v hR s.1⟩
            (ctx.embedX u s.1 s.2.1 s.2.2.1) s.2.2.2.2 (ctx.embedY v s.1 s.2.1 s.2.2.2.1)) ≤ _
      rw [ctx.match_expect_eq u v hR ind]; unfold expect unifProbDist; dsimp only [ind]
      rw [← Finset.mul_sum]
      let emb := ctx.I.orderEmbOfFin ctx.hI
      let M_tot : ℝ := (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) *
          (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) *
          (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ)
      have hdiv_L : ((Nat.choose (ctx.m - ctx.M) (ctx.m_rep * ctx.R) : ℝ) /
          (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ)) ≤ 1 / 10 := by
        rw [card_lSubset]
        refine (choose_sub_div_choose_le ctx.M (ctx.m_rep * ctx.R) ctx.m ctx.hm ctx.hMm).trans ?_
        have h1e : (((ctx.m - ctx.M : Nat) : ℝ) / (ctx.m : ℝ)) ≤ Real.exp (-(ctx.M : ℝ) / (ctx.m : ℝ)) := by
          have hne_m : (ctx.m : ℝ) ≠ 0 := by have := ctx.hm; exact_mod_cast (by omega : ctx.m ≠ 0)
          rw [Nat.cast_sub ctx.hMm, sub_div, div_self hne_m]
          simpa [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(ctx.M : ℝ) / (ctx.m : ℝ))
        have hpow : (((ctx.m - ctx.M : Nat) : ℝ) / (ctx.m : ℝ)) ^ (ctx.m_rep * ctx.R) ≤
            Real.exp (-(99 : ℝ) / 10) :=
          calc _ ≤ (Real.exp (-(ctx.M : ℝ) / (ctx.m : ℝ))) ^ (ctx.m_rep * ctx.R) :=
                pow_le_pow_left₀ (by positivity) h1e _
            _ = Real.exp (((ctx.m_rep * ctx.R : Nat) : ℝ) * (-(ctx.M : ℝ) / (ctx.m : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ ≤ Real.exp (-(99 : ℝ) / 10) := Real.exp_le_exp.mpr (by
                have hm_pos : (0 : ℝ) < (ctx.m : ℝ) := by exact_mod_cast ctx.hm
                have h99 : (99 * ctx.m : ℝ) ≤ 10 * ((ctx.m_rep * ctx.R * ctx.M : Nat) : ℝ) := by exact_mod_cast hL_lb
                push_cast at h99 ⊢
                rw [show (ctx.m_rep : ℝ) * (ctx.R : ℝ) * (-(ctx.M : ℝ) / (ctx.m : ℝ)) =
                    -((ctx.m_rep : ℝ) * (ctx.R : ℝ) * (ctx.M : ℝ) / (ctx.m : ℝ)) by ring,
                  show -(99 : ℝ) / 10 = -(99 / 10 : ℝ) by ring, neg_le_neg_iff, le_div_iff₀ hm_pos]
                linarith)
        have he3 : (10 : ℝ) ≤ Real.exp 3 := by
          rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
          calc (10 : ℝ) ≤ (2.71 : ℝ) ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
        exact hpow.trans ((Real.exp_le_exp.mpr (by norm_num : -(99 : ℝ) / 10 ≤ -3)).trans
          (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he3))
      have hx_term : ∀ x : GridVec ctx.t (5 * ctx.m),
          (∑ L : LSubSet ctx.m (ctx.m_rep * ctx.R), ∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
            ∑ yAux : GridVec ctx.t (5 * ctx.m),
              if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx x rN) (ctx.matchSimY ctx.R (L, x, rN, yAux)) = false
              then (1 : ℝ) else 0) ≤ (1 / 10 : ℝ) * M_tot + (if (ctx.nx x).card = 0 then M_tot else 0) := fun x => by
        by_cases h0c : (ctx.nx x).card = 0
        · simp only [h0c, ↓reduceIte]
          calc _ ≤ ∑ _L : LSubSet ctx.m (ctx.m_rep * ctx.R), ∑ _rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
                ∑ _yAux : GridVec ctx.t (5 * ctx.m), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = M_tot := by simp [M_tot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
            _ ≤ _ := by linarith [show (0 : ℝ) ≤ M_tot by positivity]
        · have hne : (ctx.nx x).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0c)
          simp only [h0c, ↓reduceIte, add_zero]; rw [Finset.sum_comm]
          have hr : ∀ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
              (∑ L : LSubSet ctx.m (ctx.m_rep * ctx.R), ∑ yAux : GridVec ctx.t (5 * ctx.m),
                if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx x rN) (ctx.matchSimY ctx.R (L, x, rN, yAux)) = false
                then (1 : ℝ) else 0) ≤
              (1 / 10 : ℝ) * (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) *
                (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) := fun rN => by
            let x' := ctx.sampleNx x rN
            let K : Finset (Fin ctx.m) := Finset.univ.filter fun j : Fin ctx.m => x' (emb j) = x (emb j)
            have hK_ge : ctx.M ≤ K.card := by
              rw [← ctx.matchCountOn_orderEmb x x']; exact ((ctx.mem_nx_iff x x').mp ((ctx.sampleNx_mem x rN).2 hne)).2
            have hdisj_of : ∀ (L : LSubSet ctx.m (ctx.m_rep * ctx.R)) yAux,
                eeFn ctx.t (5 * ctx.m) x' (ctx.matchSimY ctx.R (L, x, rN, yAux)) = false → Disjoint L.1 K := by
              intro L yAux hf; rw [Finset.disjoint_left]; intro j hjL hjK
              have hy : ctx.matchSimY ctx.R (L, x, rN, yAux) (emb j) = x (emb j) := by
                have hjmem : emb j ∈ ctx.matchGridSet L.1 := Finset.mem_image_of_mem _ hjL
                simp only [EmbedCtx.matchSimY, hjmem, ↓reduceIte]
              unfold eeFn at hf; simp only [decide_eq_false_iff_not, not_exists] at hf
              exact hf (emb j) ((Finset.mem_filter.mp hjK).2.trans hy.symm)
            have hsumL_le : (∑ L : LSubSet ctx.m (ctx.m_rep * ctx.R), if Disjoint L.1 K then (1 : ℝ) else 0) ≤
                (1 / 10 : ℝ) * (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) := by
              have hc_le : (Finset.univ.filter fun L : LSubSet ctx.m (ctx.m_rep * ctx.R) =>
                  Disjoint L.1 K).card ≤ Nat.choose (ctx.m - ctx.M) (ctx.m_rep * ctx.R) := by
                refine le_trans ?_ (Nat.choose_le_choose _ (Nat.sub_le_sub_left hK_ge ctx.m))
                rw [show ctx.m - K.card = (Finset.univ \ K).card by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin],
                  ← Finset.card_powersetCard]
                exact Finset.card_le_card_of_injOn (fun L => L.1)
                  (fun L hL => Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
                    ⟨fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                      Finset.disjoint_left.mp (Finset.mem_filter.mp hL).2 hj⟩, L.2⟩))
                  (fun _ _ _ _ h => Subtype.ext h)
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
              exact (Nat.cast_le.mpr hc_le).trans ((div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hdiv_L)
            calc _ ≤ ∑ L : LSubSet ctx.m (ctx.m_rep * ctx.R),
                    (if Disjoint L.1 K then (1 : ℝ) else 0) * (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) := by
                  refine Finset.sum_le_sum fun L _ => ?_; by_cases hD : Disjoint L.1 K
                  · simp only [hD, ↓reduceIte, one_mul]
                    calc (∑ yAux : GridVec ctx.t (5 * ctx.m),
                            if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx x rN)
                                (ctx.matchSimY ctx.R (L, x, rN, yAux)) = false then (1 : ℝ) else 0)
                        ≤ ∑ _yAux : GridVec ctx.t (5 * ctx.m), (1 : ℝ) :=
                          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                      _ = (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) := by
                          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                  · simp only [hD, ↓reduceIte, zero_mul]
                    exact le_of_eq (Finset.sum_eq_zero fun yAux _ => by
                      split_ifs with hf; exact absurd (hdisj_of L yAux hf) hD; rfl)
              _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsumL_le (Nat.cast_nonneg _)
          calc _ ≤ ∑ _rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
                (1 / 10 : ℝ) * (Fintype.card (LSubSet ctx.m (ctx.m_rep * ctx.R)) : ℝ) *
                  (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) := Finset.sum_le_sum fun rN _ => hr rN
            _ = _ := by simp [M_tot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      let P_e : ℝ := probEvent (unifProbDist (GridVec ctx.t (5 * ctx.m))) fun x => (ctx.nx x).card = 0
      have hP_e : P_e = ((Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => (ctx.nx x).card = 0).card : ℝ) /
          (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) := by
        dsimp only [P_e]; rw [probEvent_eq_expect_ite]; unfold expect unifProbDist; dsimp only
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one, inv_mul_eq_div]
      have hcard_sim : (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ) =
          (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) * M_tot := by
        dsimp only [M_tot]; simp only [Fintype.card_prod]; push_cast; ring
      have hcG_ne : (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hsum_le : (∑ s : MatchSimSeed ctx ctx.R,
            if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx s.2.1 s.2.2.1) (ctx.matchSimY ctx.R s) = false
            then (1 : ℝ) else 0) ≤ ((1 / 10 : ℝ) + P_e) * (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
        calc _ ≤ ∑ x : GridVec ctx.t (5 * ctx.m), ((1 / 10 : ℝ) * M_tot +
                if (ctx.nx x).card = 0 then M_tot else 0) := Finset.sum_le_sum fun x _ => hx_term x
          _ = (1 / 10 : ℝ) * (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) * M_tot +
                ((Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => (ctx.nx x).card = 0).card : ℝ) * M_tot := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
          _ = ((1 / 10 : ℝ) + P_e) * (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ) := by
              rw [hcard_sim, hP_e]; field_simp [hcG_ne]
      have h5M_le : P_e ≤ 1 / 25 := by
        have h25 : (25 : ℝ) ≤ (5 : ℝ) ^ (ctx.M : ℝ) :=
          le_trans (by norm_num : (25 : ℝ) ≤ (5 : ℝ) ^ (2 : ℝ))
            (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) (by exact_mod_cast hM2))
        have hneg := inv_anti₀ (by norm_num : (0 : ℝ) < 25) h25
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)] at hneg; exact hiso1.trans (by linarith)
      have hcS_pos : (0 : ℝ) < (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hdiv_s : (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ)⁻¹ * (∑ s : MatchSimSeed ctx ctx.R,
          if eeFn ctx.t (5 * ctx.m) (ctx.sampleNx s.2.1 s.2.2.1) (ctx.matchSimY ctx.R s) = false
          then (1 : ℝ) else 0) ≤ 1 / 10 + P_e :=
        (inv_mul_le_iff₀ hcS_pos).mpr (by linarith [hsum_le])
      linarith [hdiv_s, h5M_le]
    linarith [probEvent_bool_add (unifProbDist (EmbedRawSeed ctx)) (fun s =>
      eeFn ctx.t (5 * ctx.m) (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
        (ctx.embedY v s.1 s.2.1 s.2.2.2.1))]

/-- Joint distribution of `(X', X_I)` under uniform `(X, rN)` in `EmbedCtx`. -/
noncomputable def EmbedCtx.pairLawX'XI (ctx : EmbedCtx) :
    GridVec ctx.t (5 * ctx.m) × GridVec ctx.t ctx.m → ℝ :=
  fun x'xI =>
    ∑ x ∈ Finset.univ.filter (fun x : GridVec ctx.t (5 * ctx.m) =>
        (fun j : Fin ctx.m => x (ctx.I.orderEmbOfFin ctx.hI j)) = x'xI.2),
      ∑ rN ∈ Finset.univ.filter (fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
        ctx.sampleNx x rN = x'xI.1), unifDist (x, rN)

/-- `pairLawX'XI ctx` is a valid finite probability distribution. -/
theorem EmbedCtx.isDist_pairLawX'XI (ctx : EmbedCtx) : IsDist (ctx.pairLawX'XI) := by
  classical
  refine ⟨fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)))).nonneg _, ?_⟩
  unfold EmbedCtx.pairLawX'XI; rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ xI : GridVec ctx.t ctx.m,
      (∑ x' : GridVec ctx.t (5 * ctx.m), ∑ x ∈ Finset.univ.filter (fun x : GridVec ctx.t (5 * ctx.m) =>
          (fun j : Fin ctx.m => x (ctx.I.orderEmbOfFin ctx.hI j)) = xI),
          ∑ rN ∈ Finset.univ.filter (fun rN => ctx.sampleNx x rN = x'), unifDist (x, rN)) =
      ∑ x ∈ Finset.univ.filter (fun x : GridVec ctx.t (5 * ctx.m) =>
          (fun j : Fin ctx.m => x (ctx.I.orderEmbOfFin ctx.hI j)) = xI),
        ∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)), unifDist (x, rN) := fun xI => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_fiberwise_of_maps_to (g := ctx.sampleNx x) (fun _ _ => Finset.mem_univ _) _
  simp_rw [h1]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun x : GridVec ctx.t (5 * ctx.m) =>
      fun j : Fin ctx.m => x (ctx.I.orderEmbOfFin ctx.hI j)) (fun _ _ => Finset.mem_univ _) _,
    ← Fintype.sum_prod_type]
  exact (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)))).sum_eq_one

/-- **`ST13` Lemma 9 (`lem:x-uniform`, Conditional Entropy of `X_I` Given `X'`):**
When `Theorem 3(ii)` holds, `H(X_I | X') ≥ m ln t - M ln k - (5m) ln k / 5^M - ln 2`. -/
theorem st13_lemma9_x_uniform {ctx : EmbedCtx}
    (hiso2 : ((ctx.m : ℝ) - (ctx.M : ℝ)) * Real.logb 2 (ctx.k : ℝ) -
        ((5 * ctx.m : Nat) : ℝ) * Real.logb 2 (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) ≤
      expect (unifProbDist (GridVec ctx.t (5 * ctx.m))) fun x => logZero (ctx.nx x).card) :
    (ctx.m : ℝ) * Real.log (ctx.t : ℝ) - (ctx.M : ℝ) * Real.log (ctx.k : ℝ) -
        ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) - Real.log 2 ≤
      condEntropyPair (ctx.pairLawX'XI) := by
  classical
  let proj : GridVec ctx.t (5 * ctx.m) → GridVec ctx.t ctx.m := fun x j => x (ctx.I.orderEmbOfFin ctx.hI j)
  let pXI_X' : GridVec ctx.t ctx.m × GridVec ctx.t (5 * ctx.m) → ℝ := fun p => ctx.pairLawX'XI (p.2, p.1)
  have hpXI_dist : IsDist pXI_X' := ⟨fun p => ctx.isDist_pairLawX'XI.nonneg (p.2, p.1), by
    dsimp only [pXI_X']; rw [Fintype.sum_prod_type, Finset.sum_comm, ← Fintype.sum_prod_type]
    exact ctx.isDist_pairLawX'XI.sum_eq_one⟩
  let pX_X' : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) → ℝ := fun p =>
    ∑ rN ∈ Finset.univ.filter (fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
      ctx.sampleNx p.1 rN = p.2), unifDist (p.1, rN)
  have hpX_dist : IsDist pX_X' := ⟨fun _ => Finset.sum_nonneg fun _ _ =>
      (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)))).nonneg _, by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : GridVec ctx.t (5 * ctx.m), (∑ x' : GridVec ctx.t (5 * ctx.m), pX_X' (x, x')) =
        ∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)), unifDist (x, rN) := fun x =>
      Finset.sum_fiberwise_of_maps_to (g := ctx.sampleNx x) (fun _ _ => Finset.mem_univ _) _
    simp_rw [h1]; rw [← Fintype.sum_prod_type]
    exact (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)))).sum_eq_one⟩
  have hchain1 := entropy_pair_eq_add_cond ctx.isDist_pairLawX'XI
  have hchain2 := entropy_pair_eq_add_cond hpXI_dist
  have hjoint_eq : entropy (ctx.pairLawX'XI) = entropy pXI_X' := by
    unfold entropy; exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
  have hX'_ub : entropy (pairMargA (ctx.pairLawX'XI)) ≤ (ctx.m : ℝ) * Real.log (ctx.k : ℝ) + Real.log 2 := by
    let suppX' : Finset (GridVec ctx.t (5 * ctx.m)) := insert ctx.x_e ctx.T
    have hsuppX' : ∀ x', x' ∉ suppX' → pairMargA (ctx.pairLawX'XI) x' = 0 := fun x' hx' => by
      unfold pairMargA EmbedCtx.pairLawX'XI
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun rN hrN => by
        have heq : ctx.sampleNx x rN = x' := (Finset.mem_filter.mp hrN).2
        exact absurd (heq ▸ (ctx.sampleNx_mem x rN).1) hx'
    have hc : suppX'.card = ctx.T.card + 1 := Finset.card_insert_of_notMem ctx.hx_e
    have hcard_le : (suppX'.card : ℝ) ≤ 2 * (ctx.k : ℝ) ^ ctx.m := by
      have := Nat.one_le_pow ctx.m ctx.k ctx.hk1; rw [hc, ctx.hT_card]
      exact_mod_cast (by omega : ctx.k ^ ctx.m + 1 ≤ 2 * ctx.k ^ ctx.m)
    have hk_pos : (0 : ℝ) < (ctx.k : ℝ) := by exact_mod_cast ctx.hk1
    calc _ ≤ Real.log (suppX'.card : ℝ) := entropy_le_log_support (isDist_pairMargA ctx.isDist_pairLawX'XI)
          suppX' ⟨ctx.x_e, Finset.mem_insert_self _ _⟩ hsuppX'
      _ ≤ Real.log (2 * (ctx.k : ℝ) ^ ctx.m) := Real.log_le_log (by rw [hc]; exact_mod_cast Nat.succ_pos _) hcard_le
      _ = _ := by rw [Real.log_mul (by norm_num) (pow_ne_zero _ hk_pos.ne'), Real.log_pow]; ring
  have hXI_eq : entropy (pairMargA pXI_X') = (ctx.m : ℝ) * Real.log (ctx.t : ℝ) := by
    have ht_pos : (0 : ℝ) < (ctx.t : ℝ) := by exact_mod_cast NeZero.pos ctx.t
    have hmarg_unif : pairMargA pXI_X' = unifDist := funext fun xI => by
      change (∑ b : GridVec ctx.t (5 * ctx.m), ∑ x ∈ Finset.univ.filter (fun x => proj x = xI),
        ∑ rN ∈ Finset.univ.filter (fun rN => ctx.sampleNx x rN = b), unifDist (x, rN)) = unifDist xI
      rw [Finset.sum_comm]
      have hfib : (∑ x ∈ Finset.univ.filter (fun x : GridVec ctx.t (5 * ctx.m) => proj x = xI),
            ∑ x' : GridVec ctx.t (5 * ctx.m),
              ∑ rN ∈ Finset.univ.filter (fun rN => ctx.sampleNx x rN = x'), unifDist (x, rN)) =
          ∑ x ∈ Finset.univ.filter (fun x : GridVec ctx.t (5 * ctx.m) => proj x = xI),
            (1 / (ctx.t : ℝ) ^ (5 * ctx.m)) := Finset.sum_congr rfl fun x _ => by
        rw [Finset.sum_fiberwise_of_maps_to (g := ctx.sampleNx x) (fun _ _ => Finset.mem_univ _)]
        unfold unifDist; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; push_cast
        field_simp [(by positivity : (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) ≠ 0), ht_pos.ne']
      rw [hfib, Finset.sum_const, nsmul_eq_mul]
      have hcard_fib : (Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => proj x = xI).card =
          ctx.t ^ (5 * ctx.m - ctx.m) := by
        have hpi : Fintype.card ↥(Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => proj x = xI) =
            Fintype.card (↥(Finset.univ \ ctx.I) → Fin ctx.t) :=
          Fintype.card_congr
            { toFun := fun ⟨x, _⟩ i => x i.1
              invFun := fun g => ⟨fun i =>
                  if hi : i ∈ ctx.I then xI ((Finset.orderIsoOfFin ctx.I ctx.hI).symm ⟨i, hi⟩)
                  else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => by
                  simp only [proj, Finset.orderEmbOfFin_mem ctx.I ctx.hI j, ↓reduceDIte]
                  congr 1; exact (ctx.I.orderIsoOfFin ctx.hI).symm_apply_apply j⟩⟩
              left_inv := fun ⟨x, hx⟩ => Subtype.ext (funext fun i => by
                have hpx : proj x = xI := (Finset.mem_filter.mp hx).2
                by_cases hi : i ∈ ctx.I
                · simp only [hi, ↓reduceDIte, ← hpx, proj]
                  exact congrArg x (congrArg Subtype.val ((Finset.orderIsoOfFin ctx.I ctx.hI).apply_symm_apply ⟨i, hi⟩))
                · simp [hi])
              right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2] }
        rw [← Fintype.card_coe, hpi, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset
          (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Fintype.card_fin, ctx.hI]
      rw [hcard_fib]; unfold unifDist; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      nth_rw 2 [show 5 * ctx.m = ctx.m + (5 * ctx.m - ctx.m) by omega]; rw [pow_add]; push_cast; field_simp [ht_pos.ne']
    rw [hmarg_unif]; unfold entropy unifDist; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp only [Real.negMulLog, Nat.cast_pow, one_div, Real.log_inv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Real.log_pow]
    field_simp [(by positivity : (ctx.t : ℝ) ^ ctx.m ≠ 0)]
  have hproj_le : condEntropyPair pX_X' ≤ condEntropyPair pXI_X' := by
    have : (fun cb : GridVec ctx.t ctx.m × GridVec ctx.t (5 * ctx.m) =>
        ∑ x ∈ Finset.univ.filter (fun x => proj x = cb.1), pX_X' (x, cb.2)) = pXI_X' := funext fun ⟨_, _⟩ => rfl
    rw [← this]; exact condEntropyPair_of_proj_le hpX_dist proj
  have hcond_X_ge : (ctx.m - ctx.M : ℝ) * Real.log (ctx.k : ℝ) -
      ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) ≤ condEntropyPair pX_X' := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_rw : ∀ u : ℝ, Real.logb 2 u * Real.log 2 = Real.log u := fun u => div_mul_cancel₀ _ hlog2_pos.ne'
    have hiso_ln := mul_le_mul_of_nonneg_right hiso2 hlog2_pos.le
    rw [sub_mul, mul_assoc, div_mul_eq_mul_div, mul_assoc (a := ((5 * ctx.m : Nat) : ℝ)), hlogb_rw] at hiso_ln
    have hiso_ln' : ((ctx.m : ℝ) - (ctx.M : ℝ)) * Real.log (ctx.k : ℝ) -
        ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) ≤
        ∑ x : GridVec ctx.t (5 * ctx.m), unifDist x * (logZero (ctx.nx x).card * Real.log 2) := by
      refine hiso_ln.trans_eq ?_; unfold expect unifProbDist unifDist; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hcond_eq : condEntropyPair pX_X' = ∑ x : GridVec ctx.t (5 * ctx.m),
          unifDist x * (if (ctx.nx x).Nonempty then Real.log ((ctx.nx x).card : ℝ) else 0) := by
      unfold condEntropyPair; refine Finset.sum_congr rfl fun x _ => ?_
      have hma : pairMargA pX_X' x = unifDist x := by
        unfold pairMargA pX_X'; dsimp only
        rw [Finset.sum_fiberwise_of_maps_to (g := ctx.sampleNx x) (fun _ _ => Finset.mem_univ _)]
        unfold unifDist; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]; push_cast
        field_simp [(by positivity : (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) ≠ 0)]
      have hma_pos : unifDist x ≠ 0 := by
        unfold unifDist; rw [one_div]
        exact inv_ne_zero (Nat.cast_ne_zero (R := ℝ) |>.mpr (Fintype.card_pos (α := GridVec ctx.t (5 * ctx.m))).ne')
      rw [hma]; congr 1
      by_cases hne : (ctx.nx x).Nonempty
      · simp only [hne, ↓reduceIte]
        have hdvd := Nat.dvd_factorial hne.card_pos (ctx.hT_card ▸ Finset.card_le_card Finset.inter_subset_right)
        have hcb : ∀ x', condPairB pX_X' x x' = if x' ∈ ctx.nx x then ((ctx.nx x).card : ℝ)⁻¹ else 0 := fun x' => by
          dsimp only [condPairB]; rw [hma]; simp only [hma_pos, ↓reduceIte]; dsimp only [pX_X']; unfold unifDist
          rw [Finset.sum_const, nsmul_eq_mul, ctx.sampleNx_fiber_card]
          by_cases hx' : x' ∈ ctx.nx x
          · simp only [hne, hx', ↓reduceIte, Fintype.card_prod, Fintype.card_fin]
            rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hne.card_pos.ne')]; push_cast
            field_simp
              [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) ≠ 0),
               (by positivity : ((Nat.factorial (ctx.k ^ ctx.m) : Nat) : ℝ) ≠ 0),
               (Nat.cast_ne_zero.mpr hne.card_pos.ne' : ((ctx.nx x).card : ℝ) ≠ 0)]
          · simp [hne, hx']
        unfold entropy; simp_rw [hcb, apply_ite Real.negMulLog, Real.negMulLog_zero]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp only [Real.negMulLog, Real.log_inv]
        field_simp [(Nat.cast_ne_zero.mpr hne.card_pos.ne' : ((ctx.nx x).card : ℝ) ≠ 0)]
      · simp only [hne, ↓reduceIte]
        have hcb : ∀ x', condPairB pX_X' x x' = if x' = ctx.x_e then 1 else 0 := fun x' => by
          dsimp only [condPairB]; rw [hma]; simp only [hma_pos, ↓reduceIte]; dsimp only [pX_X']; unfold unifDist
          rw [Finset.sum_const, nsmul_eq_mul, ctx.sampleNx_fiber_card]
          by_cases hx' : x' = ctx.x_e
          · simp only [hne, hx', ↓reduceIte, Fintype.card_prod, Fintype.card_fin]; push_cast
            field_simp
              [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) ≠ 0),
               (by positivity : ((Nat.factorial (ctx.k ^ ctx.m) : Nat) : ℝ) ≠ 0)]
          · simp [hne, hx']
        unfold entropy; simp_rw [hcb]
        rw [Finset.sum_eq_single ctx.x_e (fun _ _ hb => by simp [hb]) (fun hm => absurd (Finset.mem_univ _) hm)]; simp
    refine hiso_ln'.trans (hcond_eq ▸ Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (by
        by_cases hne : (ctx.nx x).Nonempty
        · simp only [hne, ↓reduceIte, logZero, hne.card_pos.ne']; exact (hlogb_rw _).le
        · have hc0 : (ctx.nx x).card = 0 := Finset.not_nonempty_iff_eq_empty.mp hne ▸ Finset.card_empty
          simp only [hne, ↓reduceIte, logZero, hc0]; linarith)
        ((isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).nonneg x))
  linarith

/-- Joint distribution of `(X', Y)` under `MatchSimSeed ctx ctx.R` for `Match(u, v) = R`. -/
noncomputable def EmbedCtx.pairLawX'Y (ctx : EmbedCtx) :
    GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) → ℝ :=
  fun x'y =>
    ∑ s ∈ Finset.univ.filter (fun s : MatchSimSeed ctx ctx.R =>
        ctx.sampleNx s.2.1 s.2.2.1 = x'y.1 ∧ ctx.matchSimY ctx.R s = x'y.2), unifDist s

/-- `pairLawX'Y ctx` is a valid probability distribution on `[t]^{5m} × [t]^{5m}`. -/
theorem EmbedCtx.isDist_pairLawX'Y (ctx : EmbedCtx) : IsDist (ctx.pairLawX'Y) := by
  classical
  refine ⟨fun _ => Finset.sum_nonneg fun _ _ => (isDist_unifDist (α := MatchSimSeed ctx ctx.R)).nonneg _, ?_⟩
  rw [show (∑ x'y : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m), ctx.pairLawX'Y x'y) =
      ∑ x'y, ∑ s ∈ Finset.univ.filter (fun s : MatchSimSeed ctx ctx.R =>
        (ctx.sampleNx s.2.1 s.2.2.1, ctx.matchSimY ctx.R s) = x'y), unifDist s from by
    refine Finset.sum_congr rfl fun x'y _ => ?_
    unfold EmbedCtx.pairLawX'Y; congr 1; ext s; simp [Prod.ext_iff]]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) unifDist]
  exact (isDist_unifDist (α := MatchSimSeed ctx ctx.R)).sum_eq_one

/-- Coordinates in `Fin m` where embedded vectors match on `I`. -/
noncomputable def EmbedCtx.matchFin (ctx : EmbedCtx) (x x' : GridVec ctx.t (5 * ctx.m)) :
    Finset (Fin ctx.m) :=
  Finset.univ.filter fun j : Fin ctx.m =>
    x' (ctx.I.orderEmbOfFin ctx.hI j) = x (ctx.I.orderEmbOfFin ctx.hI j)

private theorem sum_LSubSet_inter_card (m sL : Nat) (hsL : 1 ≤ sL) (hsLm : sL ≤ m)
    (K : Finset (Fin m)) :
    (∑ L : LSubSet m sL, ((K ∩ L.1).card : ℝ)) =
      (K.card : ℝ) * ((sL : ℝ) / (m : ℝ)) * (Fintype.card (LSubSet m sL) : ℝ) := by
  have hm_pos : 0 < m := lt_of_lt_of_le hsL hsLm
  have hL_sum : (∑ L : LSubSet m sL, ((K ∩ L.1).card : ℝ)) =
      ∑ j ∈ K, ((Finset.univ.filter fun L : LSubSet m sL => j ∈ L.1).card : ℝ) := by
    have h1 : ∀ L : LSubSet m sL, ((K ∩ L.1).card : ℝ) = ∑ j ∈ K, if j ∈ L.1 then (1 : ℝ) else 0 := by
      intro L; rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hj_card : ∀ j : Fin m,
      (Finset.univ.filter fun L : LSubSet m sL => j ∈ L.1).card = Nat.choose (m - 1) (sL - 1) := by
    intro j
    have heq : (Finset.univ.filter fun L : LSubSet m sL => j ∈ L.1).card =
        ((Finset.univ.erase j).powersetCard (sL - 1)).card := by
      refine Finset.card_bij (fun L _ => L.1.erase j) ?_ ?_ ?_
      · intro L hL
        have hjL : j ∈ L.1 := (Finset.mem_filter.mp hL).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j (Finset.subset_univ _), ?_⟩
        rw [Finset.card_erase_of_mem hjL, L.2]
      · intro L₁ hL₁ L₂ hL₂ heq
        exact Subtype.ext (by rw [← Finset.insert_erase (Finset.mem_filter.mp hL₁).2, heq,
          Finset.insert_erase (Finset.mem_filter.mp hL₂).2])
      · intro B hB
        obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
        have hjB : j ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
        have hc : (insert j B).card = sL := by rw [Finset.card_insert_of_notMem hjB, hBcard]; omega
        exact ⟨⟨insert j B, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert hjB⟩
    rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hratio : (Nat.choose (m - 1) (sL - 1) : ℝ) = ((sL : ℝ) / (m : ℝ)) * (Nat.choose m sL : ℝ) := by
    have hid : m * Nat.choose (m - 1) (sL - 1) = Nat.choose m sL * sL := by
      calc m * Nat.choose (m - 1) (sL - 1)
          = ((m - 1) + 1) * Nat.choose (m - 1) (sL - 1) := by rw [Nat.sub_add_cancel hm_pos]
        _ = Nat.choose ((m - 1) + 1) ((sL - 1) + 1) * ((sL - 1) + 1) :=
            Nat.add_one_mul_choose_eq (m - 1) (sL - 1)
        _ = Nat.choose m sL * sL := by rw [Nat.sub_add_cancel hm_pos, Nat.sub_add_cancel hsL]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hr : (m : ℝ) * (Nat.choose (m - 1) (sL - 1) : ℝ) = (Nat.choose m sL : ℝ) * (sL : ℝ) := by
      exact_mod_cast hid
    field_simp [hm_ne]; linarith
  rw [hL_sum]
  simp_rw [hj_card, Finset.sum_const, nsmul_eq_mul, card_lSubset, hratio]; ring

/-- Outside `L`, expected false-positive matches satisfy `E[|Z \ L|] ≤ 1/20`. -/
theorem EmbedCtx.exp_Z_diff_le (ctx : EmbedCtx) :
    expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s =>
      ((ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1) \ s.1.1).card : ℝ)) ≤ 1 / 20 := by
  let sL := ctx.m_rep * ctx.R; let emb := ctx.I.orderEmbOfFin ctx.hI
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  unfold expect unifProbDist; dsimp only; rw [← Finset.mul_sum]
  have hsum_y : ∀ (L : LSubSet ctx.m sL) (x : GridVec ctx.t (5 * ctx.m)) rN,
      (∑ yAux : GridVec ctx.t (5 * ctx.m),
        ((ctx.matchFin (ctx.matchSimY ctx.R (L, x, rN, yAux)) (ctx.sampleNx x rN) \ L.1).card : ℝ)) ≤
      ((ctx.m : ℝ) / (ctx.t : ℝ)) * (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) := fun L x rN => by
    let x' := ctx.sampleNx x rN
    have heq_sum : ∀ yAux : GridVec ctx.t (5 * ctx.m),
        ((ctx.matchFin (ctx.matchSimY ctx.R (L, x, rN, yAux)) x' \ L.1).card : ℝ) =
        ∑ j ∈ Finset.univ \ L.1, if x' (emb j) = yAux (emb j) then (1 : ℝ) else 0 := fun yAux => by
      have hs : ctx.matchFin (ctx.matchSimY ctx.R (L, x, rN, yAux)) x' \ L.1 =
          (Finset.univ \ L.1).filter fun j : Fin ctx.m => x' (emb j) = yAux (emb j) := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, EmbedCtx.matchFin]
        have hnotL : j ∉ L.1 → ctx.matchSimY ctx.R (L, x, rN, yAux) (emb j) = yAux (emb j) := fun hjL => by
          have hni : emb j ∉ ctx.matchGridSet L.1 := fun hm => by
            obtain ⟨j', hj', hj_eq⟩ := Finset.mem_image.mp hm
            exact hjL (((ctx.I.orderEmbOfFin ctx.hI).injective hj_eq) ▸ hj')
          simp only [EmbedCtx.matchSimY, hni, ↓reduceIte]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.trans (hnotL h2)⟩, fun ⟨h2, h1⟩ => ⟨h1.trans (hnotL h2).symm, h2⟩⟩
      rw [hs, Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun yAux _ => heq_sum yAux, Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => le_of_eq (by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        show (Finset.univ.filter fun yAux : GridVec ctx.t (5 * ctx.m) => x' (emb j) = yAux (emb j)) =
          Finset.univ.filter fun yAux : GridVec ctx.t (5 * ctx.m) => ∀ i ∈ ({emb j} : Finset _), yAux i = x' i by
          ext yAux; simp [eq_comm], card_grid_eqOn, Finset.card_singleton, Nat.cast_pow])).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (ctx.m : ℝ) * (ctx.t : ℝ) ^ (5 * ctx.m - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)) (by positivity)
      _ = _ := by
          have ht_pow : (ctx.t : ℝ) ^ (5 * ctx.m) = (ctx.t : ℝ) * (ctx.t : ℝ) ^ (5 * ctx.m - 1) := by
            have hm := ctx.hm; conv_lhs => rw [show 5 * ctx.m = 1 + (5 * ctx.m - 1) by omega, pow_add, pow_one]
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ht_pow]
          field_simp [(by exact_mod_cast ht_pos.ne' : (ctx.t : ℝ) ≠ 0)]
  have htot_y : (∑ s : MatchSimSeed ctx ctx.R,
        ((ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1) \ s.1.1).card : ℝ)) ≤
      ((ctx.m : ℝ) / (ctx.t : ℝ)) * (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun rN _ =>
      hsum_y L x rN).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]; push_cast; ring)
  have hm_t : (ctx.m : ℝ) / (ctx.t : ℝ) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ (by exact_mod_cast ht_pos) (by norm_num)]
    nlinarith [show 20 * (ctx.m : ℝ) ≤ (ctx.t : ℝ) by exact_mod_cast ctx.ht]
  exact ((inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith [htot_y])).trans hm_t

/-- Inside `L`, expected matches scale linearly by `s_L / m`. -/
theorem EmbedCtx.exp_Z_inter_eq (ctx : EmbedCtx) :
    expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s =>
      ((ctx.matchFin s.2.1 (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1).card : ℝ)) =
      (((ctx.m_rep * ctx.R : Nat) : ℝ) / (ctx.m : ℝ)) *
        expect (unifProbDist (GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)))) fun xr =>
          ((ctx.matchFin xr.1 (ctx.sampleNx xr.1 xr.2)).card : ℝ) := by
  let sL := ctx.m_rep * ctx.R; let XrSeed := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))
  have hsL_ge1 : 1 ≤ sL := Nat.mul_pos ctx.hm_rep1 ctx.hR1
  have hsL_le_m : sL ≤ ctx.m := le_trans (Nat.mul_le_mul_left _ ctx.hRn') ctx.hrep_le
  unfold expect unifProbDist; dsimp only; rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_L : (∑ s : MatchSimSeed ctx ctx.R, ((ctx.matchFin s.2.1 (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1).card : ℝ)) =
      (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) * (Fintype.card (LSubSet ctx.m sL) : ℝ) *
        ((sL : ℝ) / (ctx.m : ℝ)) * ∑ xr : XrSeed, ((ctx.matchFin xr.1 (ctx.sampleNx xr.1 xr.2)).card : ℝ) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hy_const : ∀ (L : LSubSet ctx.m sL) x rN, (∑ _yAux : GridVec ctx.t (5 * ctx.m),
          ((ctx.matchFin x (ctx.sampleNx x rN) ∩ L.1).card : ℝ)) =
        (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) * ((ctx.matchFin x (ctx.sampleNx x rN) ∩ L.1).card : ℝ) :=
      fun _ _ _ => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hy_const, ← Finset.mul_sum]; rw [Finset.sum_comm]
    rw [show (∑ x : GridVec ctx.t (5 * ctx.m), ∑ L : LSubSet ctx.m sL,
          ∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)), ((ctx.matchFin x (ctx.sampleNx x rN) ∩ L.1).card : ℝ)) =
        ∑ xr : XrSeed, ∑ L : LSubSet ctx.m sL, ((ctx.matchFin xr.1 (ctx.sampleNx xr.1 xr.2) ∩ L.1).card : ℝ) by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    simp_rw [sum_LSubSet_inter_card ctx.m sL hsL_ge1 hsL_le_m, ← Finset.sum_mul]; ring
  have hcard_S : (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ) =
      (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) * (Fintype.card (LSubSet ctx.m sL) : ℝ) *
        (Fintype.card XrSeed : ℝ) := by simp only [Fintype.card_prod, XrSeed]; push_cast; ring
  have halg : ∀ a b c u S : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → (a * b * c)⁻¹ * (a * b * u * S) = u * (c⁻¹ * S) :=
    fun _ _ _ _ _ ha hb hc => by field_simp [ha, hb, hc]
  rw [hsum_L, hcard_S]
  exact halg _ _ _ _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem EmbedCtx.exp_Z_band_tail {ctx : EmbedCtx} (hM1448 : 1448 ≤ ctx.M) (hk80 : 80 * ctx.M ≤ ctx.k)
    (hk81 : ctx.k ≤ 81 * ctx.M) (d : Nat) :
    let sL := ctx.m_rep * ctx.R; let logK := Real.log (ctx.k : ℝ)
    let band := fun x : GridVec ctx.t (5 * ctx.m) =>
      Nat.floor (((ctx.m : ℝ) * logK - Real.log ((ctx.nx x).card : ℝ)) / ((ctx.M : ℝ) * logK))
    let tailSet := fun (x : GridVec ctx.t (5 * ctx.m)) (d' : Nat) =>
      Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
        2 * (d' + 1) * ctx.M ≤ (ctx.matchFin x (ctx.sampleNx x rN)).card
    let cFac : ℝ := (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ)
    (∑ x ∈ (Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => (ctx.nx x).Nonempty).filter fun x => band x = d,
      unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
        ∑ rN ∈ tailSet x d, ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ))) ≤
      (ctx.m : ℝ) * ((1 / 16 : ℝ) ^ ctx.M * (1 / 2 : ℝ) ^ d) := by
  classical
  intro sL logK band tailSet cFac; let R_d := 2 * (d + 1) * ctx.M
  have hm_pos : 0 < ctx.m := ctx.hm
  have hsL_le_m : sL ≤ ctx.m := le_trans (Nat.mul_le_mul_left _ ctx.hRn') ctx.hrep_le
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  have hRd_pos : 1 ≤ R_d := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos d)) ctx.hM1
  have hk2 : 2 ≤ ctx.k := by omega
  have hlogK_pos : 0 < logK := Real.log_pos (by exact_mod_cast (by omega : 1 < ctx.k))
  have hcFac_pos : 0 < cFac := by positivity
  let S_ne := Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => (ctx.nx x).Nonempty
  have hterm_b : ∀ x ∈ S_ne.filter fun x => band x = d,
      unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
        ∑ rN ∈ tailSet x d, ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ)) ≤
      (ctx.m : ℝ) * (unifDist x * ((ctx.k : ℝ) ^ ((d + 1) * ctx.M) / (ctx.k : ℝ) ^ ctx.m) *
        ((ctx.T.filter fun x' => R_d ≤ matchCountOn ctx.I x x').card : ℝ)) := fun x hx => by
    have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hbd := (Finset.mem_filter.mp hx).2
    have hnx_pos : (0 : ℝ) < ((ctx.nx x).card : ℝ) := by exact_mod_cast hne.card_pos
    have hk_bd : (ctx.k : ℝ) ^ ctx.m / (ctx.k : ℝ) ^ ((d + 1) * ctx.M) ≤ ((ctx.nx x).card : ℝ) := by
      have hlt : ((ctx.m : ℝ) * logK - Real.log ((ctx.nx x).card : ℝ)) / ((ctx.M : ℝ) * logK) < (d : ℝ) + 1 :=
        hbd ▸ Nat.lt_floor_add_one _
      rw [div_lt_iff₀ (mul_pos (by exact_mod_cast ctx.hM1) hlogK_pos)] at hlt
      have hk_pos : (0 : ℝ) < (ctx.k : ℝ) := by exact_mod_cast (by omega : 0 < ctx.k)
      exact ((Real.log_lt_log_iff (by positivity) hnx_pos).mp (by
        rw [Real.log_div (pow_ne_zero _ hk_pos.ne') (pow_ne_zero _ hk_pos.ne'), Real.log_pow, Real.log_pow]
        push_cast; linarith)).le
    have hsum_rN : ((sL : ℝ) / (ctx.m : ℝ)) * ∑ rN ∈ tailSet x d, ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ) ≤
        (ctx.m : ℝ) * ((Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
          R_d ≤ matchCountOn ctx.I x (ctx.sampleNx x rN)).card : ℝ) := by
      have hcK : ∀ rN, ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ) * ((sL : ℝ) / (ctx.m : ℝ)) ≤
          (ctx.m : ℝ) := fun _ =>
        calc _ ≤ (ctx.m : ℝ) * ((sL : ℝ) / (ctx.m : ℝ)) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)) (by positivity)
          _ = (sL : ℝ) := mul_div_cancel₀ _ (by exact_mod_cast hm_pos.ne')
          _ ≤ (ctx.m : ℝ) := by exact_mod_cast hsL_le_m
      have htail_eq : tailSet x d = Finset.univ.filter fun rN => R_d ≤ matchCountOn ctx.I x (ctx.sampleNx x rN) := by
        ext rN; simp only [tailSet, R_d, Finset.mem_filter, Finset.mem_univ, true_and, ctx.matchCountOn_orderEmb]; rfl
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _rN ∈ tailSet x d, (ctx.m : ℝ) :=
            Finset.sum_le_sum fun rN _ => by rw [mul_comm]; exact hcK rN
        _ = (ctx.m : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, htail_eq]
    have hfib_rN : ((Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
          R_d ≤ matchCountOn ctx.I x (ctx.sampleNx x rN)).card : ℝ) * cFac⁻¹ ≤
        ((ctx.T.filter fun x' => R_d ≤ matchCountOn ctx.I x x').card : ℝ) * ((ctx.nx x).card : ℝ)⁻¹ := by
      have hpart_r : (Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
            R_d ≤ matchCountOn ctx.I x (ctx.sampleNx x rN)).card =
          ∑ x' ∈ ctx.nx x, if R_d ≤ matchCountOn ctx.I x x' then (Finset.univ.filter
            fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) => ctx.sampleNx x rN = x').card else 0 := by
        rw [Finset.card_filter, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ctx.nx x)
          (g := ctx.sampleNx x) (fun rN _ => (ctx.sampleNx_mem x rN).2 hne)]
        refine Finset.sum_congr rfl fun x' _ => ?_
        by_cases hR' : R_d ≤ matchCountOn ctx.I x x'
        · simp only [hR', ↓reduceIte, Finset.card_eq_sum_ones]
          exact Finset.sum_congr rfl fun rN hrN => by rw [(Finset.mem_filter.mp hrN).2]; simp [hR']
        · simp only [hR', ↓reduceIte]
          exact Finset.sum_eq_zero fun rN hrN => by rw [(Finset.mem_filter.mp hrN).2]; simp [hR']
      have hc_div : ∀ x' ∈ ctx.nx x, ((Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
            ctx.sampleNx x rN = x').card : ℝ) ≤ cFac / ((ctx.nx x).card : ℝ) := fun x' hx' => by
        simp only [ctx.sampleNx_fiber_card x x', hne, hx', ↓reduceIte]
        have hdvd := Nat.dvd_factorial hne.card_pos (ctx.hT_card ▸ Finset.card_le_card Finset.inter_subset_right)
        dsimp only [cFac]; rw [Fintype.card_fin, Nat.cast_div hdvd (by exact_mod_cast hne.card_pos.ne')]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, hpart_r, Nat.cast_sum, Finset.sum_div]
      calc _ ≤ ∑ x' ∈ ctx.nx x, (if R_d ≤ matchCountOn ctx.I x x' then (1 : ℝ) else 0) / ((ctx.nx x).card : ℝ) :=
            Finset.sum_le_sum fun x' hx' => by
              by_cases hR' : R_d ≤ matchCountOn ctx.I x x'
              · simp only [hR', ↓reduceIte]; rw [div_le_div_iff₀ hcFac_pos hnx_pos]
                linarith [(le_div_iff₀ hnx_pos).mp (hc_div x' hx')]
              · simp [hR']
        _ ≤ ∑ x' ∈ ctx.T, (if R_d ≤ matchCountOn ctx.I x x' then (1 : ℝ) else 0) / ((ctx.nx x).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity
        _ = _ := by
            rw [← Finset.sum_div, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul, mul_one]
    have hinv_nx : ((ctx.nx x).card : ℝ)⁻¹ ≤ (ctx.k : ℝ) ^ ((d + 1) * ctx.M) / (ctx.k : ℝ) ^ ctx.m := by
      have hle := inv_anti₀ (by positivity : 0 < (ctx.k : ℝ) ^ ctx.m / (ctx.k : ℝ) ^ ((d + 1) * ctx.M)) hk_bd
      rwa [inv_div] at hle
    have hunif_nn : 0 ≤ unifDist x := (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).nonneg x
    have hmul_sum : unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
          ∑ rN ∈ tailSet x d, ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ)) ≤
        unifDist x * (ctx.m : ℝ) * (((Finset.univ.filter fun rN : Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
          R_d ≤ matchCountOn ctx.I x (ctx.sampleNx x rN)).card : ℝ) * cFac⁻¹) :=
      calc _ = (unifDist x * cFac⁻¹) * (((sL : ℝ) / (ctx.m : ℝ)) * _) := by ring
        _ ≤ (unifDist x * cFac⁻¹) * _ :=
            mul_le_mul_of_nonneg_left hsum_rN (mul_nonneg hunif_nn (inv_nonneg.mpr hcFac_pos.le))
        _ = _ := by ring
    have hu_m_nn : 0 ≤ unifDist x * (ctx.m : ℝ) := mul_nonneg hunif_nn (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hfib_rN hu_m_nn
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_nx
      (Nat.cast_nonneg (ctx.T.filter fun x' => R_d ≤ matchCountOn ctx.I x x').card)) hu_m_nn
    linarith [hmul_sum, h1, h2]
  have hsum_B : (∑ x ∈ S_ne.filter fun x => band x = d,
        unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
          ∑ rN ∈ tailSet x d, ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ))) ≤
      (ctx.m : ℝ) * (((ctx.k : ℝ) ^ ((d + 1) * ctx.M) / (ctx.k : ℝ) ^ ctx.m) *
        ∑ x ∈ S_ne.filter fun x => band x = d,
          unifDist x * ((ctx.T.filter fun x' => R_d ≤ matchCountOn ctx.I x x').card : ℝ)) :=
    (Finset.sum_le_sum hterm_b).trans_eq
      (by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
  have hswap_T : (∑ x ∈ S_ne.filter fun x => band x = d,
        unifDist x * ((ctx.T.filter fun x' => R_d ≤ matchCountOn ctx.I x x').card : ℝ)) ≤
      (ctx.k : ℝ) ^ ctx.m * ((Nat.choose ctx.m R_d : ℝ) / (ctx.t : ℝ) ^ R_d) := by
    have h1 : (∑ x ∈ S_ne.filter fun x => band x = d,
          unifDist x * ((ctx.T.filter fun x' => R_d ≤ matchCountOn ctx.I x x').card : ℝ)) ≤
        ∑ x : GridVec ctx.t (5 * ctx.m), unifDist x *
          ∑ x' ∈ ctx.T, if R_d ≤ matchCountOn ctx.I x x' then (1 : ℝ) else 0 := by
      simp_rw [fun x => show unifDist x * ((ctx.T.filter fun x' => R_d ≤ matchCountOn ctx.I x x').card : ℝ) =
        unifDist x * ∑ x' ∈ ctx.T, if R_d ≤ matchCountOn ctx.I x x' then (1 : ℝ) else 0 by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
        mul_nonneg ((isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).nonneg x)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    refine h1.trans ?_; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hper_x' : ∀ x' ∈ ctx.T, (∑ x : GridVec ctx.t (5 * ctx.m),
          unifDist x * (if R_d ≤ matchCountOn ctx.I x x' then (1 : ℝ) else 0)) ≤
        (Nat.choose ctx.m R_d : ℝ) / (ctx.t : ℝ) ^ R_d := fun x' _ => by
      unfold unifDist; rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      by_cases hRm : R_d ≤ ctx.m
      · have ht_pow : (ctx.t : ℝ) ^ (5 * ctx.m) = (ctx.t : ℝ) ^ R_d * (ctx.t : ℝ) ^ (5 * ctx.m - R_d) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_trans hRm (by omega))]
        rw [one_div]
        calc ((ctx.t : ℝ) ^ (5 * ctx.m))⁻¹ *
              ((Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => R_d ≤ matchCountOn ctx.I x x').card : ℝ)
            ≤ ((ctx.t : ℝ) ^ (5 * ctx.m))⁻¹ *
                ((Nat.choose ctx.m R_d * ctx.t ^ (5 * ctx.m - R_d) : Nat) : ℝ) :=
              mul_le_mul_of_nonneg_left
                (by exact_mod_cast card_ballI_match_le ctx.I ctx.hI x' (R := R_d))
                (inv_nonneg.mpr (by positivity))
          _ = (Nat.choose ctx.m R_d : ℝ) / (ctx.t : ℝ) ^ R_d := by
              push_cast; rw [ht_pow]
              field_simp [(pow_ne_zero _ (by exact_mod_cast ht_pos.ne') : (ctx.t : ℝ) ^ (5 * ctx.m - R_d) ≠ 0),
                (by positivity : (ctx.t : ℝ) ^ R_d ≠ 0)]
      · have hz : (Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => R_d ≤ matchCountOn ctx.I x x').card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _
          have hleI : matchCountOn ctx.I x x' ≤ ctx.I.card := Finset.card_filter_le _ _; have := ctx.hI; omega
        rw [hz, Nat.cast_zero, mul_zero]; positivity
    exact (Finset.sum_le_sum hper_x').trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, ctx.hT_card, Nat.cast_pow])
  have hpow16 : (ctx.k : ℝ) ^ ((d + 1) * ctx.M) * ((Nat.choose ctx.m R_d : ℝ) / (ctx.t : ℝ) ^ R_d) ≤
      (1 / 16 : ℝ) ^ ctx.M * (1 / 2 : ℝ) ^ d := by
    have hm_t : 20 * (ctx.m : ℝ) ≤ (ctx.t : ℝ) := by exact_mod_cast ctx.ht
    have hRd_ge : 2 * (ctx.M : ℝ) ≤ (R_d : ℝ) := by
      dsimp only [R_d]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d, show (0 : ℝ) ≤ (ctx.M : ℝ) by positivity]
    have hfrac : 3 * (ctx.m : ℝ) / ((R_d : ℝ) * (ctx.t : ℝ)) ≤ 3 / (40 * (ctx.M : ℝ)) := by
      rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hRd_pos ht_pos) (by positivity)]; nlinarith
    have hM_ne : (ctx.M : ℝ) ≠ 0 := by exact_mod_cast (by have := ctx.hM1; omega : ctx.M ≠ 0)
    have h1600 : (1600 * 1448 : ℝ) ≤ 1600 * (ctx.M : ℝ) := by
      have : (1448 : ℝ) ≤ (ctx.M : ℝ) := by exact_mod_cast hM1448
      linarith
    have hbase_le : (ctx.k : ℝ) * (3 * (ctx.m : ℝ) / ((R_d : ℝ) * (ctx.t : ℝ))) ^ 2 ≤ (1 / 16 : ℝ) :=
      calc _ ≤ (81 * (ctx.M : ℝ)) * (3 / (40 * (ctx.M : ℝ))) ^ 2 :=
            mul_le_mul (by exact_mod_cast hk81) (pow_le_pow_left₀ (by positivity) hfrac 2)
              (by positivity) (by positivity)
        _ = 729 / (1600 * (ctx.M : ℝ)) := by field_simp [hM_ne]; ring
        _ ≤ 729 / (1600 * 1448) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1600
        _ ≤ 1 / 16 := by norm_num
    have hpow_rw : (ctx.k : ℝ) ^ ((d + 1) * ctx.M) * ((3 * (ctx.m : ℝ) / (R_d : ℝ)) ^ R_d / (ctx.t : ℝ) ^ R_d) =
        ((ctx.k : ℝ) * (3 * (ctx.m : ℝ) / ((R_d : ℝ) * (ctx.t : ℝ))) ^ 2) ^ ((d + 1) * ctx.M) := by
      dsimp only [R_d]; rw [show 2 * (d + 1) * ctx.M = 2 * ((d + 1) * ctx.M) by ring, pow_mul, pow_mul, mul_pow]
      rw [show (3 * (ctx.m : ℝ) / ((↑(2 * ((d + 1) * ctx.M)) : ℝ) * (ctx.t : ℝ))) =
          (3 * (ctx.m : ℝ) / (↑(2 * ((d + 1) * ctx.M)) : ℝ)) / (ctx.t : ℝ) by ring,
        div_pow, pow_mul, ← div_pow, ← mul_pow]
      ring
    have h16_pow : (1 / 16 : ℝ) ^ ((d + 1) * ctx.M) ≤ (1 / 16 : ℝ) ^ ctx.M * (1 / 2 : ℝ) ^ d := by
      rw [add_mul, one_mul, pow_add, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) ctx.M)
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
        calc d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * ctx.M := Nat.mul_le_mul_left d ctx.hM1)).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2) d)
    calc _ ≤ (ctx.k : ℝ) ^ ((d + 1) * ctx.M) * ((3 * (ctx.m : ℝ) / (R_d : ℝ)) ^ R_d / (ctx.t : ℝ) ^ R_d) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (choose_le_three_div_pow hRd_pos)
            (by positivity)) (by positivity)
      _ = ((ctx.k : ℝ) * (3 * (ctx.m : ℝ) / ((R_d : ℝ) * (ctx.t : ℝ))) ^ 2) ^ ((d + 1) * ctx.M) := hpow_rw
      _ ≤ (1 / 16 : ℝ) ^ ((d + 1) * ctx.M) := pow_le_pow_left₀ (by positivity) hbase_le _
      _ ≤ _ := h16_pow
  refine hsum_B.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc _ ≤ ((ctx.k : ℝ) ^ ((d + 1) * ctx.M) / (ctx.k : ℝ) ^ ctx.m) *
          ((ctx.k : ℝ) ^ ctx.m * ((Nat.choose ctx.m R_d : ℝ) / (ctx.t : ℝ) ^ R_d)) :=
        mul_le_mul_of_nonneg_left hswap_T (by positivity)
    _ = (ctx.k : ℝ) ^ ((d + 1) * ctx.M) * ((Nat.choose ctx.m R_d : ℝ) / (ctx.t : ℝ) ^ R_d) := by
        field_simp [(pow_ne_zero _ (by exact_mod_cast (by omega : ctx.k ≠ 0)) : (ctx.k : ℝ) ^ ctx.m ≠ 0)]
    _ ≤ _ := hpow16

/-- Repaired `[ST13-E1]` expected match bound `E[|Z|] ≤ 41` (`1448 ≤ M`, `80M ≤ k ≤ 81M`). -/
theorem EmbedCtx.exp_Z_le_41 {ctx : EmbedCtx} (hM1448 : 1448 ≤ ctx.M) (hk80 : 80 * ctx.M ≤ ctx.k)
    (hk81 : ctx.k ≤ 81 * ctx.M) (hL_ub : ctx.m_rep * ctx.R * ctx.M ≤ 10 * ctx.m)
    (hM_log : 100 * Real.log (5 * (ctx.m : ℝ)) ≤ (ctx.M : ℝ))
    (hiso1 : probEvent (unifProbDist (GridVec ctx.t (5 * ctx.m))) (fun x => (ctx.nx x).card = 0) ≤
      (5 : ℝ) ^ (-(ctx.M : ℝ)))
    (hiso2 : ((ctx.m : ℝ) - (ctx.M : ℝ)) * Real.logb 2 (ctx.k : ℝ) -
        ((5 * ctx.m : Nat) : ℝ) * Real.logb 2 (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) ≤
      expect (unifProbDist (GridVec ctx.t (5 * ctx.m))) fun x => logZero (ctx.nx x).card) :
    expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s =>
      ((ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1)).card : ℝ)) ≤ 41 := by
  classical
  let sL := ctx.m_rep * ctx.R; let emb := ctx.I.orderEmbOfFin ctx.hI
  let S_ne := Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => (ctx.nx x).Nonempty
  let logK := Real.log (ctx.k : ℝ)
  let band : GridVec ctx.t (5 * ctx.m) → Nat := fun x =>
    Nat.floor (((ctx.m : ℝ) * logK - Real.log ((ctx.nx x).card : ℝ)) / ((ctx.M : ℝ) * logK))
  let tailSet : GridVec ctx.t (5 * ctx.m) → Nat → Finset (Fin (Nat.factorial (ctx.k ^ ctx.m))) :=
    fun x d => Finset.univ.filter fun rN => 2 * (d + 1) * ctx.M ≤ (ctx.matchFin x (ctx.sampleNx x rN)).card
  have hm_pos : 0 < ctx.m := ctx.hm
  have hsL_le_m : sL ≤ ctx.m := le_trans (Nat.mul_le_mul_left _ ctx.hRn') ctx.hrep_le
  have hk2 : 2 ≤ ctx.k := by omega
  have hlogK_pos : 0 < logK := Real.log_pos (by exact_mod_cast hk2)
  have hm_5pow : (ctx.m : ℝ) * 1000 ≤ (5 : ℝ) ^ ctx.M := by
    have hlog_pow : Real.log ((5 * (ctx.m : ℝ)) ^ 100) ≤ (ctx.M : ℝ) := by rw [Real.log_pow]; push_cast; exact hM_log
    have hexp_5 : Real.exp (ctx.M : ℝ) ≤ (5 : ℝ) ^ ctx.M := by
      rw [show (ctx.M : ℝ) = (ctx.M : Nat) * (1 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) ctx.M
    have h1m : (1 : ℝ) ≤ (ctx.m : ℝ) := by exact_mod_cast hm_pos
    have h5 : (5 : ℝ) ≤ 5 * (ctx.m : ℝ) := by linarith
    have h1000 : (ctx.m : ℝ) * 1000 ≤ (5 * (ctx.m : ℝ)) ^ 100 :=
      calc (ctx.m : ℝ) * 1000 ≤ (5 * (ctx.m : ℝ)) * (5 * (ctx.m : ℝ)) ^ 5 :=
            mul_le_mul (by linarith) (le_trans (by norm_num : (1000 : ℝ) ≤ 5 ^ 5)
              (pow_le_pow_left₀ (by norm_num) h5 5)) (by positivity) (by positivity)
        _ = (5 * (ctx.m : ℝ)) ^ 6 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    exact h1000.trans (((Real.log_le_iff_le_exp (by positivity)).mp hlog_pow).trans hexp_5)
  have hsplit_Z : ∀ s : MatchSimSeed ctx ctx.R,
      ((ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1)).card : ℝ) =
        ((ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1) \ s.1.1).card : ℝ) +
        ((ctx.matchFin s.2.1 (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1).card : ℝ) := fun s => by
    have hinter : ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1 =
        ctx.matchFin s.2.1 (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1 := by
      ext j; simp only [Finset.mem_inter, EmbedCtx.matchFin, Finset.mem_filter, Finset.mem_univ, true_and]
      have hL : j ∈ s.1.1 → ctx.matchSimY ctx.R s (emb j) = s.2.1 (emb j) := fun hjL => by
        have hjmem : emb j ∈ ctx.matchGridSet s.1.1 := Finset.mem_image_of_mem _ hjL
        simp only [EmbedCtx.matchSimY, hjmem, ↓reduceIte]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans (hL h2), h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans (hL h2).symm, h2⟩⟩
    rw [← hinter, ← Nat.cast_add, Finset.card_sdiff_add_card_inter]
  have hband_le : ∀ x ∈ S_ne, band x ≤ ctx.m := fun x hx => by
    have hne := (Finset.mem_filter.mp hx).2
    have hlog_nn : 0 ≤ Real.log ((ctx.nx x).card : ℝ) := Real.log_nonneg (by exact_mod_cast hne.card_pos)
    have hden_pos : 0 < (ctx.M : ℝ) * logK := mul_pos (by exact_mod_cast ctx.hM1) hlogK_pos
    have hM1r : (1 : ℝ) ≤ (ctx.M : ℝ) := by exact_mod_cast ctx.hM1
    exact Nat.floor_le_of_le (by
      rw [div_le_iff₀ hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left hlogK_pos.le (mul_nonneg (Nat.cast_nonneg ctx.m) (sub_nonneg.mpr hM1r))])
  have hS_ne_band_sum : (∑ x ∈ S_ne, unifDist x * (band x : ℝ)) ≤ 1 + 1 / 1000 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_rw : ∀ u : ℝ, Real.logb 2 u * Real.log 2 = Real.log u := fun u => div_mul_cancel₀ _ hlog2_pos.ne'
    have hiso_ln := mul_le_mul_of_nonneg_right hiso2 hlog2_pos.le
    rw [sub_mul, mul_assoc, div_mul_eq_mul_div, mul_assoc (a := ((5 * ctx.m : Nat) : ℝ)), hlogb_rw] at hiso_ln
    have hexp_split : (expect (unifProbDist (GridVec ctx.t (5 * ctx.m))) fun x => logZero (ctx.nx x).card) *
          Real.log 2 ≤ ∑ x ∈ S_ne, unifDist x * Real.log ((ctx.nx x).card : ℝ) := by
      unfold expect unifProbDist; dsimp only
      calc _ = (∑ x : GridVec ctx.t (5 * ctx.m), unifDist x * logZero (ctx.nx x).card) * Real.log 2 := by
            unfold unifDist; simp_rw [one_div]
        _ = ∑ x : GridVec ctx.t (5 * ctx.m), unifDist x * (logZero (ctx.nx x).card * Real.log 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ x : GridVec ctx.t (5 * ctx.m), unifDist x *
              (if (ctx.nx x).Nonempty then Real.log ((ctx.nx x).card : ℝ) else 0) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
              by_cases hne : (ctx.nx x).Nonempty
              · simp only [hne, ↓reduceIte, logZero, hne.card_pos.ne']; exact (hlogb_rw _).le
              · have hc0 : (ctx.nx x).card = 0 := Finset.not_nonempty_iff_eq_empty.mp hne ▸ Finset.card_empty
                simp only [hne, ↓reduceIte, logZero, hc0]; linarith)
              ((isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).nonneg x)
        _ = _ := by simp only [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
    have hgap_sum : (∑ x ∈ S_ne, unifDist x * ((ctx.m : ℝ) * logK - Real.log ((ctx.nx x).card : ℝ))) ≤
        (ctx.M : ℝ) * logK + ((5 * ctx.m : Nat) : ℝ) * logK / (5 : ℝ) ^ (ctx.M : ℝ) := by
      have hsub_le : (∑ x ∈ S_ne, unifDist x * ((ctx.m : ℝ) * logK)) ≤ (ctx.m : ℝ) * logK := by
        have htot_m : (ctx.m : ℝ) * logK = ∑ x : GridVec ctx.t (5 * ctx.m), unifDist x * ((ctx.m : ℝ) * logK) := by
          rw [← Finset.sum_mul, (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).sum_eq_one, one_mul]
        conv_rhs => rw [htot_m]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg ((isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hlogK_pos.le)
      rw [show (∑ x ∈ S_ne, unifDist x * ((ctx.m : ℝ) * logK - Real.log ((ctx.nx x).card : ℝ))) =
          (∑ x ∈ S_ne, unifDist x * ((ctx.m : ℝ) * logK)) - ∑ x ∈ S_ne, unifDist x * Real.log ((ctx.nx x).card : ℝ) by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
      dsimp only [logK] at *; linarith
    have hden_pos : 0 < (ctx.M : ℝ) * logK := mul_pos (by exact_mod_cast ctx.hM1) hlogK_pos
    have hfl_le : ∀ x ∈ S_ne, unifDist x * (band x : ℝ) ≤
        unifDist x * (((ctx.m : ℝ) * logK - Real.log ((ctx.nx x).card : ℝ)) / ((ctx.M : ℝ) * logK)) := fun x hx => by
      have hne := (Finset.mem_filter.mp hx).2
      have hlog_le : Real.log ((ctx.nx x).card : ℝ) ≤ (ctx.m : ℝ) * logK :=
        (Real.log_le_log (by exact_mod_cast hne.card_pos) (by exact_mod_cast
          (ctx.hT_card ▸ Finset.card_le_card Finset.inter_subset_right : (ctx.nx x).card ≤ ctx.k ^ ctx.m))).trans_eq
          (Real.log_pow _ _)
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg (sub_nonneg.mpr hlog_le) hden_pos.le))
        ((isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).nonneg x)
    have hsum_fl : (∑ x ∈ S_ne, unifDist x * (band x : ℝ)) ≤
        1 + ((5 * ctx.m : Nat) : ℝ) / ((ctx.M : ℝ) * (5 : ℝ) ^ (ctx.M : ℝ)) :=
      calc _ ≤ ∑ x ∈ S_ne,
              unifDist x * (((ctx.m : ℝ) * logK - Real.log ((ctx.nx x).card : ℝ)) / ((ctx.M : ℝ) * logK)) :=
            Finset.sum_le_sum hfl_le
        _ = (∑ x ∈ S_ne, unifDist x * ((ctx.m : ℝ) * logK - Real.log ((ctx.nx x).card : ℝ))) /
              ((ctx.M : ℝ) * logK) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((ctx.M : ℝ) * logK + ((5 * ctx.m : Nat) : ℝ) * logK / (5 : ℝ) ^ (ctx.M : ℝ)) / ((ctx.M : ℝ) * logK) :=
            div_le_div_of_nonneg_right hgap_sum hden_pos.le
        _ = _ := by field_simp [(by exact_mod_cast (by omega : ctx.M ≠ 0) : (ctx.M : ℝ) ≠ 0), hlogK_pos.ne']
    have htail_s : ((5 * ctx.m : Nat) : ℝ) / ((ctx.M : ℝ) * (5 : ℝ) ^ (ctx.M : ℝ)) ≤ 1 / 1000 := by
      rw [← Real.rpow_natCast 5 ctx.M] at hm_5pow
      have h5m : ((5 * ctx.m : Nat) : ℝ) ≤ (5 : ℝ) ^ (ctx.M : ℝ) / 200 := by push_cast; linarith
      rw [div_le_iff₀ (mul_pos (by exact_mod_cast (by omega : 0 < ctx.M)) (Real.rpow_pos_of_pos (by norm_num) _))]
      have hMr : (1448 : ℝ) ≤ (ctx.M : ℝ) := by exact_mod_cast hM1448
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (ctx.M : ℝ)]
    linarith
  let cFac : ℝ := (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ)
  have hcFac_pos : 0 < cFac := by positivity
  let fX : GridVec ctx.t (5 * ctx.m) → ℝ := fun x =>
    ((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ * ∑ rN, ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ)
  have hXr_eq : ((sL : ℝ) / (ctx.m : ℝ)) *
      expect (unifProbDist (GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))))
        (fun xr => ((ctx.matchFin xr.1 (ctx.sampleNx xr.1 xr.2)).card : ℝ)) =
      ∑ x : GridVec ctx.t (5 * ctx.m), unifDist x * fX x := by
    unfold expect unifProbDist; dsimp only; rw [← Finset.mul_sum, Fintype.sum_prod_type]
    rw [show (Fintype.card (GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ)⁻¹ =
      ((Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ)⁻¹) * cFac⁻¹ by rw [Fintype.card_prod, Nat.cast_mul, mul_inv],
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by unfold unifDist; simp only [fX]; ring
  have hsum_all_x : (∑ x : GridVec ctx.t (5 * ctx.m), unifDist x * fX x) ≤ 40 + 3 / 50 := by
    have hpt_x : ∀ x : GridVec ctx.t (5 * ctx.m), unifDist x * fX x ≤
        (if (ctx.nx x).card = 0 then unifDist x * (ctx.m : ℝ)
        else unifDist x * (20 * ((band x : ℝ) + 1)) + unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
          ∑ rN ∈ tailSet x (band x), ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ))) := fun x => by
      have hunif_nn : 0 ≤ unifDist x := (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).nonneg x
      by_cases h0 : (ctx.nx x).card = 0
      · simp only [h0, ↓reduceIte]; dsimp only [fX]; refine mul_le_mul_of_nonneg_left ?_ hunif_nn
        have hsum_rN : (∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
              ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ)) ≤ cFac * (ctx.m : ℝ) :=
          calc _ ≤ ∑ _rN : Fin (Nat.factorial (ctx.k ^ ctx.m)), (ctx.m : ℝ) :=
                Finset.sum_le_sum fun rN _ => by
                  exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
            _ = cFac * (ctx.m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc _ ≤ ((sL : ℝ) / (ctx.m : ℝ)) * (cFac⁻¹ * (cFac * (ctx.m : ℝ))) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_rN (inv_nonneg.mpr hcFac_pos.le)) (by positivity)
          _ ≤ 1 * (ctx.m : ℝ) := by
              rw [show cFac⁻¹ * (cFac * (ctx.m : ℝ)) = (ctx.m : ℝ) by field_simp [hcFac_pos.ne']]
              exact mul_le_mul_of_nonneg_right
                ((div_le_one (by exact_mod_cast hm_pos)).mpr (by exact_mod_cast hsL_le_m)) (Nat.cast_nonneg _)
          _ = _ := one_mul _
      · simp only [h0, ↓reduceIte]; dsimp only [fX]
        have hsplit_rN : (∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
              ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ)) ≤
            cFac * (2 * ((band x : ℝ) + 1) * (ctx.M : ℝ)) +
              ∑ rN ∈ tailSet x (band x), ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ) :=
          calc _ ≤ ∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
                  ((2 * ((band x : ℝ) + 1) * (ctx.M : ℝ)) +
                    if 2 * (band x + 1) * ctx.M ≤ (ctx.matchFin x (ctx.sampleNx x rN)).card
                    then ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ) else 0) :=
                Finset.sum_le_sum fun rN _ => by
                  by_cases hlt : 2 * (band x + 1) * ctx.M ≤ (ctx.matchFin x (ctx.sampleNx x rN)).card
                  · simp only [hlt, ↓reduceIte]
                    linarith [show (0 : ℝ) ≤ 2 * ((band x : ℝ) + 1) * (ctx.M : ℝ) by positivity]
                  · simp only [hlt, ↓reduceIte, add_zero]
                    exact_mod_cast (by omega :
                      (ctx.matchFin x (ctx.sampleNx x rN)).card ≤ 2 * (band x + 1) * ctx.M)
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have h20 : ((sL : ℝ) / (ctx.m : ℝ)) * (2 * ((band x : ℝ) + 1) * (ctx.M : ℝ)) ≤ 20 * ((band x : ℝ) + 1) :=
          calc _ = 2 * ((band x : ℝ) + 1) * ((sL : ℝ) * (ctx.M : ℝ) / (ctx.m : ℝ)) := by ring
            _ ≤ 2 * ((band x : ℝ) + 1) * 10 := mul_le_mul_of_nonneg_left
                ((div_le_iff₀ (by exact_mod_cast hm_pos)).mpr (by exact_mod_cast hL_ub)) (by positivity)
            _ = _ := by ring
        have hstep1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit_rN (inv_nonneg.mpr hcFac_pos.le))
          (mul_nonneg hunif_nn (by positivity : 0 ≤ (sL : ℝ) / (ctx.m : ℝ)))
        have hcancel : unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
            (cFac * (2 * ((band x : ℝ) + 1) * (ctx.M : ℝ)))) =
            unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * (2 * ((band x : ℝ) + 1) * (ctx.M : ℝ))) :=
          by field_simp [hcFac_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_left h20 hunif_nn, hcancel]
    have h_p1 : (∑ x : GridVec ctx.t (5 * ctx.m), if (ctx.nx x).card = 0 then unifDist x * (ctx.m : ℝ) else 0) ≤
        1 / 1000 := by
      have hPe : (∑ x : GridVec ctx.t (5 * ctx.m), if (ctx.nx x).card = 0 then unifDist x else 0) =
          probEvent (unifProbDist (GridVec ctx.t (5 * ctx.m))) (fun x => (ctx.nx x).card = 0) := by
        rw [probEvent_eq_expect_ite]; unfold expect unifProbDist unifDist; dsimp only
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      calc _ = (ctx.m : ℝ) * ∑ x : GridVec ctx.t (5 * ctx.m), if (ctx.nx x).card = 0 then unifDist x else 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        _ ≤ (ctx.m : ℝ) * (5 : ℝ) ^ (-(ctx.M : ℝ)) := mul_le_mul_of_nonneg_left (hPe ▸ hiso1) (Nat.cast_nonneg _)
        _ ≤ _ := by
            rw [← Real.rpow_natCast 5 ctx.M] at hm_5pow
            rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
              div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]; linarith
    have h_p2 : (∑ x ∈ S_ne, unifDist x * (20 * ((band x : ℝ) + 1))) ≤ 40 + 1 / 50 := by
      have hsum1 : (∑ x ∈ S_ne, unifDist x) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).nonneg _).trans_eq
          (isDist_unifDist (α := GridVec ctx.t (5 * ctx.m))).sum_eq_one
      have hrew : (∑ x ∈ S_ne, unifDist x * (20 * ((band x : ℝ) + 1))) =
          20 * (∑ x ∈ S_ne, unifDist x * (band x : ℝ)) + 20 * ∑ x ∈ S_ne, unifDist x := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith [hS_ne_band_sum, hsum1, hrew]
    have h_p3 : (∑ x ∈ S_ne, unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
          ∑ rN ∈ tailSet x (band x), ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ))) ≤ 1 / 1000 := by
      let g : GridVec ctx.t (5 * ctx.m) → ℝ := fun x => unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
        ∑ rN ∈ tailSet x (band x), ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ))
      have hsum_d : (∑ d ∈ Finset.range (ctx.m + 1),
            (ctx.m : ℝ) * ((1 / 16 : ℝ) ^ ctx.M * (1 / 2 : ℝ) ^ d)) ≤ 1 / 1000 := by
        have hgeom : (∑ d ∈ Finset.range (ctx.m + 1), (1 / 2 : ℝ) ^ d) ≤ 2 := by
          have hs : ∀ N : Nat, ∑ d ∈ Finset.range N, (1 / 2 : ℝ) ^ d = 2 - 2 * (1 / 2 : ℝ) ^ N := fun N => by
            induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
          rw [hs]; linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (ctx.m + 1) by positivity]
        have hm16 : (ctx.m : ℝ) * (1 / 16 : ℝ) ^ ctx.M ≤ 1 / 2000 := by
          have h2_16 : 2 * (5 : ℝ) ^ ctx.M ≤ (16 : ℝ) ^ ctx.M :=
            calc _ ≤ (2 : ℝ) ^ ctx.M * (5 : ℝ) ^ ctx.M := mul_le_mul_of_nonneg_right (by
                  exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1)
                    (Nat.pow_le_pow_right (by decide) ctx.hM1)) (by positivity)
              _ = (10 : ℝ) ^ ctx.M := by rw [← mul_pow]; norm_num
              _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 16) ctx.M
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ ctx.M)]
          linarith [hm_5pow, h2_16]
        calc _ = ((ctx.m : ℝ) * (1 / 16 : ℝ) ^ ctx.M) * ∑ d ∈ Finset.range (ctx.m + 1), (1 / 2 : ℝ) ^ d := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (1 / 2000 : ℝ) * 2 := mul_le_mul hm16 hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = _ := by norm_num
      change (∑ x ∈ S_ne, g x) ≤ 1 / 1000
      rw [← Finset.sum_fiberwise_of_maps_to (g := band)
        (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (hband_le x hx)))]
      exact (Finset.sum_le_sum fun d _ => (Finset.sum_le_sum fun x hx => le_of_eq (by
        have hbd : band x = d := (Finset.mem_filter.mp hx).2
        dsimp only [g]; rw [hbd])).trans (ctx.exp_Z_band_tail hM1448 hk80 hk81 d)).trans hsum_d
    have hsplit_all := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt_x x
    have hrest_eq : (∑ x : GridVec ctx.t (5 * ctx.m), if (ctx.nx x).card = 0 then (0 : ℝ) else
          unifDist x * (20 * ((band x : ℝ) + 1)) + unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
            ∑ rN ∈ tailSet x (band x), ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ))) =
        (∑ x ∈ S_ne, unifDist x * (20 * ((band x : ℝ) + 1))) + ∑ x ∈ S_ne, unifDist x *
          (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
            ∑ rN ∈ tailSet x (band x), ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ)) := by
      rw [← Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [S_ne, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.nonempty_iff_ne_empty, Finset.card_ne_zero]
    have hsplit_ite : ∀ x : GridVec ctx.t (5 * ctx.m),
        (if (ctx.nx x).card = 0 then unifDist x * (ctx.m : ℝ)
        else unifDist x * (20 * ((band x : ℝ) + 1)) + unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
          ∑ rN ∈ tailSet x (band x), ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ))) =
        (if (ctx.nx x).card = 0 then unifDist x * (ctx.m : ℝ) else 0) +
        (if (ctx.nx x).card = 0 then (0 : ℝ)
        else unifDist x * (20 * ((band x : ℝ) + 1)) + unifDist x * (((sL : ℝ) / (ctx.m : ℝ)) * cFac⁻¹ *
          ∑ rN ∈ tailSet x (band x), ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ))) :=
      fun x => by split_ifs <;> ring
    simp_rw [hsplit_ite, Finset.sum_add_distrib] at hsplit_all
    linarith [hsplit_all, h_p1, h_p2, h_p3, hrest_eq]
  have hadd_ex : expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s =>
      ((ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1)).card : ℝ)) =
      expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s =>
        ((ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1) \ s.1.1).card : ℝ)) +
      expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s =>
        ((ctx.matchFin s.2.1 (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1).card : ℝ)) := by
    unfold expect; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by dsimp only; rw [hsplit_Z s, mul_add]
  linarith [hadd_ex, ctx.exp_Z_diff_le, ctx.exp_Z_inter_eq, hXr_eq, hsum_all_x]

end EmbeddingAndEntropies

end PNP.ST13ExistsEqualRoundElimCore
