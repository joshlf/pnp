/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CCK10AugmentedIndexInfoCostCore

/-!
# Multi-Instance Augmented Index Direct Sum & Private-Coin Lemma A.1 Repair (`CCK10`, §3 & App. A)

This module formalizes Section 3 and Appendix A of Amit Chakrabarti, Graham Cormode, Ranganath
Kondapally, and Andrew McGregor, *"Information Cost Tradeoffs for Augmented Index and Streaming
Language Recognition"*, *FOCS 2010* (`https://doi.org/10.1109/focs.2010.44`), *SICOMP 2013*
(`https://doi.org/10.1137/100816481`), `https://arxiv.org/abs/1004.3304v1`:

1. **Private-Coin Counterexample & Repaired `Lemma A.1` (`Section 1`):**
   - Exhibits an explicit 2-bit private-coin protocol (`lemmaA1CounterexampleProto`,
     `lem_a_1_private_coin_counterexample`) where `I(T : Y | X, R) = 1 ≠ 0 = I(B : Y | X, R)`,
     proving that CCK10 Lemma A.1 fails as stated whenever Alice uses private randomness.
   - Proves the repaired Lemma A.1 (`lem_a_1_alice_det` & `lem_a_1_pub_alice_det`): whenever
     Alice's step function is independent of private randomness (`AliceDeterministic`),
     `I(T : Y | X, R) = I(B : Y | X, R)` holds unconditionally for every input distribution.
2. **`MULTI-AI_{m,n}` Streaming-Order Protocol, `Theorem 3.2`, & `Theorem 3.1` (`Section 2`):**
   - Defines `multiAIFn`, `MultiAIPrivProto m n p s`, `MultiAIPubProto m n p s`, and the
     lossless coin-lifting bridge `MultiAIPrivProto.toPub` preserving `(p, s, ε)`.
   - Defines `icostMulti` (`I(M_m : K, C | X, R)`), proves `icostMulti Q ξ ≤ p * s`, constructs
     the Alice-deterministic direct-sum family `directSumProto Q j`, and proves `Theorem 3.2`
     (`thm_3_2_direct_sum`: `∃ j₀, m * icostBPub (directSumProto Q j₀) μ₀ ≤ icostMulti Q μ₀^⊗m`)
     via repaired `Lemma A.1` and prefix-entropy telescoping.
   - Combines `Theorem 3.2` with `CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_pub_worstCase`
     to prove `Theorem 3.1` (`thm_3_1_multi_ai_lb`: every `[p, s, 1 / (log₂ n)²]`-protocol for
     `MULTI-AI_{m,n}` with `1 ≤ m` and `n ≥ 2 ^ 9600` satisfies `p * s ≥ c * min m n` for an
     explicit positive constant `c = 1 / 4800`).
-/

set_option autoImplicit false

namespace PNP.CCK10MultiAIDirectSumCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.CCK10AugmentedIndexInfoCostCore

private theorem ite_tt {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [eq_true h, ↓reduceIte]
private theorem ite_ff {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [eq_false h, ↓reduceIte]

/-! ## Section 1: Private-Coin Counterexample & Repaired `Lemma A.1` -/

section LemmaA1Repair

/-- Bob's transcript bit indices in a `TwoPartyPrivProto`. -/
abbrev BobBitIdx {X Y Out : Type} (P : TwoPartyPrivProto X Y Out) : Type :=
  {t : Fin P.C // P.owner t = true}

/-- Projection of a full transcript `t : Fin P.C → Bool` onto Bob's bits. -/
def projBobBits {X Y Out : Type} (P : TwoPartyPrivProto X Y Out)
    (t : Fin P.C → Bool) : BobBitIdx P → Bool :=
  fun i => t i.1

/-- Joint distribution `((T, Y), X)` under `P` and input law `ξ`, used for `I(T : Y | X)`. -/
noncomputable def protoJointTYX {X Y Out : Type} [Fintype X] [Fintype Y]
    (P : TwoPartyPrivProto X Y Out) (ξ : ProbDist (X × Y)) :
    ProbDist (((Fin P.C → Bool) × Y) × X) :=
  let Jfull := jointProbDist ξ (fun xy => P.transcriptDist xy.1 xy.2)
  { p := fun tyx => Jfull.p ((tyx.2, tyx.1.2), tyx.1.1)
    nonneg := fun _ => Jfull.nonneg _
    sum_one := by
      let e : (((Fin P.C → Bool) × Y) × X) ≃ ((X × Y) × (Fin P.C → Bool)) :=
        { toFun := fun tyx => ((tyx.2, tyx.1.2), tyx.1.1)
          invFun := fun xyt => ((xyt.2, xyt.1.2), xyt.1.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [Fintype.sum_equiv e (fun tyx => Jfull.p ((tyx.2, tyx.1.2), tyx.1.1))
        Jfull.p (fun _ => rfl)]
      exact Jfull.sum_one }

/-- Joint distribution `((B, Y), X)` under `P` and input law `ξ`, used for `I(B : Y | X)`. -/
noncomputable def protoJointBYXP {X Y Out : Type} [Fintype X] [Fintype Y]
    (P : TwoPartyPrivProto X Y Out) (ξ : ProbDist (X × Y)) :
    ProbDist (((BobBitIdx P → Bool) × Y) × X) := by
  classical
  exact mapProbDist (fun t : ((Fin P.C → Bool) × Y) × X => ((projBobBits P t.1.1, t.1.2), t.2))
    (protoJointTYX P ξ)

private theorem protoJointBYXP_p {X Y Out : Type} [Fintype X] [Fintype Y]
    (P : TwoPartyPrivProto X Y Out) (ξ : ProbDist (X × Y))
    (b : BobBitIdx P → Bool) (y : Y) (x : X) :
    (protoJointBYXP P ξ).p ((b, y), x) =
      ξ.p (x, y) * ∑ t : Fin P.C → Bool,
        if projBobBits P t = b then (P.transcriptDist x y).p t else 0 := by
  classical
  unfold protoJointBYXP mapProbDist protoJointTYX jointProbDist; dsimp only
  rw [Fintype.sum_prod_type]; dsimp only
  have hx' : ∀ x' : X, (∑ ty : (Fin P.C → Bool) × Y,
      if ((projBobBits P ty.1, ty.2), x') = ((b, y), x) then
        ξ.p (x', ty.2) * (P.transcriptDist x' ty.2).p ty.1 else 0) =
      if x' = x then ξ.p (x, y) * ∑ t : Fin P.C → Bool,
        if projBobBits P t = b then (P.transcriptDist x y).p t else 0 else 0 := fun x' => by
    by_cases hxx : x' = x
    · subst hxx; simp only [↓reduceIte]; rw [Fintype.sum_prod_type]; dsimp only
      have hcomm : (∑ t : Fin P.C → Bool, ∑ y' : Y,
          if ((projBobBits P t, y'), x') = ((b, y), x') then
            ξ.p (x', y') * (P.transcriptDist x' y').p t else 0) =
          ∑ t : Fin P.C → Bool, if projBobBits P t = b then
            ξ.p (x', y) * (P.transcriptDist x' y).p t else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hbb : projBobBits P t = b
        · have hy' : ∀ y' : Y, (if ((projBobBits P t, y'), x') = ((b, y), x') then
              ξ.p (x', y') * (P.transcriptDist x' y').p t else 0) =
              if y' = y then ξ.p (x', y) * (P.transcriptDist x' y).p t else 0 := fun y' => by
            by_cases hyy : y' = y
            · subst hyy; simp [hbb]
            · have hne : ((projBobBits P t, y'), x') ≠ ((b, y), x') := fun h =>
                hyy (congrArg Prod.snd (congrArg Prod.fst h))
              simp [hyy, hne]
          simp_rw [hy', Finset.sum_ite_eq', Finset.mem_univ]; simp [hbb]
        · have hne : ∀ y' : Y, ((projBobBits P t, y'), x') ≠ ((b, y), x') := fun y' h =>
            hbb (congrArg Prod.fst (congrArg Prod.fst h))
          simp [hbb, hne]
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    · have hne : ∀ ty : (Fin P.C → Bool) × Y, ((projBobBits P ty.1, ty.2), x') ≠ ((b, y), x) :=
        fun ty h => hxx (congrArg Prod.snd h)
      simp [hxx, hne]
  rw [Finset.sum_comm]
  simp_rw [hx', Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Explicit 2-bit private-coin counterexample to CCK10 Lemma A.1: Alice sends a private coin
`R_A ~ Unif(Bool)` and Bob responds `R_A ⊕ Y`. -/
noncomputable def lemmaA1CounterexampleProto : TwoPartyPrivProto Unit Bool Bool where
  C := 2
  PrivCoinA := Bool
  PrivCoinB := Unit
  coinA := unifProbDist Bool
  coinB := diracProbDist ()
  owner t := if t.1 = 0 then false else true
  stepA _ _ rA _ := rA
  stepB t y _ pre := if ht : 0 < t.1 then xor y (pre ⟨0, ht⟩) else false
  out t := xor (t ⟨0, by decide⟩) (t ⟨1, by decide⟩)

private theorem lemmaA1C_pos0 : 0 < lemmaA1CounterexampleProto.C := by
  dsimp [lemmaA1CounterexampleProto]; decide

private theorem lemmaA1C_pos1 : 1 < lemmaA1CounterexampleProto.C := by
  dsimp [lemmaA1CounterexampleProto]; decide

private theorem fintype_sum_eq {α : Type} (i₁ i₂ : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α i₁) f = @Finset.sum α ℝ _ (@Finset.univ α i₂) f := by
  have : i₁ = i₂ := Subsingleton.elim _ _
  subst this; rfl

private theorem toDinur_coinDist_zero_p {X Y Out : Type} (P : TwoPartyPrivProto X Y Out)
    (r : P.PrivCoinA) : (P.toDinur.coinDist 0).p r = P.coinA.p r := by
  have h : ∀ i : Fin 2, ∀ hi : i.1 = 0,
      (P.toDinur.coinDist i).p (cast (by simp [TwoPartyPrivProto.toDinur, hi]) r) = P.coinA.p r := by
    intro i hi
    cases i using Fin.cases with
    | zero => rfl
    | succ _ => simp at hi
  exact h 0 rfl

private theorem toDinur_coinDist_one_p {X Y Out : Type} (P : TwoPartyPrivProto X Y Out)
    (r : P.PrivCoinB) : (P.toDinur.coinDist 1).p r = P.coinB.p r := by
  have h : ∀ i : Fin 2, ∀ hi : i.1 = 1,
      (P.toDinur.coinDist i).p (cast (by simp [TwoPartyPrivProto.toDinur, hi]) r) = P.coinB.p r := by
    intro i hi
    cases i using Fin.cases with
    | zero => simp at hi
    | succ _ => rfl
  exact h 1 rfl

private theorem sum_lemA1_coin0 (f : Bool → ℝ) :
    ∑ r ∈ @Finset.univ (lemmaA1CounterexampleProto.toDinur.PrivCoin 0)
      (lemmaA1CounterexampleProto.toDinur.privCoinFintype 0), f r = ∑ r : Bool, f r :=
  fintype_sum_eq _ Bool.fintype f

private theorem sum_lemA1_coin1 (f : Unit → ℝ) :
    ∑ r ∈ @Finset.univ (lemmaA1CounterexampleProto.toDinur.PrivCoin 1)
      (lemmaA1CounterexampleProto.toDinur.privCoinFintype 1), f r = f () :=
  (fintype_sum_eq _ PUnit.fintype f).trans (Fintype.sum_unique f)

/-- Exact transcript distribution of `lemmaA1CounterexampleProto`: bit `0` is a fair private coin
and bit `1` equals `y ⊕ bit 0`. -/
theorem lemmaA1CounterexampleProto_transcriptDist (y : Bool)
    (t : Fin lemmaA1CounterexampleProto.C → Bool) :
    (lemmaA1CounterexampleProto.transcriptDist () y).p t =
      if t ⟨1, lemmaA1C_pos1⟩ = xor y (t ⟨0, lemmaA1C_pos0⟩) then (1 / 2 : ℝ) else 0 := by
  let tD : Fin lemmaA1CounterexampleProto.toDinur.C → Bool := t
  have hrect := privCoinProtocol_rect lemmaA1CounterexampleProto.toDinur (pairInputs () y) tD
  change (lemmaA1CounterexampleProto.transcriptDist () y).p t =
      ∏ i : Fin 2, lemmaA1CounterexampleProto.toDinur.partyProb i (pairInputs () y i) tD at hrect
  rw [hrect, Fin.prod_univ_two]
  have hp0 : lemmaA1CounterexampleProto.toDinur.partyProb 0 (pairInputs () y 0) tD =
      (1 / 2 : ℝ) := by
    classical
    unfold PrivCoinProtocol.partyProb probEvent
    have hc0 : ∀ r : Bool,
        (lemmaA1CounterexampleProto.toDinur.coinDist 0).p r = (1 / 2 : ℝ) := fun r => by
      rw [toDinur_coinDist_zero_p lemmaA1CounterexampleProto r]
      simp [lemmaA1CounterexampleProto, unifProbDist, Fintype.card_bool]
    have hag : ∀ r : Bool,
        lemmaA1CounterexampleProto.toDinur.agrees 0 (pairInputs () y 0) r tD ↔
          t ⟨0, lemmaA1C_pos0⟩ = r := by
      intro r
      constructor
      · intro h
        have h0 := h ⟨0, lemmaA1C_pos0⟩ (by simp [TwoPartyPrivProto.toDinur, lemmaA1CounterexampleProto])
        simpa [TwoPartyPrivProto.toDinur, lemmaA1CounterexampleProto, pairInputs, tD] using h0
      · intro hr s hs
        have hs0 : s = ⟨0, lemmaA1C_pos0⟩ := by
          fin_cases s
          · rfl
          · simp [TwoPartyPrivProto.toDinur, lemmaA1CounterexampleProto] at hs
        subst hs0
        simpa [TwoPartyPrivProto.toDinur, lemmaA1CounterexampleProto, pairInputs, tD] using hr
    rw [sum_lemA1_coin0 (fun r =>
      if lemmaA1CounterexampleProto.toDinur.agrees 0 (pairInputs () y 0) r tD then
        (lemmaA1CounterexampleProto.toDinur.coinDist 0).p r else 0),
      Fintype.sum_bool]
    simp only [hag, hc0]
    cases t ⟨0, lemmaA1C_pos0⟩ <;> norm_num
  have hp1 : lemmaA1CounterexampleProto.toDinur.partyProb 1 (pairInputs () y 1) tD =
      if t ⟨1, lemmaA1C_pos1⟩ = xor y (t ⟨0, lemmaA1C_pos0⟩) then (1 : ℝ) else 0 := by
    classical
    unfold PrivCoinProtocol.partyProb probEvent
    have hc1 : ∀ r : Unit,
        (lemmaA1CounterexampleProto.toDinur.coinDist 1).p r = (1 : ℝ) := fun r => by
      rw [toDinur_coinDist_one_p lemmaA1CounterexampleProto r]
      simp [lemmaA1CounterexampleProto, diracProbDist]
    have hag : ∀ r : Unit,
        lemmaA1CounterexampleProto.toDinur.agrees 1 (pairInputs () y 1) r tD ↔
          t ⟨1, lemmaA1C_pos1⟩ = xor y (t ⟨0, lemmaA1C_pos0⟩) := by
      intro _
      constructor
      · intro h
        have h1 := h ⟨1, lemmaA1C_pos1⟩ (by simp [TwoPartyPrivProto.toDinur, lemmaA1CounterexampleProto])
        simpa [TwoPartyPrivProto.toDinur, lemmaA1CounterexampleProto, pairInputs, tD] using h1
      · intro heq s hs
        have hs1 : s = ⟨1, lemmaA1C_pos1⟩ := by
          fin_cases s
          · simp [TwoPartyPrivProto.toDinur, lemmaA1CounterexampleProto] at hs
          · rfl
        subst hs1
        simpa [TwoPartyPrivProto.toDinur, lemmaA1CounterexampleProto, pairInputs, tD] using heq
    rw [sum_lemA1_coin1 (fun r =>
      if lemmaA1CounterexampleProto.toDinur.agrees 1 (pairInputs () y 1) r tD then
        (lemmaA1CounterexampleProto.toDinur.coinDist 1).p r else 0),
      hc1 ()]
    simp only [hag]
  rw [hp0, hp1]
  split_ifs <;> ring

private def finTwoPairEquiv : (Fin lemmaA1CounterexampleProto.C → Bool) ≃ Bool × Bool where
  toFun t := (t ⟨0, lemmaA1C_pos0⟩, t ⟨1, lemmaA1C_pos1⟩)
  invFun p i := if i.1 = 0 then p.1 else p.2
  left_inv t := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

private def bobOneEquiv : (BobBitIdx lemmaA1CounterexampleProto → Bool) ≃ Bool where
  toFun b := b ⟨⟨1, lemmaA1C_pos1⟩, by simp [lemmaA1CounterexampleProto]⟩
  invFun c _ := c
  left_inv b := by
    funext ⟨i, hi⟩
    fin_cases i
    · simp [lemmaA1CounterexampleProto] at hi
    · rfl
  right_inv _ := rfl

/-- **Refutation of Unqualified `CCK10 Lemma A.1` (`lem_a_1_private_coin_counterexample`):**
Under `lemmaA1CounterexampleProto` and `ξ = Unif({()} × Bool)`, `I(T : Y | X) = 1` whereas
`I(B : Y | X) = 0`, refuting `I(T : Y | X, R) = I(B : Y | X, R)` in the presence of private
coins on Alice's side. -/
theorem lem_a_1_private_coin_counterexample :
    let ξ : ProbDist (Unit × Bool) := prodProbDist (diracProbDist ()) (unifProbDist Bool)
    condMutualInfo2 (protoJointTYX lemmaA1CounterexampleProto ξ) = 1 ∧
      condMutualInfo2 (protoJointBYXP lemmaA1CounterexampleProto ξ) = 0 ∧
      condMutualInfo2 (protoJointTYX lemmaA1CounterexampleProto ξ) ≠
        condMutualInfo2 (protoJointBYXP lemmaA1CounterexampleProto ξ) := by
  intro ξ
  have hξ : ∀ y : Bool, ξ.p ((), y) = (1 / 2 : ℝ) := fun y => by
    simp [ξ, prodProbDist, diracProbDist, unifProbDist, Fintype.card_bool]
  have hcard4 : (Finset.univ : Finset (Fin lemmaA1CounterexampleProto.C → Bool)).card = 4 := by
    rw [Finset.card_univ, Fintype.card_congr finTwoPairEquiv]
    decide
  have hTYX : condMutualInfo2 (protoJointTYX lemmaA1CounterexampleProto ξ) = 1 := by
    unfold condMutualInfo2
    have hsnd : (sndMarginal (protoJointTYX lemmaA1CounterexampleProto ξ)).p () = 1 := by
      unfold sndMarginal protoJointTYX jointProbDist
      dsimp only
      rw [Fintype.sum_prod_type]
      have hcomm : ∀ t : Fin lemmaA1CounterexampleProto.C → Bool,
          ∑ y : Bool, ξ.p ((), y) * (lemmaA1CounterexampleProto.transcriptDist () y).p t =
            (1 / 4 : ℝ) := fun t => by
        rw [Fintype.sum_bool, hξ true, hξ false,
          lemmaA1CounterexampleProto_transcriptDist true t,
          lemmaA1CounterexampleProto_transcriptDist false t]
        rcases Bool.dichotomy (t ⟨0, lemmaA1C_pos0⟩) with h0 | h0 <;>
          rcases Bool.dichotomy (t ⟨1, lemmaA1C_pos1⟩) with h1 | h1 <;>
          simp [h0, h1] <;> norm_num
      simp_rw [hcomm]
      rw [Finset.sum_const, nsmul_eq_mul, hcard4]
      norm_num
    rw [Fintype.sum_unique, PUnit.default_eq_unit, hsnd, one_mul,
      mutualInfo2_eq_entropy2_sub_condEntropy2]
    have hH_fst : entropy2 (fstMarginal (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ())) =
        2 := by
      have hm : ∀ t : Fin lemmaA1CounterexampleProto.C → Bool,
          (fstMarginal (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ())).p t =
            (1 / 4 : ℝ) := fun t => by
        unfold fstMarginal
        have hcf : ∀ y : Bool,
            (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ()).p (t, y) =
              (protoJointTYX lemmaA1CounterexampleProto ξ).p ((t, y), ()) := fun y => by
          rw [condFst_p_of_pos _ (by rw [hsnd]; norm_num : (0 : ℝ) < _), hsnd, div_one]
        simp_rw [hcf]
        unfold protoJointTYX jointProbDist; dsimp only
        rw [Fintype.sum_bool, hξ true, hξ false,
          lemmaA1CounterexampleProto_transcriptDist true t,
          lemmaA1CounterexampleProto_transcriptDist false t]
        rcases Bool.dichotomy (t ⟨0, lemmaA1C_pos0⟩) with h0 | h0 <;>
          rcases Bool.dichotomy (t ⟨1, lemmaA1C_pos1⟩) with h1 | h1 <;>
          simp [h0, h1] <;> norm_num
      unfold entropy2
      simp_rw [hm]
      have hlog : Real.logb 2 (1 / 4 : ℝ) = -2 := by
        rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      rw [hlog, Finset.sum_const, nsmul_eq_mul, hcard4]
      norm_num
    have hH_cond : condEntropy2 (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ()) = 1 := by
      rw [condEntropy2_eq_expect, Fintype.sum_bool]
      have hs_b : ∀ b : Bool,
          (sndMarginal (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ())).p b =
            (1 / 2 : ℝ) := fun b => by
        unfold sndMarginal
        have hcf : ∀ t : Fin lemmaA1CounterexampleProto.C → Bool,
            (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ()).p (t, b) =
              (protoJointTYX lemmaA1CounterexampleProto ξ).p ((t, b), ()) := fun t => by
          rw [condFst_p_of_pos _ (by rw [hsnd]; norm_num : (0 : ℝ) < _), hsnd, div_one]
        simp_rw [hcf]
        unfold protoJointTYX jointProbDist; dsimp only
        rw [hξ b]
        simp_rw [lemmaA1CounterexampleProto_transcriptDist b, ← Finset.mul_sum]
        have hsum2 : (∑ t : Fin lemmaA1CounterexampleProto.C → Bool,
            if t ⟨1, lemmaA1C_pos1⟩ = xor b (t ⟨0, lemmaA1C_pos0⟩) then (1 / 2 : ℝ) else 0) =
            1 := by
          rw [← finTwoPairEquiv.symm.sum_comp, Fintype.sum_prod_type]
          dsimp only [finTwoPairEquiv, Equiv.coe_fn_symm_mk]
          rw [Fintype.sum_bool]
          cases b <;> simp <;> norm_num
        rw [hsum2, mul_one]
      have hfib_b : ∀ b : Bool,
          entropy2 (condFst (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ()) b) = 1 :=
        fun b => by
          have hb_pos : 0 < (sndMarginal (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ())).p b := by
            rw [hs_b b]; norm_num
          unfold entropy2
          have hcf2 : ∀ t : Fin lemmaA1CounterexampleProto.C → Bool,
              (condFst (condFst (protoJointTYX lemmaA1CounterexampleProto ξ) ()) b).p t =
                (1 / 2 : ℝ)⁻¹ * (protoJointTYX lemmaA1CounterexampleProto ξ).p ((t, b), ()) := fun t => by
            rw [condFst_p_of_pos _ hb_pos, condFst_p_of_pos _ (by rw [hsnd]; norm_num : (0 : ℝ) < _),
              hs_b b, hsnd, div_one, div_eq_inv_mul]
          simp_rw [hcf2]
          unfold protoJointTYX jointProbDist; dsimp only
          rw [← finTwoPairEquiv.symm.sum_comp, Fintype.sum_prod_type]
          dsimp only [finTwoPairEquiv, Equiv.coe_fn_symm_mk]
          simp only [hξ b, lemmaA1CounterexampleProto_transcriptDist b]
          have hlog12 : Real.logb 2 ((1 / 2 : ℝ)⁻¹ * (1 / 2 * (1 / 2))) = -1 := by
            rw [show (1 / 2 : ℝ)⁻¹ * (1 / 2 * (1 / 2)) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
              Real.logb_self_eq_one (by norm_num)]
          rw [Fintype.sum_bool]
          cases b <;> simp <;> norm_num [hlog12]
      rw [hs_b true, hs_b false, hfib_b true, hfib_b false]
      norm_num
    linarith
  have hBYX : condMutualInfo2 (protoJointBYXP lemmaA1CounterexampleProto ξ) = 0 := by
    classical
    unfold condMutualInfo2
    have hsnd : (sndMarginal (protoJointBYXP lemmaA1CounterexampleProto ξ)).p () = 1 := by
      have h1 := (sndMarginal (protoJointBYXP lemmaA1CounterexampleProto ξ)).sum_one
      rwa [Fintype.sum_unique, PUnit.default_eq_unit] at h1
    rw [Fintype.sum_unique, PUnit.default_eq_unit, hsnd, one_mul,
      mutualInfo2_eq_entropy2_sub_condEntropy2]
    have hby_sum : ∀ b : BobBitIdx lemmaA1CounterexampleProto → Bool, ∀ y : Bool,
        (protoJointBYXP lemmaA1CounterexampleProto ξ).p ((b, y), ()) = (1 / 4 : ℝ) := fun b y => by
      unfold protoJointBYXP mapProbDist protoJointTYX jointProbDist; dsimp only
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, PUnit.default_eq_unit]
      rw [Fintype.sum_prod_type]
      have ht_term : ∀ t : Fin lemmaA1CounterexampleProto.C → Bool, (∑ y' : Bool,
          if ((projBobBits lemmaA1CounterexampleProto t, y'), ()) = ((b, y), ()) then
            ξ.p ((), y') * (lemmaA1CounterexampleProto.transcriptDist () y').p t
          else 0) =
          if t ⟨1, lemmaA1C_pos1⟩ = bobOneEquiv b then
            (1 / 2 : ℝ) * (lemmaA1CounterexampleProto.transcriptDist () y).p t else 0 := fun t => by
        rw [Fintype.sum_bool]
        have hiff : projBobBits lemmaA1CounterexampleProto t = b ↔
            t ⟨1, lemmaA1C_pos1⟩ = bobOneEquiv b := by
          constructor
          · intro h
            exact congrFun h ⟨⟨1, lemmaA1C_pos1⟩, by simp [lemmaA1CounterexampleProto]⟩
          · intro h
            funext ⟨i, hi⟩
            fin_cases i
            · simp [lemmaA1CounterexampleProto] at hi
            · exact h
        by_cases h1 : t ⟨1, lemmaA1C_pos1⟩ = bobOneEquiv b
        · have hb' : projBobBits lemmaA1CounterexampleProto t = b := hiff.mpr h1
          cases y <;> simp [hb', hξ, h1]
        · have hb' : ¬ projBobBits lemmaA1CounterexampleProto t = b := fun hc => h1 (hiff.mp hc)
          simp [hb', h1]
      simp_rw [ht_term]
      rw [← finTwoPairEquiv.symm.sum_comp, Fintype.sum_prod_type]
      simp only [finTwoPairEquiv, Equiv.coe_fn_symm_mk]
      have hpair : ∀ x0 : Bool,
          (∑ x1 : Bool, if (if (1 : Nat) = 0 then x0 else x1) = bobOneEquiv b then
            (1 / 2 : ℝ) * (lemmaA1CounterexampleProto.transcriptDist () y).p
              (fun i => if i.1 = 0 then x0 else x1) else 0) =
            (1 / 2 : ℝ) * (lemmaA1CounterexampleProto.transcriptDist () y).p
              (fun i => if i.1 = 0 then x0 else bobOneEquiv b) := fun x0 => by
        rw [Fintype.sum_bool]
        cases bobOneEquiv b <;> simp
      simp_rw [hpair]
      rw [Fintype.sum_bool, lemmaA1CounterexampleProto_transcriptDist y,
        lemmaA1CounterexampleProto_transcriptDist y]
      cases y <;> cases bobOneEquiv b <;> norm_num
    have hH_fst : entropy2 (fstMarginal (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ())) =
        1 := by
      have hm : ∀ b : BobBitIdx lemmaA1CounterexampleProto → Bool,
          (fstMarginal (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ())).p b =
            (1 / 2 : ℝ) := fun b => by
        unfold fstMarginal
        have hcf : ∀ y : Bool,
            (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ()).p (b, y) =
              (protoJointBYXP lemmaA1CounterexampleProto ξ).p ((b, y), ()) := fun y => by
          rw [condFst_p_of_pos _ (by rw [hsnd]; norm_num : (0 : ℝ) < _), hsnd, div_one]
        simp_rw [hcf]
        rw [Fintype.sum_bool, hby_sum b true, hby_sum b false]
        norm_num
      unfold entropy2
      rw [← bobOneEquiv.symm.sum_comp, Fintype.sum_bool]
      simp_rw [hm]
      have hlog12 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
          Real.logb_self_eq_one (by norm_num)]
      rw [hlog12]
      norm_num
    have hH_cond : condEntropy2 (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ()) = 1 := by
      rw [condEntropy2_eq_expect, Fintype.sum_bool]
      have hs_b : ∀ y : Bool,
          (sndMarginal (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ())).p y =
            (1 / 2 : ℝ) := fun y => by
        unfold sndMarginal
        have hcf : ∀ b : BobBitIdx lemmaA1CounterexampleProto → Bool,
            (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ()).p (b, y) =
              (protoJointBYXP lemmaA1CounterexampleProto ξ).p ((b, y), ()) := fun b => by
          rw [condFst_p_of_pos _ (by rw [hsnd]; norm_num : (0 : ℝ) < _), hsnd, div_one]
        simp_rw [hcf]
        rw [← bobOneEquiv.symm.sum_comp, Fintype.sum_bool,
          hby_sum (bobOneEquiv.symm true) y, hby_sum (bobOneEquiv.symm false) y]
        norm_num
      have hfib_y : ∀ y : Bool,
          entropy2 (condFst (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ()) y) = 1 :=
        fun y => by
          have hy_pos : 0 < (sndMarginal (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ())).p y := by
            rw [hs_b y]; norm_num
          unfold entropy2
          rw [← bobOneEquiv.symm.sum_comp, Fintype.sum_bool]
          have hc : ∀ c : Bool,
              (condFst (condFst (protoJointBYXP lemmaA1CounterexampleProto ξ) ()) y).p
                (bobOneEquiv.symm c) = (1 / 2 : ℝ) := fun c => by
            rw [condFst_p_of_pos _ hy_pos, condFst_p_of_pos _ (by rw [hsnd]; norm_num : (0 : ℝ) < _),
              hs_b y, hsnd, div_one, hby_sum (bobOneEquiv.symm c) y]
            norm_num
          rw [hc true, hc false, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
            Real.logb_self_eq_one (by norm_num)]
          norm_num
      rw [hs_b true, hs_b false, hfib_y true, hfib_y false]
      norm_num
    linarith
  exact ⟨hTYX, hBYX, by rw [hTYX, hBYX]; norm_num⟩

/-- Alice's transition function in `P` does not depend on her private random coin `PrivCoinA`. -/
def AliceDeterministic {X Y Out : Type}
    (P : TwoPartyPrivProto X Y Out) : Prop :=
  ∀ r₁ r₂ t x pre, P.stepA t x r₁ pre = P.stepA t x r₂ pre

/-- Auxiliary recursive reconstruction of the full transcript from `(x, b)` when Alice is
deterministic. -/
noncomputable def reconstructTranscriptAux {X Y Out : Type} (P : TwoPartyPrivProto X Y Out)
    (x : X) (b : BobBitIdx P → Bool) : (i : Nat) → (hi : i < P.C) → Bool
  | i, hi =>
      let t : Fin P.C := ⟨i, hi⟩
      if hown : P.owner t = true then b ⟨t, hown⟩
      else P.stepA t x (Classical.arbitrary P.PrivCoinA)
        (fun s => reconstructTranscriptAux P x b s.1 (lt_trans s.2 hi))

/-- Full transcript reconstructed deterministically from `(x, b)` in an Alice-deterministic
protocol. -/
noncomputable def reconstructTranscript {X Y Out : Type} (P : TwoPartyPrivProto X Y Out)
    (x : X) (b : BobBitIdx P → Bool) : Fin P.C → Bool :=
  fun i => reconstructTranscriptAux P x b i.1 i.2

/-- Reconstructed transcript always projects back to `b` on Bob's indices. -/
theorem projBobBits_reconstructTranscript {X Y Out : Type}
    (P : TwoPartyPrivProto X Y Out) (x : X) (b : BobBitIdx P → Bool) :
    projBobBits P (reconstructTranscript P x b) = b := by
  funext ⟨i, hi⟩
  unfold projBobBits reconstructTranscript reconstructTranscriptAux
  simp [hi]

/-- Under `AliceDeterministic P`, any `t` differing from
`reconstructTranscript P x (projBobBits P t)` receives probability `0` under `P.transcriptDist x y`. -/
theorem transcriptDist_eq_zero_of_ne_reconstruct {X Y Out : Type}
    (P : TwoPartyPrivProto X Y Out) (hdet : AliceDeterministic P)
    (x : X) (y : Y) (t : Fin P.C → Bool)
    (hne : t ≠ reconstructTranscript P x (projBobBits P t)) :
    (P.transcriptDist x y).p t = 0 := by
  have hag_false : ∀ rA : P.PrivCoinA, ¬ P.toDinur.agrees 0 (pairInputs x y 0) rA t := by
    intro rA hag
    have hrec : ∀ (i : Nat) (hi : i < P.C),
        t ⟨i, hi⟩ = reconstructTranscriptAux P x (projBobBits P t) i hi := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        unfold reconstructTranscriptAux
        by_cases hown : P.owner ⟨i, hi⟩ = true
        · simp [hown, projBobBits]
        · simp only [hown]
          have hown0 : P.toDinur.owner ⟨i, hi⟩ = 0 := by
            simp [TwoPartyPrivProto.toDinur, hown]
          have hbit := hag ⟨i, hi⟩ hown0
          have hstep : P.toDinur.step ⟨i, hi⟩ (pairInputs x y 0) (hown0 ▸ rA)
              (fun j => t ⟨j.1, j.2.trans hi⟩) =
              P.stepA ⟨i, hi⟩ x (Classical.arbitrary P.PrivCoinA)
                (fun j => t ⟨j.1, j.2.trans hi⟩) := by
            dsimp only [TwoPartyPrivProto.toDinur, pairInputs]
            simp only [hown]
            exact hdet _ _ _ _ _
          have hpre : (fun j : Fin i => t ⟨j.1, j.2.trans hi⟩) =
              (fun j : Fin i => reconstructTranscriptAux P x (projBobBits P t) j.1
                (lt_trans j.2 hi)) := by
            funext j
            exact ih j.1 j.2 (lt_trans j.2 hi)
          have hbit' : t ⟨i, hi⟩ =
              P.stepA ⟨i, hi⟩ x (Classical.arbitrary P.PrivCoinA) (fun j => t ⟨j.1, j.2.trans hi⟩) :=
            hbit.trans hstep
          rw [hbit', hpre]
          simp only [Bool.false_eq_true, ↓reduceDIte]
    apply hne
    funext i
    exact hrec i.1 i.2
  have hrect := privCoinProtocol_rect P.toDinur (pairInputs x y) t
  change (P.transcriptDist x y).p t = ∏ i : Fin 2, P.toDinur.partyProb i (pairInputs x y i) t at hrect
  rw [hrect, Fin.prod_univ_two]
  have hp0 : P.toDinur.partyProb 0 (pairInputs x y 0) t = 0 := by
    classical
    unfold PrivCoinProtocol.partyProb probEvent
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [hag_false r]
  rw [hp0, zero_mul]

/-- **Repaired `CCK10 Lemma A.1` (`lem_a_1_alice_det`):**
Whenever Alice is deterministic given `(x, prefix)` (`AliceDeterministic P`), the full transcript
and Bob's portion carry the exact same mutual information about `Y` given `X`:
`I(T : Y | X) = I(B : Y | X)`. -/
theorem lem_a_1_alice_det {X Y Out : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (P : TwoPartyPrivProto X Y Out) (hdet : AliceDeterministic P) (ξ : ProbDist (X × Y)) :
    condMutualInfo2 (protoJointTYX P ξ) = condMutualInfo2 (protoJointBYXP P ξ) := by
  classical
  unfold condMutualInfo2
  have hsnd_T : ∀ x : X, (sndMarginal (protoJointTYX P ξ)).p x = (fstMarginal ξ).p x := fun x => by
    unfold sndMarginal protoJointTYX jointProbDist fstMarginal; dsimp only
    rw [Fintype.sum_prod_type]; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, (P.transcriptDist x y).sum_one, mul_one]
  have hsnd_B : ∀ x : X, (sndMarginal (protoJointBYXP P ξ)).p x = (fstMarginal ξ).p x := fun x => by
    unfold sndMarginal fstMarginal; dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [protoJointBYXP_p]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum1 : (∑ t : Fin P.C → Bool, ∑ b : BobBitIdx P → Bool,
        if projBobBits P t = b then (P.transcriptDist x y).p t else 0) = 1 := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ]
      simp only [↓reduceIte]
      exact (P.transcriptDist x y).sum_one
    rw [hsum1, mul_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsnd_T x, hsnd_B x]
  by_cases hx : 0 < (fstMarginal ξ).p x
  · have hxT : 0 < (sndMarginal (protoJointTYX P ξ)).p x := hsnd_T x ▸ hx
    have hxB : 0 < (sndMarginal (protoJointBYXP P ξ)).p x := hsnd_B x ▸ hx
    congr 1
    rw [← mutualInfo2_swap (condFst (protoJointTYX P ξ) x),
      ← mutualInfo2_swap (condFst (protoJointBYXP P ξ) x),
      mutualInfo2_eq_entropy2_sub_condEntropy2, mutualInfo2_eq_entropy2_sub_condEntropy2]
    -- Part 1: `Y` marginal given `X = x` agrees for `T` and `B`.
    have hY_eq : fstMarginal (swapProbDist (condFst (protoJointTYX P ξ) x)) =
        fstMarginal (swapProbDist (condFst (protoJointBYXP P ξ) x)) := by
      ext y
      unfold fstMarginal swapProbDist
      dsimp only
      have hL : (∑ t : Fin P.C → Bool, (condFst (protoJointTYX P ξ) x).p (t, y)) =
          ξ.p (x, y) / (fstMarginal ξ).p x := by
        simp_rw [condFst_p_of_pos _ hxT, hsnd_T x, ← Finset.sum_div]
        unfold protoJointTYX jointProbDist; dsimp only
        rw [← Finset.mul_sum, (P.transcriptDist x y).sum_one, mul_one]
      have hR : (∑ b : BobBitIdx P → Bool, (condFst (protoJointBYXP P ξ) x).p (b, y)) =
          ξ.p (x, y) / (fstMarginal ξ).p x := by
        simp_rw [condFst_p_of_pos _ hxB, hsnd_B x, ← Finset.sum_div, protoJointBYXP_p, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, (P.transcriptDist x y).sum_one, mul_one]
      rw [hL, hR]
    -- Part 2: `H₂(Y | T, X = x) = H₂(Y | B, X = x)` via `reconstructTranscript P x`.
    have hcond_eq : condEntropy2 (swapProbDist (condFst (protoJointTYX P ξ) x)) =
        condEntropy2 (swapProbDist (condFst (protoJointBYXP P ξ) x)) := by
      rw [condEntropy2_eq_expect, condEntropy2_eq_expect]
      -- Each `b`-fiber sums over `t` with `projBobBits P t = b`; only `reconstructTranscript P x b` survives.
      have hpart : ∀ (f : (Fin P.C → Bool) → ℝ),
          ∑ t : Fin P.C → Bool, f t =
            ∑ b : BobBitIdx P → Bool, ∑ t : Fin P.C → Bool,
              if projBobBits P t = b then f t else 0 := fun f => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => by simp
      rw [hpart]
      refine Finset.sum_congr rfl fun b _ => ?_
      let tStar := reconstructTranscript P x b
      have hsingle : ∀ t : Fin P.C → Bool,
          (if projBobBits P t = b then
            (sndMarginal (swapProbDist (condFst (protoJointTYX P ξ) x))).p t *
              entropy2 (condFst (swapProbDist (condFst (protoJointTYX P ξ) x)) t)
          else 0) =
          if t = tStar then
            (sndMarginal (swapProbDist (condFst (protoJointTYX P ξ) x))).p tStar *
              entropy2 (condFst (swapProbDist (condFst (protoJointTYX P ξ) x)) tStar)
          else 0 := fun t => by
        by_cases hb : projBobBits P t = b
        · by_cases ht : t = tStar
          · subst ht; simp [hb]
          · have hne : t ≠ reconstructTranscript P x (projBobBits P t) := by
              simpa [hb, tStar] using ht
            have hsnd0 : (sndMarginal (swapProbDist (condFst (protoJointTYX P ξ) x))).p t = 0 := by
              unfold sndMarginal swapProbDist; dsimp only
              refine Finset.sum_eq_zero fun y _ => ?_
              rw [condFst_p_of_pos _ hxT]
              unfold protoJointTYX jointProbDist; dsimp only
              rw [transcriptDist_eq_zero_of_ne_reconstruct P hdet x y t hne, mul_zero, zero_div]
            simp [hb, ht, hsnd0]
        · by_cases ht : t = tStar
          · subst ht
            exact absurd (projBobBits_reconstructTranscript P x b) hb
          · simp [hb, ht]
      simp_rw [hsingle]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      -- Show `tStar` and `b` have identical marginal probability and conditional `Y`-fiber.
      have hp_eq : ∀ y : Y,
          (condFst (protoJointTYX P ξ) x).p (tStar, y) =
            (condFst (protoJointBYXP P ξ) x).p (b, y) := fun y => by
        rw [condFst_p_of_pos _ hxT, condFst_p_of_pos _ hxB, hsnd_T x, hsnd_B x]
        congr 1
        unfold protoJointTYX jointProbDist; dsimp only
        rw [protoJointBYXP_p]
        congr 1
        have ht' : ∀ t : Fin P.C → Bool,
            (if projBobBits P t = b then (P.transcriptDist x y).p t else 0) =
              if t = tStar then (P.transcriptDist x y).p tStar else 0 := fun t => by
          by_cases hb : projBobBits P t = b
          · by_cases ht : t = tStar
            · subst ht; simp [hb]
            · have h0 := transcriptDist_eq_zero_of_ne_reconstruct P hdet x y t
                (fun h => ht (h.trans (congrArg (reconstructTranscript P x) hb)))
              simp [hb, ht, h0]
          · by_cases ht : t = tStar
            · subst ht; exact absurd (projBobBits_reconstructTranscript P x b) hb
            · simp [hb, ht]
        simp_rw [ht', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hsnd_tb : (sndMarginal (swapProbDist (condFst (protoJointTYX P ξ) x))).p tStar =
          (sndMarginal (swapProbDist (condFst (protoJointBYXP P ξ) x))).p b := by
        unfold sndMarginal swapProbDist; dsimp only
        refine Finset.sum_congr rfl fun y _ => hp_eq y
      rw [hsnd_tb]
      by_cases hb_pos : 0 < (sndMarginal (swapProbDist (condFst (protoJointBYXP P ξ) x))).p b
      · have ht_pos : 0 < (sndMarginal (swapProbDist (condFst (protoJointTYX P ξ) x))).p tStar :=
          hsnd_tb ▸ hb_pos
        congr 2
        ext y
        rw [condFst_p_of_pos _ ht_pos y, condFst_p_of_pos _ hb_pos y, hsnd_tb]
        dsimp only [swapProbDist]
        rw [hp_eq y]
      · have hb0 : (sndMarginal (swapProbDist (condFst (protoJointBYXP P ξ) x))).p b = 0 :=
          le_antisymm (not_lt.mp hb_pos) ((sndMarginal _).nonneg b)
        simp [hb0]
    rw [hY_eq, hcond_eq]
  · have hx0 : (fstMarginal ξ).p x = 0 := le_antisymm (not_lt.mp hx) ((fstMarginal ξ).nonneg x)
    simp [hx0]

/-- Public-coin repaired `Lemma A.1`: if every public-coin branch `P.priv r` is Alice-deterministic,
`∑ r, pubDist r * I(T : Y | X, R = r) = ∑ r, pubDist r * I(B : Y | X, R = r)`. -/
theorem lem_a_1_pub_alice_det {X Y Out : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (P : TwoPartyPubProto X Y Out) (hdet : ∀ r : P.PubCoin, AliceDeterministic (P.priv r))
    (ξ : ProbDist (X × Y)) :
    (∑ r : P.PubCoin, P.pubDist.p r * condMutualInfo2 (protoJointTYX (P.priv r) ξ)) =
      ∑ r : P.PubCoin, P.pubDist.p r * condMutualInfo2 (protoJointBYXP (P.priv r) ξ) :=
  Finset.sum_congr rfl fun r _ => by rw [lem_a_1_alice_det (P.priv r) (hdet r) ξ]

private theorem mapProbDist_pair_snd_p {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (f : β → γ) (hf : Function.Injective f)
    (J : ProbDist (α × β)) (a : α) :
    (∀ b : β, (mapProbDist (fun ab : α × β => (ab.1, f ab.2)) J).p (a, f b) = J.p (a, b)) ∧
    (∀ g : γ, (∀ b : β, f b ≠ g) →
      (mapProbDist (fun ab : α × β => (ab.1, f ab.2)) J).p (a, g) = 0) := by
  refine ⟨fun b => ?_, fun g hg => ?_⟩
  · unfold mapProbDist; dsimp only
    rw [Fintype.sum_prod_type]; dsimp only
    have hrow : ∀ a' : α, (∑ b' : β, if (a', f b') = (a, f b) then J.p (a', b') else 0) =
        if a' = a then J.p (a, b) else 0 := fun a' => by
      by_cases ha : a' = a
      · subst ha
        have hb : ∀ b' : β, (if (a', f b') = (a', f b) then J.p (a', b') else 0) =
            if b' = b then J.p (a', b) else 0 := fun b' => by
          by_cases hbb : b' = b
          · subst hbb; simp
          · have hfne : f b' ≠ f b := fun h => hbb (hf h)
            simp [hbb, hfne]
        simp_rw [hb, Finset.sum_ite_eq', Finset.mem_univ]
      · simp [ha]
    simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · unfold mapProbDist; dsimp only
    refine Finset.sum_eq_zero fun ab _ => ?_
    have hne : (ab.1, f ab.2) ≠ (a, g) := fun h => hg ab.2 (congrArg Prod.snd h)
    simp [hne]

private theorem fstMarginal_map_pair_snd {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (f : β → γ) (J : ProbDist (α × β)) :
    fstMarginal (mapProbDist (fun ab : α × β => (ab.1, f ab.2)) J) = fstMarginal J := by
  ext a
  unfold fstMarginal mapProbDist; dsimp only
  rw [Finset.sum_comm, Fintype.sum_prod_type]; dsimp only
  have hrow : ∀ a' : α, (∑ b : β, ∑ g : γ,
      if (a', f b) = (a, g) then J.p (a', b) else 0) =
      if a' = a then ∑ b : β, J.p (a, b) else 0 := fun a' => by
    by_cases ha : a' = a
    · subst ha
      have hb : ∀ b : β, (∑ g : γ, if (a', f b) = (a', g) then J.p (a', b) else 0) = J.p (a', b) :=
        fun b => by
          have hg : ∀ g : γ, (if (a', f b) = (a', g) then J.p (a', b) else 0) =
              if g = f b then J.p (a', b) else 0 := fun g => by
            by_cases hgg : g = f b
            · subst hgg; simp
            · have hne : (a', f b) ≠ (a', g) := fun h => hgg (congrArg Prod.snd h).symm
              simp [hgg, hne]
          simp_rw [hg, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hb]
      simp
    · simp [ha]
  simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem condEntropy2_map_snd_inj {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f : β → γ) (hf : Function.Injective f) (J : ProbDist (α × β)) :
    condEntropy2 (mapProbDist (fun ab : α × β => (ab.1, f ab.2)) J) = condEntropy2 J := by
  let J' := mapProbDist (fun ab : α × β => (ab.1, f ab.2)) J
  rw [condEntropy2_eq_expect, condEntropy2_eq_expect]
  have hfib : ∀ g : γ,
      (sndMarginal J').p g * entropy2 (condFst J' g) =
        ∑ b : β, if f b = g then (sndMarginal J).p b * entropy2 (condFst J b) else 0 := by
    intro g
    by_cases hg : ∃ b : β, f b = g
    · rcases hg with ⟨b, rfl⟩
      have hs : (sndMarginal J').p (f b) = (sndMarginal J).p b := by
        unfold sndMarginal
        refine Finset.sum_congr rfl fun a _ => (mapProbDist_pair_snd_p f hf J a).1 b
      have hterm : (sndMarginal J').p (f b) * entropy2 (condFst J' (f b)) =
          (sndMarginal J).p b * entropy2 (condFst J b) := by
        by_cases hb : 0 < (sndMarginal J).p b
        · have hb' : 0 < (sndMarginal J').p (f b) := hs ▸ hb
          rw [hs]
          congr 2
          ext a
          rw [condFst_p_of_pos _ hb', condFst_p_of_pos _ hb, hs,
            (mapProbDist_pair_snd_p f hf J a).1 b]
        · have hb0 : (sndMarginal J).p b = 0 := le_antisymm (not_lt.mp hb) ((sndMarginal J).nonneg b)
          rw [hs, hb0, zero_mul, zero_mul]
      rw [hterm]
      have hite : ∀ b' : β,
          (if f b' = f b then (sndMarginal J).p b' * entropy2 (condFst J b') else 0) =
            if b' = b then (sndMarginal J).p b * entropy2 (condFst J b) else 0 := fun b' => by
        by_cases hbb : b' = b
        · subst hbb; simp
        · have hne : f b' ≠ f b := fun h => hbb (hf h)
          simp [hbb, hne]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · push Not at hg
      have hs0 : (sndMarginal J').p g = 0 := by
        unfold sndMarginal
        exact Finset.sum_eq_zero fun a _ => (mapProbDist_pair_snd_p f hf J a).2 g hg
      rw [hs0, zero_mul]
      symm
      exact Finset.sum_eq_zero fun b _ => by split_ifs with h; exact absurd h (hg b); rfl
  dsimp only [J'] at hfib
  simp_rw [hfib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hrow : ∀ g : γ, (if f b = g then (sndMarginal J).p b * entropy2 (condFst J b) else 0) =
      if g = f b then (sndMarginal J).p b * entropy2 (condFst J b) else 0 := fun g => by
    by_cases h : g = f b
    · subst h; simp
    · have h' : f b ≠ g := Ne.symm h; simp [h, h']
  simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem mutualInfo2_map_inj {α β α' β' : Type} [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] [Nonempty α] [Nonempty α'] [Nonempty β] [Nonempty β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (e₁ : α → α') (he₁ : Function.Injective e₁) (e₂ : β → β') (he₂ : Function.Injective e₂)
    (J : ProbDist (α × β)) :
    mutualInfo2 (mapProbDist (fun ab : α × β => (e₁ ab.1, e₂ ab.2)) J) = mutualInfo2 J := by
  have hcomp : (fun ab : α × β => (e₁ ab.1, e₂ ab.2)) =
      (fun a'b : α' × β => (a'b.1, e₂ a'b.2)) ∘ (fun ab : α × β => (e₁ ab.1, ab.2)) := rfl
  rw [hcomp, ← mapProbDist_comp]
  let J1 := mapProbDist (fun ab : α × β => (e₁ ab.1, ab.2)) J
  have hstep2 : mutualInfo2 (mapProbDist (fun a'b : α' × β => (a'b.1, e₂ a'b.2)) J1) =
      mutualInfo2 J1 := by
    rw [mutualInfo2_eq_entropy2_sub_condEntropy2, mutualInfo2_eq_entropy2_sub_condEntropy2,
      fstMarginal_map_pair_snd e₂ J1, condEntropy2_map_snd_inj e₂ he₂ J1]
  rw [hstep2, ← mutualInfo2_swap J1, ← mutualInfo2_swap J]
  have hswap1 : swapProbDist J1 = mapProbDist (fun ba : β × α => (ba.1, e₁ ba.2)) (swapProbDist J) := by
    ext ⟨b, a'⟩
    unfold swapProbDist J1 mapProbDist; dsimp only
    have hsw : ∀ g : (α × β) → ℝ, ∑ x : α × β, g x = ∑ y : β × α, g (y.2, y.1) := fun g => by
      let e : (β × α) ≃ (α × β) :=
        { toFun := fun p => (p.2, p.1)
          invFun := fun p => (p.2, p.1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact (e.sum_comp g).symm
    rw [hsw]
    refine Finset.sum_congr rfl fun ⟨b', a⟩ _ => by
      by_cases h : (e₁ a, b') = (a', b)
      · have h1 : (b', e₁ a) = (b, a') := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        simp [h, h1]
      · have h1 : (b', e₁ a) ≠ (b, a') := fun heq =>
          h (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
        simp [h, h1]
  rw [hswap1, mutualInfo2_eq_entropy2_sub_condEntropy2, mutualInfo2_eq_entropy2_sub_condEntropy2,
    fstMarginal_map_pair_snd e₁ (swapProbDist J), condEntropy2_map_snd_inj e₁ he₁ (swapProbDist J)]

private theorem mutualInfo2_map_snd_inj {α β β' : Type} [Fintype α] [Fintype β] [Fintype β']
    [Nonempty α] [Nonempty β] [Nonempty β'] [DecidableEq α] [DecidableEq β] [DecidableEq β']
    (e₂ : β → β') (he₂ : Function.Injective e₂) (J : ProbDist (α × β)) :
    mutualInfo2 (mapProbDist (fun ab : α × β => (ab.1, e₂ ab.2)) J) = mutualInfo2 J :=
  mutualInfo2_map_inj id Function.injective_id e₂ he₂ J

end LemmaA1Repair

/-! ## Section 2: `MULTI-AI_{m,n}` Streaming-Order Protocol, `Theorem 3.2`, & `Theorem 3.1` -/

section MultiAIDirectSum

/-- `MULTI-AI_{m,n}(x, k, c) = ∨_{i < m} AI_n(x_i, k_i, c_i)`. -/
def multiAIFn {m n : Nat} (x : Fin m → Fin n → Bool) (k : Fin m → Fin n)
    (c : Fin m → Bool) : Bool :=
  decide (∃ i : Fin m, aiFn (x i) (k i) (c i) = true)

/-- When every coordinate `i ≠ j` satisfies `x_i[k_i] = c_i`, `MULTI-AI_{m,n}` collapses to
`AI_n(x_j, k_j, c_j)`. -/
theorem multiAIFn_eq_coord {m n : Nat} (j : Fin m)
    (x : Fin m → Fin n → Bool) (k : Fin m → Fin n) (c : Fin m → Bool)
    (heasy : ∀ i : Fin m, i ≠ j → x i (k i) = c i) :
    multiAIFn x k c = aiFn (x j) (k j) (c j) := by
  unfold multiAIFn
  cases h : aiFn (x j) (k j) (c j)
  · simp only [decide_eq_false_iff_not, not_exists]
    intro i hi
    by_cases hij : i = j
    · subst hij; simp_all
    · have hc := heasy i hij
      simp [aiFn, hc] at hi
  · exact decide_eq_true ⟨j, h⟩

/-- Public-coin `p`-round `s`-bit streaming-order protocol `Q` for `MULTI-AI_{m,n}`:
each round `r : Fin p` passes an `s`-bit state along
`A_0 → B_0 → A_1 → B_1 → ... → A_{m-1} → B_{m-1} → A_{m-1} → ... → A_0`,
after which `A_0` outputs a Boolean decision. -/
structure MultiAIPubProto (m n p s : Nat) : Type 1 where
  -- Shared public randomness space.
  Coin : Type
  -- Fintype witness for `Coin`.
  [coinFintype : Fintype Coin]
  -- Nonemptiness witness for `Coin`.
  [coinNe : Nonempty Coin]
  -- Public coin distribution.
  coinDist : ProbDist Coin
  -- Forward step of `A_i` in round `r`.
  stepAFwd : Fin p → Fin m → (Fin n → Bool) → Coin → (Fin s → Bool) → (Fin s → Bool)
  -- Forward step of `B_i` in round `r`.
  stepBFwd : Fin p → Fin m → BobView n → Coin → (Fin s → Bool) → (Fin s → Bool)
  -- Backward step of `A_i` (`m - 1 .. 0`) in round `r`.
  stepABack : Fin p → Fin m → (Fin n → Bool) → Coin → (Fin s → Bool) → (Fin s → Bool)
  -- Final output of `A_0` given `x_0`, `coin`, and end-of-rounds state (`fun _ => false` if `p = 0`).
  outA0 : (Fin n → Bool) → Coin → (Fin s → Bool) → Bool

attribute [instance] MultiAIPubProto.coinFintype MultiAIPubProto.coinNe

/-- Private-coin + public-coin `p`-round `s`-bit streaming-order protocol `Q` for `MULTI-AI_{m,n}`. -/
structure MultiAIPrivProto (m n p s : Nat) : Type 1 where
  -- Public randomness space.
  PubCoin : Type
  -- Fintype witness for `PubCoin`.
  [pubFintype : Fintype PubCoin]
  -- Nonemptiness witness for `PubCoin`.
  [pubNe : Nonempty PubCoin]
  -- Public coin distribution.
  pubDist : ProbDist PubCoin
  -- Private coins for `A_i`.
  PrivA : Fin m → Type
  -- Fintype witnesses for `PrivA`.
  [privAFintype : ∀ i, Fintype (PrivA i)]
  -- Nonemptiness witnesses for `PrivA`.
  [privANe : ∀ i, Nonempty (PrivA i)]
  -- Private coin distributions for `A_i`.
  distA : ∀ i, ProbDist (PrivA i)
  -- Private coins for `B_i`.
  PrivB : Fin m → Type
  -- Fintype witnesses for `PrivB`.
  [privBFintype : ∀ i, Fintype (PrivB i)]
  -- Nonemptiness witnesses for `PrivB`.
  [privBNe : ∀ i, Nonempty (PrivB i)]
  -- Private coin distributions for `B_i`.
  distB : ∀ i, ProbDist (PrivB i)
  -- Forward step of `A_i` in round `r`.
  stepAFwd : Fin p → (i : Fin m) → (Fin n → Bool) → PubCoin → PrivA i →
    (Fin s → Bool) → (Fin s → Bool)
  -- Forward step of `B_i` in round `r`.
  stepBFwd : Fin p → (i : Fin m) → BobView n → PubCoin → PrivB i →
    (Fin s → Bool) → (Fin s → Bool)
  -- Backward step of `A_i` in round `r`.
  stepABack : Fin p → (i : Fin m) → (Fin n → Bool) → PubCoin → PrivA i →
    (Fin s → Bool) → (Fin s → Bool)
  -- Final output of `A_0`.
  outA0 : (Fin n → Bool) → PubCoin → (if h : 0 < m then PrivA ⟨0, h⟩ else Unit) →
    (Fin s → Bool) → Bool

attribute [instance] MultiAIPrivProto.pubFintype MultiAIPrivProto.pubNe
  MultiAIPrivProto.privAFintype MultiAIPrivProto.privANe
  MultiAIPrivProto.privBFintype MultiAIPrivProto.privBNe

/-- Losslessly lifts every private+public-coin `MultiAIPrivProto` into a pure public-coin
`MultiAIPubProto` with identical `(p, s)` and identical output distribution on every input. -/
noncomputable def MultiAIPrivProto.toPub {m n p s : Nat} (Q : MultiAIPrivProto m n p s) :
    MultiAIPubProto m n p s where
  Coin := Q.PubCoin × (∀ i, Q.PrivA i) × (∀ i, Q.PrivB i)
  coinDist := prodProbDist Q.pubDist
    (prodProbDist (piProbDist Q.PrivA Q.distA) (piProbDist Q.PrivB Q.distB))
  stepAFwd r i x c st := Q.stepAFwd r i x c.1 (c.2.1 i) st
  stepBFwd r i y c st := Q.stepBFwd r i y c.1 (c.2.2 i) st
  stepABack r i x c st := Q.stepABack r i x c.1 (c.2.1 i) st
  outA0 x0 c st :=
    Q.outA0 x0 c.1 (if h : 0 < m then cast (by simp [h]) (c.2.1 ⟨0, h⟩)
      else cast (by simp [h]) ()) st

/-- Execute forward sweep from player `lo` for `len` steps `(A_i → B_i)` in round `r`. -/
def runFwdRange {m n p s : Nat} (Q : MultiAIPubProto m n p s) (r : Fin p)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : Q.Coin)
    (lo len : Nat) (st : Fin s → Bool) : Fin s → Bool :=
  match len with
  | 0 => st
  | len' + 1 =>
      if h : lo < m then
        let st' := Q.stepBFwd r ⟨lo, h⟩ (y ⟨lo, h⟩) coin
          (Q.stepAFwd r ⟨lo, h⟩ (x ⟨lo, h⟩) coin st)
        runFwdRange Q r x y coin (lo + 1) len' st'
      else st

/-- Additivity of `runFwdRange` over contiguous ranges. -/
theorem runFwdRange_add {m n p s : Nat} (Q : MultiAIPubProto m n p s) (r : Fin p)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : Q.Coin) :
    ∀ (lo a b : Nat) (st : Fin s → Bool),
      runFwdRange Q r x y coin lo (a + b) st =
        runFwdRange Q r x y coin (lo + a) b (runFwdRange Q r x y coin lo a st) := by
  intro lo a b st
  induction a generalizing lo st with
  | zero => simp [runFwdRange]
  | succ a' ih =>
    rw [Nat.succ_add]
    dsimp only [runFwdRange]
    by_cases h : lo < m
    · simp only [h, ↓reduceDIte]
      rw [ih (lo + 1) (Q.stepBFwd r ⟨lo, h⟩ (y ⟨lo, h⟩) coin (Q.stepAFwd r ⟨lo, h⟩ (x ⟨lo, h⟩) coin st))]
      rw [show lo + 1 + a' = lo + (a' + 1) by omega]
    · simp only [h, ↓reduceDIte]
      have hb0 : ∀ lo' c : Nat, ∀ st' : Fin s → Bool,
          ¬ (lo' < m) → runFwdRange Q r x y coin lo' c st' = st' := by
        intro lo' c st' hge
        cases c <;> simp [runFwdRange, hge]
      by_cases hc : lo + (a' + 1) < m
      · omega
      · rw [hb0 (lo + (a' + 1)) b st hc]

/-- Splitting `runFwdRange 0 m` around a target coordinate `j : Fin m`. -/
theorem runFwdRange_split {m n p s : Nat} (Q : MultiAIPubProto m n p s) (r : Fin p)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : Q.Coin)
    (j : Fin m) (st : Fin s → Bool) :
    runFwdRange Q r x y coin 0 m st =
      runFwdRange Q r x y coin (j.1 + 1) (m - 1 - j.1)
        (Q.stepBFwd r j (y j) coin
          (Q.stepAFwd r j (x j) coin (runFwdRange Q r x y coin 0 j.1 st))) := by
  have hm : j.1 + (1 + (m - 1 - j.1)) = m := by have := j.isLt; omega
  rw [show runFwdRange Q r x y coin 0 m st =
      runFwdRange Q r x y coin 0 (j.1 + (1 + (m - 1 - j.1))) st by rw [hm]]
  rw [runFwdRange_add]
  have hrew : 1 + (m - 1 - j.1) = (m - 1 - j.1) + 1 := Nat.add_comm 1 _
  rw [hrew]
  dsimp only [runFwdRange]
  have hlt : 0 + j.1 < m := by rw [Nat.zero_add]; exact j.isLt
  simp only [hlt, ↓reduceDIte]
  have h0j : (⟨0 + j.1, hlt⟩ : Fin m) = j := Fin.ext (by simp)
  rw [h0j]
  simp only [Nat.zero_add]

/-- Execute backward sweep `A_{m-1}, A_{m-2}, ..., A_0` across `len` players starting at index
`len - 1` down to `0` in round `r`. -/
def runBackDown {m n p s : Nat} (Q : MultiAIPubProto m n p s) (r : Fin p)
    (x : Fin m → Fin n → Bool) (coin : Q.Coin)
    (len : Nat) (st : Fin s → Bool) : Fin s → Bool :=
  match len with
  | 0 => st
  | len' + 1 =>
      let st' := if h : len' < m then Q.stepABack r ⟨len', h⟩ (x ⟨len', h⟩) coin st else st
      runBackDown Q r x coin len' st'

/-- Execute rounds `0 .. t - 1` (`t ≤ p`) of `Q` on `(x, y, coin)` starting from all-`false`,
returning the array of round messages `(r ↦ M_m(r))` and the end-of-round-`(t-1)` state. -/
def runRoundsAux {m n p s : Nat} (Q : MultiAIPubProto m n p s)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : Q.Coin) :
    Nat → (Fin p → Fin s → Bool) × (Fin s → Bool)
  | 0 => (fun _ _ => false, fun _ => false)
  | t + 1 =>
      let prev := runRoundsAux Q x y coin t
      if ht : t < p then
        let r : Fin p := ⟨t, ht⟩
        let mm := runFwdRange Q r x y coin 0 m prev.2
        let nextSt := runBackDown Q r x coin m mm
        (fun r' => if r' = r then mm else prev.1 r', nextSt)
      else prev

/-- Full `B_{m-1}` message transcript `M_m : Fin p → Fin s → Bool` of `Q` on `(x, y, coin)`. -/
def MultiAIPubProto.msgMm {m n p s : Nat} (Q : MultiAIPubProto m n p s)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : Q.Coin) :
    Fin p → Fin s → Bool :=
  (runRoundsAux Q x y coin p).1

/-- Final Boolean output of `Q` on `(x, y, coin)` (`A_0`'s decision after `p` rounds). -/
def MultiAIPubProto.evalOut {m n p s : Nat} [NeZero m] (Q : MultiAIPubProto m n p s)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : Q.Coin) : Bool :=
  Q.outA0 (x ⟨0, NeZero.pos m⟩) coin (runRoundsAux Q x y coin p).2

/-- Worst-case error of `Q` for `MULTI-AI_{m,n}` is at most `ε`. -/
def MultiAIPubProto.SolvesWithErr {m n p s : Nat} [NeZero m] (Q : MultiAIPubProto m n p s)
    (ε : ℝ) : Prop :=
  ∀ x k c,
    probEvent Q.coinDist (fun coin =>
      Q.evalOut x (fun i => bobView (x i) (k i) (c i)) coin ≠ multiAIFn x k c) ≤ ε

/-- Worst-case error bound for a private+public `MultiAIPrivProto`. -/
def MultiAIPrivProto.SolvesWithErr {m n p s : Nat} [NeZero m] (Q : MultiAIPrivProto m n p s)
    (ε : ℝ) : Prop :=
  Q.toPub.SolvesWithErr ε

/-- `M_m` round values at earlier rounds `r' < t` agree across `runRoundsAux`. -/
theorem runRoundsAux_eq_of_lt {m n p s : Nat} (Q : MultiAIPubProto m n p s)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : Q.Coin) :
    ∀ (t : Nat) (r' : Fin p), r'.1 < t →
      (runRoundsAux Q x y coin (t + 1)).1 r' = (runRoundsAux Q x y coin t).1 r' := by
  intro t r' hlt
  dsimp only [runRoundsAux]
  by_cases ht : t < p
  · simp only [ht, ↓reduceDIte]
    have hne : r' ≠ ⟨t, ht⟩ := fun h => by
      have : r'.1 = t := congrArg Fin.val h
      omega
    simp [hne]
  · simp [ht]

/-- `runRoundsAux` agrees on `M_m r` for any `t > r.1`. -/
theorem runRoundsAux_msgMm_eq {m n p s : Nat} (Q : MultiAIPubProto m n p s)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : Q.Coin)
    (r : Fin p) : ∀ (t : Nat), r.1 < t → t ≤ p →
      (runRoundsAux Q x y coin t).1 r = Q.msgMm x y coin r := by
  intro t hr ht
  unfold MultiAIPubProto.msgMm
  have hgen : ∀ d : Nat, t + d ≤ p →
      (runRoundsAux Q x y coin (t + d)).1 r = (runRoundsAux Q x y coin t).1 r := by
    intro d hd
    induction d with
    | zero => rfl
    | succ d' ih =>
      rw [Nat.add_succ]
      rw [runRoundsAux_eq_of_lt Q x y coin (t + d') r (by omega)]
      exact ih (by omega)
  have hpd := hgen (p - t) (by omega)
  rw [show t + (p - t) = p by omega] at hpd
  exact hpd.symm

/-- `M`-fold i.i.d. product distribution `ξ^{⊗ m}` on `Fin m → α`. -/
noncomputable def prodVecDist {m : Nat} {α : Type} [Fintype α] (D : ProbDist α) :
    ProbDist (Fin m → α) where
  p v := ∏ i : Fin m, D.p (v i)
  nonneg v := Finset.prod_nonneg fun i _ => D.nonneg (v i)
  sum_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) a => D.p a)]
    exact Finset.prod_eq_one fun i _ => D.sum_one

/-- For fixed `coin : Q.Coin` and `ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)`, the joint
distribution `((M_m, (K, C)), X)` induced by running `Q` on `ξ^{⊗ m}`. -/
noncomputable def multiJointAtCoin {m n p s : Nat} [NeZero n] (Q : MultiAIPubProto m n p s)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) (coin : Q.Coin) :
    ProbDist (((Fin p → Fin s → Bool) × (Fin m → Fin n × Bool)) × (Fin m → Fin n → Bool)) :=
  mapProbDist
    (fun z : Fin m → (Fin n → Bool) × Fin n × Bool =>
      let x : Fin m → Fin n → Bool := fun i => (z i).1
      let y : Fin m → BobView n := fun i => bobView (z i).1 (z i).2.1 (z i).2.2
      let kc : Fin m → Fin n × Bool := fun i => (z i).2
      ((Q.msgMm x y coin, kc), x))
    (prodVecDist ξ)

/-- `CCK10 Eq. (22)` multi-instance information cost `icost_{ξ^{⊗ m}}(Q) := I(M_m : K, C | X, R)`. -/
noncomputable def icostMulti {m n p s : Nat} [NeZero n] (Q : MultiAIPubProto m n p s)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) : ℝ :=
  ∑ coin : Q.Coin, Q.coinDist.p coin * condMutualInfo2 (multiJointAtCoin Q ξ coin)

/-- Communication ceiling: since `M_m` has `p * s` bits, `icostMulti Q ξ ≤ p * s` for every `ξ`. -/
theorem icostMulti_le_ps {m n p s : Nat} [NeZero n] (Q : MultiAIPubProto m n p s)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    icostMulti Q ξ ≤ (p * s : ℝ) := by
  unfold icostMulti
  have hterm : ∀ coin : Q.Coin,
      Q.coinDist.p coin * condMutualInfo2 (multiJointAtCoin Q ξ coin) ≤
        Q.coinDist.p coin * ((p * s : Nat) : ℝ) := fun coin => by
    refine mul_le_mul_of_nonneg_left ?_ (Q.coinDist.nonneg coin)
    unfold condMutualInfo2
    have hx : ∀ x : Fin m → Fin n → Bool,
        (sndMarginal (multiJointAtCoin Q ξ coin)).p x *
          mutualInfo2 (condFst (multiJointAtCoin Q ξ coin) x) ≤
          (sndMarginal (multiJointAtCoin Q ξ coin)).p x * ((p * s : Nat) : ℝ) := fun x => by
      refine mul_le_mul_of_nonneg_left ?_ ((sndMarginal _).nonneg x)
      have hm := mutualInfo2_le_entropy2_fst (condFst (multiJointAtCoin Q ξ coin) x)
      have hc := entropy2_le_logb2_card (fstMarginal (condFst (multiJointAtCoin Q ξ coin) x))
      have hcard : Fintype.card (Fin p → Fin s → Bool) = 2 ^ (p * s) := by
        simp [Fintype.card_fin, Fintype.card_bool, Nat.pow_mul']
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one] at hc
      exact le_trans hm hc
    calc ∑ x, (sndMarginal _).p x * mutualInfo2 (condFst _ x)
        ≤ ∑ x, (sndMarginal _).p x * ((p * s : Nat) : ℝ) := Finset.sum_le_sum fun x _ => hx x
      _ = (∑ x, (sndMarginal _).p x) * ((p * s : Nat) : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = ((p * s : Nat) : ℝ) := by rw [(sndMarginal _).sum_one, one_mul]
  calc ∑ coin : Q.Coin, Q.coinDist.p coin * condMutualInfo2 (multiJointAtCoin Q ξ coin)
      ≤ ∑ coin : Q.Coin, Q.coinDist.p coin * ((p * s : Nat) : ℝ) :=
        Finset.sum_le_sum fun coin _ => hterm coin
    _ = (∑ coin : Q.Coin, Q.coinDist.p coin) * ((p * s : Nat) : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ = (p * s : ℝ) := by rw [Q.coinDist.sum_one, one_mul]; push_cast; ring

/-- Splices Alice's vector `x_j` with `xOther : {i // i ≠ j} → Fin n → Bool` into `Fin m → Fin n → Bool`. -/
def spliceVec {m n : Nat} (j : Fin m) (x_j : Fin n → Bool)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool) : Fin m → Fin n → Bool :=
  fun i => if h : i = j then x_j else xOther ⟨i, h⟩

/-- Splices `y_j : BobView n`, `xOther`, `k_lt`, and `k_gt` into `Fin m → BobView n`, using the
`X_i[K_i] = C_i` easy completion on all `i ≠ j`. -/
def spliceBobViews {m n : Nat} (j : Fin m) (y_j : BobView n)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
    (k_lt : {i : Fin m // i < j} → Fin n) (k_gt : {i : Fin m // j < i} → Fin n) :
    Fin m → BobView n :=
  fun i =>
    if hij : i < j then
      let xi := xOther ⟨i, ne_of_lt hij⟩
      let ki := k_lt ⟨i, hij⟩
      bobView xi ki (xi ki)
    else if hji : j < i then
      let xi := xOther ⟨i, ne_of_gt hji⟩
      let ki := k_gt ⟨i, hji⟩
      bobView xi ki (xi ki)
    else y_j

/-- At coordinate `j`, `spliceVec j x_j xOther j = x_j`. -/
@[simp] theorem spliceVec_at {m n : Nat} (j : Fin m) (x_j : Fin n → Bool)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool) :
    spliceVec j x_j xOther j = x_j := by
  simp [spliceVec]

/-- At coordinate `j`, `spliceBobViews j y_j xOther k_lt k_gt j = y_j`. -/
@[simp] theorem spliceBobViews_at {m n : Nat} (j : Fin m) (y_j : BobView n)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
    (k_lt : {i : Fin m // i < j} → Fin n) (k_gt : {i : Fin m // j < i} → Fin n) :
    spliceBobViews j y_j xOther k_lt k_gt j = y_j := by
  simp [spliceBobViews]

/-- Splices `k_j`, `k_lt`, and `k_gt` into `Fin m → Fin n`. -/
def spliceKVec {m n : Nat} (j : Fin m) (k_j : Fin n)
    (k_lt : {i : Fin m // i < j} → Fin n) (k_gt : {i : Fin m // j < i} → Fin n) :
    Fin m → Fin n :=
  fun i => if hij : i < j then k_lt ⟨i, hij⟩ else if hji : j < i then k_gt ⟨i, hji⟩ else k_j

/-- Splices `c_j`, `(xOther i) (k_i)` into `Fin m → Bool` (`X_i[K_i] = C_i` for all `i ≠ j`). -/
def spliceCVec {m n : Nat} (j : Fin m) (c_j : Bool)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
    (k_lt : {i : Fin m // i < j} → Fin n) (k_gt : {i : Fin m // j < i} → Fin n) :
    Fin m → Bool :=
  fun i =>
    if hij : i < j then xOther ⟨i, ne_of_lt hij⟩ (k_lt ⟨i, hij⟩)
    else if hji : j < i then xOther ⟨i, ne_of_gt hji⟩ (k_gt ⟨i, hji⟩)
    else c_j

/-- `spliceBobViews` equals pointwise `bobView` on `(spliceVec, spliceKVec, spliceCVec)`. -/
theorem spliceBobViews_eq {m n : Nat} (j : Fin m) (x_j : Fin n → Bool) (k_j : Fin n) (c_j : Bool)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
    (k_lt : {i : Fin m // i < j} → Fin n) (k_gt : {i : Fin m // j < i} → Fin n) :
    spliceBobViews j (bobView x_j k_j c_j) xOther k_lt k_gt =
      fun i => bobView (spliceVec j x_j xOther i)
        (spliceKVec j k_j k_lt k_gt i) (spliceCVec j c_j xOther k_lt k_gt i) := by
  funext i
  dsimp only [spliceBobViews, spliceVec, spliceKVec, spliceCVec]
  by_cases hij : i < j
  · have hne : i ≠ j := ne_of_lt hij
    simp [hij, hne]
  · by_cases hji : j < i
    · have hne : i ≠ j := ne_of_gt hji
      simp [hij, hji, hne]
    · have heq : i = j := le_antisymm (Fin.not_lt.mp hji) (Fin.not_lt.mp hij)
      subst heq
      simp

/-- Reads an `s`-bit slice starting at bit offset `base` from a transcript prefix `Fin t → Bool`. -/
def readSlice {t s : Nat} (base : Nat) (hbase : base + s ≤ t) (pre : Fin t → Bool) :
    Fin s → Bool :=
  fun q => pre ⟨base + q.1, by omega⟩

/-- Private-coin protocol `P_j` for `AI_n` instantiated at public randomness
`r' = (coin, xOther, k_lt)`. Alice simulates `A_0 .. A_j` and backward `A_{m-1} .. A_0` (plus
output bit `outA0`), using zero private randomness (`PrivCoinA = Unit`); Bob holds `k_gt` as
private randomness and simulates `B_j .. B_{m-1}`, emitting `M_m(r)` in round `r`. -/
noncomputable def directSumPrivProto {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m)
    (coin : Q.Coin) (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
    (k_lt : {i : Fin m // i < j} → Fin n) :
    TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool where
  C := 2 * p * s + 1
  PrivCoinA := Unit
  PrivCoinB := {i : Fin m // j < i} → Fin n
  coinA := diracProbDist ()
  coinB := unifProbDist ({i : Fin m // j < i} → Fin n)
  owner t :=
    if t.1 < 2 * p * s then
      if 0 < s then decide (s ≤ t.1 % (2 * s)) else false
    else false
  stepA t x _ pre :=
    let xAll := spliceVec j x xOther
    let kDummy : {i : Fin m // j < i} → Fin n := fun _ => ⟨0, NeZero.pos n⟩
    let yDummy : BobView n := ⟨⟨0, NeZero.pos n⟩, fun i => Fin.elim0 i, false⟩
    let yAll := spliceBobViews j yDummy xOther k_lt kDummy
    if hlt : t.1 < 2 * p * s then
      if hs : 0 < s then
        let r_nat := t.1 / (2 * s)
        let rem := t.1 % (2 * s)
        have hr_lt : r_nat < p := by
          have h2s : 0 < 2 * s := by omega
          exact (Nat.div_lt_iff_lt_mul h2s).mpr (by rw [show p * (2 * s) = 2 * p * s by ring]; exact hlt)
        let r : Fin p := ⟨r_nat, hr_lt⟩
        let prevSt :=
          if hr0 : r_nat = 0 then fun _ => false
          else
            have hbase : 2 * (r_nat - 1) * s + s + s ≤ t.1 := by
              have hd : t.1 = (2 * s) * r_nat + rem := (Nat.div_add_mod t.1 (2 * s)).symm
              have hr1 : 1 ≤ r_nat := Nat.pos_of_ne_zero hr0
              have hsub : 2 * (r_nat - 1) * s + s + s = 2 * s * r_nat := by
                calc 2 * (r_nat - 1) * s + s + s
                    = 2 * ((r_nat - 1) + 1) * s := by ring
                  _ = 2 * r_nat * s := by rw [Nat.sub_add_cancel hr1]
                  _ = 2 * s * r_nat := by ring
              omega
            let mmPrev := readSlice (2 * (r_nat - 1) * s + s) hbase pre
            have hr_lt' : r_nat - 1 < p := Nat.lt_of_le_of_lt (Nat.sub_le r_nat 1) hr_lt
            runBackDown Q ⟨r_nat - 1, hr_lt'⟩ xAll coin m mmPrev
        let msgA := Q.stepAFwd r j x coin (runFwdRange Q r xAll yAll coin 0 j.1 prevSt)
        if hrem : rem < s then msgA ⟨rem, hrem⟩ else false
      else false
    else
      let finalSt :=
        if hp : p = 0 then fun _ => false
        else
          have hbase : 2 * (p - 1) * s + s + s ≤ t.1 := by
            have hteq : t.1 = 2 * p * s := by omega
            have hsub : 2 * (p - 1) * s + s + s = 2 * p * s := by
              cases p with
              | zero => exact False.elim (hp rfl)
              | succ p' => simp; ring
            omega
          let mmLast := readSlice (2 * (p - 1) * s + s) hbase pre
          runBackDown Q ⟨p - 1, Nat.sub_lt (Nat.pos_of_ne_zero hp) Nat.one_pos⟩ xAll coin m mmLast
      Q.outA0 (xAll ⟨0, NeZero.pos m⟩) coin finalSt
  stepB t y k_gt pre :=
    if hlt : t.1 < 2 * p * s then
      if hs : 0 < s then
        let r_nat := t.1 / (2 * s)
        let rem := t.1 % (2 * s)
        have hr_lt : r_nat < p := by
          have h2s : 0 < 2 * s := by omega
          exact (Nat.div_lt_iff_lt_mul h2s).mpr (by rw [show p * (2 * s) = 2 * p * s by ring]; exact hlt)
        let r : Fin p := ⟨r_nat, hr_lt⟩
        if hrem : s ≤ rem then
          have hbase : 2 * r_nat * s + s ≤ t.1 := by
            have hd : t.1 = (2 * s) * r_nat + rem := (Nat.div_add_mod t.1 (2 * s)).symm
            rw [hd]
            nlinarith
          let msgA := readSlice (2 * r_nat * s) hbase pre
          let xDummy : Fin n → Bool := fun _ => false
          let xAll := spliceVec j xDummy xOther
          let yAll := spliceBobViews j y xOther k_lt k_gt
          let msgB := runFwdRange Q r xAll yAll coin (j.1 + 1) (m - 1 - j.1)
            (Q.stepBFwd r j y coin msgA)
          msgB ⟨rem - s, by have hmod := Nat.mod_lt t.1 (by omega : 0 < 2 * s); omega⟩
        else false
      else false
    else false
  out t := t ⟨2 * p * s, by omega⟩

/-- Public-coin + Bob-private-coin direct-sum protocol `P_j` for `AI_n` (`CCK10 Theorem 3.2`). -/
noncomputable def directSumProto {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m) :
    TwoPartyPubProto (Fin n → Bool) (BobView n) Bool where
  C := 2 * p * s + 1
  PubCoin := Q.Coin × ({i : Fin m // i ≠ j} → Fin n → Bool) × ({i : Fin m // i < j} → Fin n)
  pubDist := prodProbDist Q.coinDist
    (prodProbDist (unifProbDist ({i : Fin m // i ≠ j} → Fin n → Bool))
      (unifProbDist ({i : Fin m // i < j} → Fin n)))
  priv r' := directSumPrivProto Q j r'.1 r'.2.1 r'.2.2
  C_eq _ := rfl

/-- `directSumPrivProto` is always Alice-deterministic (`PrivCoinA = Unit`). -/
theorem directSumPrivProto_aliceDeterministic {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m)
    (coin : Q.Coin) (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
    (k_lt : {i : Fin m // i < j} → Fin n) :
    AliceDeterministic (directSumPrivProto Q j coin xOther k_lt) :=
  fun _ _ _ _ _ => rfl

/-- Updating `xAll` at coordinate `j` does not affect `runFwdRange Q r xAll yAll coin 0 j.1`
because only coordinates `i < j.1` (`i ≠ j`) are read. -/
theorem runFwdRange_lt_indep_x {m n p s : Nat} (Q : MultiAIPubProto m n p s) (r : Fin p)
    (x₁ x₂ : Fin m → Fin n → Bool) (y₁ y₂ : Fin m → BobView n) (coin : Q.Coin) :
    ∀ (lo len : Nat), (∀ i : Fin m, lo ≤ i.1 → i.1 < lo + len → x₁ i = x₂ i ∧ y₁ i = y₂ i) →
      ∀ (st : Fin s → Bool),
        runFwdRange Q r x₁ y₁ coin lo len st = runFwdRange Q r x₂ y₂ coin lo len st := by
  intro lo len hbound st
  induction len generalizing lo st with
  | zero => rfl
  | succ len' ih =>
    dsimp only [runFwdRange]
    by_cases h : lo < m
    · simp only [h, ↓reduceDIte]
      have hxy := hbound ⟨lo, h⟩ (le_refl _) (by dsimp only; omega)
      rw [hxy.1, hxy.2]
      exact ih (lo + 1) (fun i h1 h2 => hbound i (by omega) (by omega)) _
    · simp only [h, ↓reduceDIte]

private theorem directSum_idxA_lt {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m) (coin : Q.Coin)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool) (k_lt : {i : Fin m // i < j} → Fin n)
    (r : Fin p) (q : Fin s) :
    2 * r.1 * s + q.1 < (directSumPrivProto Q j coin xOther k_lt).C := by
  change 2 * r.1 * s + q.1 < 2 * p * s + 1
  have hr := r.isLt; have hq := q.isLt
  have hlt1 : 2 * r.1 * s + q.1 < 2 * (r.1 + 1) * s := by nlinarith
  have hlt2 : 2 * (r.1 + 1) * s ≤ 2 * p * s := by
    rw [mul_assoc 2, mul_assoc 2]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hr)
  omega

private theorem directSum_idxB_lt {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m) (coin : Q.Coin)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool) (k_lt : {i : Fin m // i < j} → Fin n)
    (r : Fin p) (q : Fin s) :
    2 * r.1 * s + s + q.1 < (directSumPrivProto Q j coin xOther k_lt).C := by
  change 2 * r.1 * s + s + q.1 < 2 * p * s + 1
  have hr := r.isLt; have hq := q.isLt
  have hlt1 : 2 * r.1 * s + s + q.1 < 2 * (r.1 + 1) * s := by nlinarith
  have hlt2 : 2 * (r.1 + 1) * s ≤ 2 * p * s := by
    rw [mul_assoc 2, mul_assoc 2]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hr)
  omega

private theorem directSum_idxOut_lt {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m) (coin : Q.Coin)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool) (k_lt : {i : Fin m // i < j} → Fin n) :
    2 * p * s < (directSumPrivProto Q j coin xOther k_lt).C := by
  change 2 * p * s < 2 * p * s + 1
  omega

/-- Simulation faithfulness: running `directSumPrivProto` on `(x, y)` with `rB = k_gt`
recovers `Q.msgMm xAll yAll coin` on Bob's transcript bits and `Q.evalOut xAll yAll coin` as
its output bit. -/
theorem directSumPrivProto_evalRun_eq {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m)
    (coin : Q.Coin) (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
    (k_lt : {i : Fin m // i < j} → Fin n) (k_gt : {i : Fin m // j < i} → Fin n)
    (x : Fin n → Bool) (y : BobView n) :
    let P := directSumPrivProto Q j coin xOther k_lt
    let xAll := spliceVec j x xOther
    let yAll := spliceBobViews j y xOther k_lt k_gt
    let rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i :=
      fun i => if h : i.1 = 0 then
        cast (by simp [P, TwoPartyPrivProto.toDinur, directSumPrivProto, h]) ()
      else
        cast (by simp [P, TwoPartyPrivProto.toDinur, directSumPrivProto, h]) k_gt
    let τ := P.toDinur.evalRun (pairInputs x y) rAll
    (∀ (r : Fin p) (q : Fin s),
      τ ⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j coin xOther k_lt r q⟩ =
        Q.msgMm xAll yAll coin r q) ∧
    (P.out τ = Q.evalOut xAll yAll coin) := by
  intro P xAll yAll rAll τ
  -- Express `τ` inductively round-by-round against `runRoundsAux`.
  have hprefix : ∀ (u : Nat), u ≤ p →
      (∀ (r : Fin p), r.1 < u → ∀ (q : Fin s),
        τ ⟨2 * r.1 * s + q.1, directSum_idxA_lt Q j coin xOther k_lt r q⟩ =
          Q.stepAFwd r j x coin
            (runFwdRange Q r xAll yAll coin 0 j.1 (runRoundsAux Q xAll yAll coin r.1).2) q) ∧
      (∀ (r : Fin p), r.1 < u → ∀ (q : Fin s),
        τ ⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j coin xOther k_lt r q⟩ =
          Q.msgMm xAll yAll coin r q) := by
    intro u
    induction u with
    | zero =>
      intro _
      refine ⟨fun r hr => absurd hr (Nat.not_lt_zero _), fun r hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ u' ih =>
      intro hu'
      obtain ⟨ihA, ihB⟩ := ih (Nat.le_of_succ_le hu')
      have hround_u : ∀ (r : Fin p), r.1 = u' →
          (∀ (q : Fin s),
            τ ⟨2 * r.1 * s + q.1, directSum_idxA_lt Q j coin xOther k_lt r q⟩ =
              Q.stepAFwd r j x coin
                (runFwdRange Q r xAll yAll coin 0 j.1 (runRoundsAux Q xAll yAll coin r.1).2) q) ∧
          (∀ (q : Fin s),
            τ ⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j coin xOther k_lt r q⟩ =
              Q.msgMm xAll yAll coin r q) := by
        intro r hru
        have hA : ∀ (q : Fin s),
            τ ⟨2 * r.1 * s + q.1, directSum_idxA_lt Q j coin xOther k_lt r q⟩ =
              Q.stepAFwd r j x coin
                (runFwdRange Q r xAll yAll coin 0 j.1 (runRoundsAux Q xAll yAll coin r.1).2) q := by
          intro q
          have hs_pos : 0 < s := Nat.pos_of_ne_zero (fun hs0 => by subst hs0; exact Fin.elim0 q)
          have hlt2ps : 2 * r.1 * s + q.1 < 2 * p * s := by
            have hr := r.isLt; have hq := q.isLt
            have hlt1 : 2 * r.1 * s + q.1 < 2 * (r.1 + 1) * s := by nlinarith
            have hlt2 : 2 * (r.1 + 1) * s ≤ 2 * p * s := by
              rw [mul_assoc 2, mul_assoc 2]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hr)
            exact lt_of_lt_of_le hlt1 hlt2
          have hdiv : (2 * r.1 * s + q.1) / (2 * s) = r.1 := by
            rw [show 2 * r.1 * s + q.1 = (2 * s) * r.1 + q.1 by ring,
              Nat.mul_add_div (by omega : 0 < 2 * s), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (2 * r.1 * s + q.1) % (2 * s) = q.1 := by
            rw [show 2 * r.1 * s + q.1 = (2 * s) * r.1 + q.1 by ring,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hown : P.owner ⟨2 * r.1 * s + q.1, directSum_idxA_lt Q j coin xOther k_lt r q⟩ = false := by
            dsimp only [P, directSumPrivProto]
            simp only [hlt2ps, ↓reduceIte, hs_pos, hmod]
            exact decide_eq_false (by omega)
          have hτ := (P.toDinur.evalRun_eq_iff (pairInputs x y) rAll τ).mp rfl 0
            ⟨2 * r.1 * s + q.1, directSum_idxA_lt Q j coin xOther k_lt r q⟩
            (by simp [TwoPartyPrivProto.toDinur, hown])
          dsimp only [TwoPartyPrivProto.toDinur, pairInputs] at hτ
          simp only [hown] at hτ
          change τ ⟨2 * r.1 * s + q.1, directSum_idxA_lt Q j coin xOther k_lt r q⟩ =
            P.stepA ⟨2 * r.1 * s + q.1, directSum_idxA_lt Q j coin xOther k_lt r q⟩ x _ _ at hτ
          rw [hτ]
          have hcongr_A : ∀ {r_val : Nat} (h1 : r_val < p) {q_val : Nat} (h2 : q_val < s)
              (st1 st2 : Fin s → Bool) (y1 y2 : Fin m → BobView n),
              r_val = r.1 → q_val = q.1 → st1 = st2 →
              (∀ i : Fin m, i.1 < j.1 → y1 i = y2 i) →
              Q.stepAFwd ⟨r_val, h1⟩ j x coin (runFwdRange Q ⟨r_val, h1⟩ xAll y1 coin 0 j.1 st1)
                ⟨q_val, h2⟩ =
                Q.stepAFwd r j x coin (runFwdRange Q r xAll y2 coin 0 j.1 st2) q := by
            rintro r_val h1 q_val h2 st1 st2 y1 y2 rfl rfl rfl hy_eq
            rw [Fin.eta, Fin.eta]
            congr 1
            exact runFwdRange_lt_indep_x Q r xAll xAll y1 y2 coin 0 j.1
              (fun i _ h2' => ⟨rfl, hy_eq i (by omega)⟩) st1
          have hrem_lt : (2 * r.1 * s + q.1) % (2 * s) < s := by omega
          dsimp only [P, directSumPrivProto]
          simp only [hlt2ps, ↓reduceDIte, hs_pos, hrem_lt, hdiv]
          refine hcongr_A _ _ _ (runRoundsAux Q xAll yAll coin r.1).2 _ yAll rfl hmod ?_ ?_
          · by_cases hr0 : r.1 = 0
            · simp [hr0, runRoundsAux]
            · simp only [hr0, ↓reduceDIte]
              have hprev : (⟨r.1 - 1, by omega⟩ : Fin p).1 < u' := by dsimp only; omega
              have hr_m1 : r.1 - 1 < p := by omega
              have hrb : r.1 = (r.1 - 1) + 1 := by omega
              conv_rhs => rw [hrb]
              dsimp only [runRoundsAux]
              simp only [hr_m1, ↓reduceDIte]
              congr 1
              · funext q'
                simp only [readSlice]
                have hτ_prev := ihB ⟨r.1 - 1, hr_m1⟩ hprev q'
                have hmsg_eq := runRoundsAux_msgMm_eq Q xAll yAll coin ⟨r.1 - 1, hr_m1⟩
                  (r.1 - 1 + 1) (by omega) (by have := r.isLt; omega)
                have hmsg2 : (runRoundsAux Q xAll yAll coin (r.1 - 1 + 1)).1 ⟨r.1 - 1, hr_m1⟩ =
                    runFwdRange Q ⟨r.1 - 1, hr_m1⟩ xAll yAll coin 0 m
                      (runRoundsAux Q xAll yAll coin (r.1 - 1)).2 := by
                  dsimp only [runRoundsAux]; simp [hr_m1]
                refine Eq.trans (congrArg τ (Fin.ext (by simp [hdiv])))
                  ((hτ_prev.trans (congrFun hmsg_eq.symm q')).trans (congrFun hmsg2 q'))
          · intro i hi
            simp [yAll, spliceBobViews, Fin.mk_lt_mk.mpr hi]
        have hB : ∀ (q : Fin s),
            τ ⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j coin xOther k_lt r q⟩ =
              Q.msgMm xAll yAll coin r q := by
          intro q
          have hs_pos : 0 < s := Nat.pos_of_ne_zero (fun hs0 => by subst hs0; exact Fin.elim0 q)
          have hlt2ps : 2 * r.1 * s + s + q.1 < 2 * p * s := by
            have hr := r.isLt; have hq := q.isLt
            have hlt1 : 2 * r.1 * s + s + q.1 < 2 * (r.1 + 1) * s := by nlinarith
            have hlt2 : 2 * (r.1 + 1) * s ≤ 2 * p * s := by
              rw [mul_assoc 2, mul_assoc 2]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hr)
            exact lt_of_lt_of_le hlt1 hlt2
          have hdiv : (2 * r.1 * s + s + q.1) / (2 * s) = r.1 := by
            rw [show 2 * r.1 * s + s + q.1 = (2 * s) * r.1 + (s + q.1) by ring,
              Nat.mul_add_div (by omega : 0 < 2 * s), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (2 * r.1 * s + s + q.1) % (2 * s) = s + q.1 := by
            rw [show 2 * r.1 * s + s + q.1 = (2 * s) * r.1 + (s + q.1) by ring,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hown : P.owner ⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j coin xOther k_lt r q⟩ =
              true := by
            dsimp only [P, directSumPrivProto]
            simp only [hlt2ps, ↓reduceIte, hs_pos, hmod]
            exact decide_eq_true (by omega)
          have hτ := (P.toDinur.evalRun_eq_iff (pairInputs x y) rAll τ).mp rfl 1
            ⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j coin xOther k_lt r q⟩
            (by simp [TwoPartyPrivProto.toDinur, hown])
          dsimp only [TwoPartyPrivProto.toDinur, pairInputs] at hτ
          simp only [hown, ↓reduceDIte] at hτ
          change τ ⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j coin xOther k_lt r q⟩ =
            P.stepB ⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j coin xOther k_lt r q⟩ y _ _ at hτ
          rw [hτ]
          have hrB_heq : rAll 1 ≍ k_gt := by
            dsimp only [rAll]
            simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceDIte]
            exact cast_heq _ _
          have hcast_type : ∀ {α β : Type} (h : α = β) (m : α), cast h m ≍ m := by
            intro α β h m; subst h; rfl
          have heqrec_type : ∀ {α : Type} {a b : α} (F : α → Type) (m : F a) (h : a = b),
              (h ▸ m) ≍ m := by
            intro α a b F m h; subst h; rfl
          have hcongr_B : ∀ {r_val : Nat} (h1 : r_val < p) {rem_val : Nat} (h2 : rem_val - s < s)
              (kgt' : {i : Fin m // j < i} → Fin n) (msgA : Fin s → Bool),
              r_val = r.1 → rem_val = s + q.1 → kgt' = k_gt →
              msgA = Q.stepAFwd r j x coin
                (runFwdRange Q r xAll yAll coin 0 j.1 (runRoundsAux Q xAll yAll coin r.1).2) →
              runFwdRange Q ⟨r_val, h1⟩ (spliceVec j (fun _ => false) xOther)
                (spliceBobViews j y xOther k_lt kgt') coin (j.1 + 1) (m - 1 - j.1)
                (Q.stepBFwd ⟨r_val, h1⟩ j y coin msgA) ⟨rem_val - s, h2⟩ =
                Q.msgMm xAll yAll coin r q := by
            rintro r_val h1 rem_val h2 kgt' msgA rfl hrem rfl rfl
            have hsub : rem_val - s = q.1 := by omega
            have hidxq : (⟨rem_val - s, h2⟩ : Fin s) = q := Fin.ext hsub
            rw [Fin.eta, hidxq]
            change runFwdRange Q r (spliceVec j (fun _ => false) xOther) yAll coin (j.1 + 1)
                (m - 1 - j.1) (Q.stepBFwd r j y coin (Q.stepAFwd r j x coin
                  (runFwdRange Q r xAll yAll coin 0 j.1 (runRoundsAux Q xAll yAll coin r.1).2))) q =
              Q.msgMm xAll yAll coin r q
            have hfwd_eq : runFwdRange Q r (spliceVec j (fun _ => false) xOther) yAll coin
                  (j.1 + 1) (m - 1 - j.1) (Q.stepBFwd r j y coin (Q.stepAFwd r j x coin
                    (runFwdRange Q r xAll yAll coin 0 j.1 (runRoundsAux Q xAll yAll coin r.1).2))) =
                runFwdRange Q r xAll yAll coin 0 m (runRoundsAux Q xAll yAll coin r.1).2 := by
              rw [runFwdRange_split Q r xAll yAll coin j (runRoundsAux Q xAll yAll coin r.1).2]
              simp only [xAll, yAll, spliceVec_at, spliceBobViews_at]
              refine runFwdRange_lt_indep_x Q r _ xAll yAll yAll coin (j.1 + 1) (m - 1 - j.1)
                (fun i h1' _ => ?_) _
              have hji : j < i := Fin.mk_lt_mk.mpr (by omega)
              have hne : i ≠ j := ne_of_gt hji
              exact ⟨by simp [xAll, spliceVec, hne], rfl⟩
            rw [hfwd_eq]
            have hmm_step : (runFwdRange Q r xAll yAll coin 0 m
                (runRoundsAux Q xAll yAll coin r.1).2) q =
                (runRoundsAux Q xAll yAll coin (r.1 + 1)).1 r q := by
              conv_rhs => dsimp only [runRoundsAux]
              simp [r.isLt]
            rw [hmm_step, runRoundsAux_msgMm_eq Q xAll yAll coin r (r.1 + 1) (by omega) r.isLt]
          dsimp only [P, directSumPrivProto]
          simp only [hlt2ps, ↓reduceDIte, hs_pos,
            show s ≤ (2 * r.1 * s + s + q.1) % (2 * s) by rw [hmod]; omega]
          refine hcongr_B _ _ _ _ hdiv hmod
            (eq_of_heq ((hcast_type _ _).trans ((heqrec_type _ _ _).trans hrB_heq))) ?_
          funext q'
          simp only [readSlice, hdiv]
          exact hA q'
        exact ⟨hA, hB⟩
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact ihA r hlt
        · exact (hround_u r heq).1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact ihB r hlt
        · exact (hround_u r heq).2
  obtain ⟨_, hMm⟩ := hprefix p (le_refl p)
  refine ⟨fun r q => hMm r r.isLt q, ?_⟩
  have hown_last : P.owner ⟨2 * p * s, directSum_idxOut_lt Q j coin xOther k_lt⟩ = false := by
    simp [P, directSumPrivProto]
  have hτ_last := (P.toDinur.evalRun_eq_iff (pairInputs x y) rAll τ).mp rfl 0
    ⟨2 * p * s, directSum_idxOut_lt Q j coin xOther k_lt⟩
    (by simp [TwoPartyPrivProto.toDinur, hown_last])
  dsimp only [TwoPartyPrivProto.toDinur, pairInputs] at hτ_last
  simp only [hown_last] at hτ_last
  change τ ⟨2 * p * s, directSum_idxOut_lt Q j coin xOther k_lt⟩ = P.stepA _ x _ _ at hτ_last
  change τ ⟨2 * p * s, directSum_idxOut_lt Q j coin xOther k_lt⟩ = Q.evalOut xAll yAll coin
  rw [hτ_last]
  dsimp only [P, directSumPrivProto, MultiAIPubProto.evalOut]
  simp only [show ¬ (2 * p * s < 2 * p * s) by omega, ↓reduceDIte]
  by_cases hp : p = 0
  · simp [hp, runRoundsAux, xAll]
  · simp only [hp, ↓reduceDIte]
    have hpm1 : p - 1 < p := by omega
    have hmm_last : readSlice (2 * (p - 1) * s + s)
        (Nat.le_of_eq (by
          have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
          calc 2 * (p - 1) * s + s + s = 2 * (p - 1 + 1) * s := by ring
            _ = 2 * p * s := by rw [hp1]))
        (fun j0 => τ ⟨j0.1, Nat.lt_trans j0.2 (directSum_idxOut_lt Q j coin xOther k_lt)⟩) =
        runFwdRange Q ⟨p - 1, hpm1⟩ xAll yAll coin 0 m
          (runRoundsAux Q xAll yAll coin (p - 1)).2 := by
      funext q'
      have h1 := hMm ⟨p - 1, hpm1⟩ hpm1 q'
      have h2 := runRoundsAux_msgMm_eq Q xAll yAll coin ⟨p - 1, hpm1⟩ p (by omega) (le_refl p)
      rw [← h2] at h1
      change τ ⟨2 * (p - 1) * s + s + q'.1, directSum_idxB_lt Q j coin xOther k_lt ⟨p - 1, hpm1⟩ q'⟩ =
        _ at h1
      have hstep : (runRoundsAux Q xAll yAll coin p).1 ⟨p - 1, hpm1⟩ q' =
          runFwdRange Q ⟨p - 1, hpm1⟩ xAll yAll coin 0 m
            (runRoundsAux Q xAll yAll coin (p - 1)).2 q' := by
        refine (congrFun (congrFun (congrArg Prod.fst (congrArg (runRoundsAux Q xAll yAll coin)
          (show p = (p - 1) + 1 by omega))) ⟨p - 1, hpm1⟩) q').trans ?_
        dsimp only [runRoundsAux]; simp [hpm1]
      exact h1.trans hstep
    have hfinal : (runRoundsAux Q xAll yAll coin (p - 1 + 1)).2 =
        runBackDown Q ⟨p - 1, hpm1⟩ xAll coin m
          (runFwdRange Q ⟨p - 1, hpm1⟩ xAll yAll coin 0 m (runRoundsAux Q xAll yAll coin (p - 1)).2) := by
      dsimp only [runRoundsAux]; simp [hpm1]
    refine congrArg (Q.outA0 (spliceVec j x xOther ⟨0, NeZero.pos m⟩) coin) ?_
    exact (congrArg (runBackDown Q ⟨p - 1, hpm1⟩ (spliceVec j x xOther) coin m) hmm_last).trans
      (hfinal.symm.trans (congrArg (fun t => (runRoundsAux Q xAll yAll coin t).2)
        (show p - 1 + 1 = p by omega)))

/-- Under `directSumProto Q j`, Bob's transcript bits determine `Q.msgMm` bijectively. -/
def directSumBobEquiv {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m)
    (r' : (directSumProto Q j).PubCoin) :
    (BobBitIdx ((directSumProto Q j).priv r') → Bool) ≃ (Fin p → Fin s → Bool) where
  toFun b r q :=
    b ⟨⟨2 * r.1 * s + s + q.1, directSum_idxB_lt Q j r'.1 r'.2.1 r'.2.2 r q⟩, by
      have hr := r.isLt; have q_lt := q.isLt
      have hs : 0 < s := Nat.pos_of_ne_zero (fun hs0 => by subst hs0; exact Fin.elim0 q)
      have hlt : 2 * r.1 * s + s + q.1 < 2 * p * s := by
        have hlt1 : 2 * r.1 * s + s + q.1 < 2 * (r.1 + 1) * s := by nlinarith
        have hlt2 : 2 * (r.1 + 1) * s ≤ 2 * p * s := by
          rw [mul_assoc 2, mul_assoc 2]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hr)
        omega
      have hmod : (2 * r.1 * s + s + q.1) % (2 * s) = s + q.1 := by
        rw [show 2 * r.1 * s + s + q.1 = (2 * s) * r.1 + (s + q.1) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp only [directSumProto, directSumPrivProto]
      simp only [hlt, ↓reduceIte, hs, hmod]
      exact decide_eq_true (by omega)⟩
  invFun mm i :=
    have hi := i.2
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      dsimp only [directSumProto, directSumPrivProto] at hi
      simp [hs0] at hi
    have hlt : i.1.1 < 2 * p * s := by
      dsimp only [directSumProto, directSumPrivProto] at hi
      by_contra hge
      simp [hge] at hi
    let r_nat := i.1.1 / (2 * s)
    let rem := i.1.1 % (2 * s)
    have hr_lt : r_nat < p :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mpr
        (by rw [show p * (2 * s) = 2 * p * s by ring]; exact hlt)
    have hge_s : s ≤ rem := by
      dsimp only [directSumProto, directSumPrivProto] at hi
      simp only [hlt, ↓reduceIte, hs_pos] at hi
      exact of_decide_eq_true hi
    have hrem_lt : rem < 2 * s := Nat.mod_lt _ (by omega)
    mm ⟨r_nat, hr_lt⟩ ⟨rem - s, by omega⟩
  left_inv b := by
    funext ⟨t, ht⟩
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      dsimp only [directSumProto, directSumPrivProto] at ht
      simp [hs0] at ht
    have hlt : t.1 < 2 * p * s := by
      dsimp only [directSumProto, directSumPrivProto] at ht
      by_contra hge
      simp [hge] at ht
    have hge_s : s ≤ t.1 % (2 * s) := by
      dsimp only [directSumProto, directSumPrivProto] at ht
      simp only [hlt, ↓reduceIte, hs_pos] at ht
      exact of_decide_eq_true ht
    have heq_idx : 2 * (t.1 / (2 * s)) * s + s + (t.1 % (2 * s) - s) = t.1 := by
      have h1 : 2 * (t.1 / (2 * s)) * s + s + (t.1 % (2 * s) - s) =
          (2 * s) * (t.1 / (2 * s)) + t.1 % (2 * s) := by
        have h2s : 2 * (t.1 / (2 * s)) * s = (2 * s) * (t.1 / (2 * s)) := by ring
        omega
      exact h1.trans (Nat.div_add_mod t.1 (2 * s))
    dsimp only
    congr 1
    exact Subtype.ext (Fin.ext heq_idx)
  right_inv mm := by
    funext r q
    have hs : 0 < s := Nat.pos_of_ne_zero (fun hs0 => by subst hs0; exact Fin.elim0 q)
    have hdiv : (2 * r.1 * s + s + q.1) / (2 * s) = r.1 := by
      rw [show 2 * r.1 * s + s + q.1 = (2 * s) * r.1 + (s + q.1) by ring,
        Nat.mul_add_div (by omega : 0 < 2 * s), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (2 * r.1 * s + s + q.1) % (2 * s) = s + q.1 := by
      rw [show 2 * r.1 * s + s + q.1 = (2 * s) * r.1 + (s + q.1) by ring,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    congr 1
    · exact Fin.ext hdiv
    · refine Fin.ext ?_; dsimp only; rw [hmod]; omega

private def directSumBCoins {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m) (coin : Q.Coin)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool) (k_lt : {i : Fin m // i < j} → Fin n)
    (k_gt : {i : Fin m // j < i} → Fin n) :
    ∀ i : Fin 2, (directSumPrivProto Q j coin xOther k_lt).toDinur.PrivCoin i :=
  fun i => if h : i.1 = 0 then
    cast (by simp [TwoPartyPrivProto.toDinur, directSumPrivProto, h]) ()
  else
    cast (by simp [TwoPartyPrivProto.toDinur, directSumPrivProto, h]) k_gt

/-- Worst-case error preservation in `Theorem 3.2`: if `Q.SolvesWithErr ε`, then every coordinate
protocol `directSumProto Q j` has worst-case error at most `ε` on `AI_n`. -/
theorem directSumProto_worstCase_err {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) {ε : ℝ} (hQ : Q.SolvesWithErr ε) (j : Fin m) :
    ∀ x k c,
      ∑ r' : (directSumProto Q j).PubCoin, (directSumProto Q j).pubDist.p r' *
        probEvent (((directSumProto Q j).priv r').transcriptDist x (bobView x k c))
          (fun τ => ((directSumProto Q j).priv r').out τ ≠ aiFn x k c) ≤ ε := by
  classical
  intro x k c
  change (∑ r' : Q.Coin × ({i : Fin m // i ≠ j} → Fin n → Bool) × ({i : Fin m // i < j} → Fin n),
      (prodProbDist Q.coinDist
        (prodProbDist (unifProbDist ({i : Fin m // i ≠ j} → Fin n → Bool))
          (unifProbDist ({i : Fin m // i < j} → Fin n)))).p r' *
      probEvent ((directSumPrivProto Q j r'.1 r'.2.1 r'.2.2).transcriptDist x (bobView x k c))
        (fun τ => (directSumPrivProto Q j r'.1 r'.2.1 r'.2.2).out τ ≠ aiFn x k c)) ≤ ε
  unfold prodProbDist
  rw [Fintype.sum_prod_type]; dsimp only
  have hterm : ∀ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
      ∀ k_lt : {i : Fin m // i < j} → Fin n,
      ∀ k_gt : {i : Fin m // j < i} → Fin n,
      (∑ coin : Q.Coin, Q.coinDist.p coin *
        (if ((directSumPrivProto Q j coin xOther k_lt).out
            ((directSumPrivProto Q j coin xOther k_lt).toDinur.evalRun
              (pairInputs x (bobView x k c))
              (directSumBCoins Q j coin xOther k_lt k_gt))) ≠ aiFn x k c
         then (1 : ℝ) else 0)) ≤ ε := by
    intro xOther k_lt k_gt
    have hev : ∀ coin : Q.Coin,
        ((directSumPrivProto Q j coin xOther k_lt).out
            ((directSumPrivProto Q j coin xOther k_lt).toDinur.evalRun
              (pairInputs x (bobView x k c))
              (directSumBCoins Q j coin xOther k_lt k_gt)) ≠ aiFn x k c) ↔
          (Q.evalOut (spliceVec j x xOther)
            (fun i => bobView (spliceVec j x xOther i)
              (spliceKVec j k k_lt k_gt i) (spliceCVec j c xOther k_lt k_gt i)) coin ≠
            multiAIFn (spliceVec j x xOther) (spliceKVec j k k_lt k_gt)
              (spliceCVec j c xOther k_lt k_gt)) := fun coin => by
      have hout := (directSumPrivProto_evalRun_eq Q j coin xOther k_lt k_gt x (bobView x k c)).2
      change (directSumPrivProto Q j coin xOther k_lt).out
          ((directSumPrivProto Q j coin xOther k_lt).toDinur.evalRun
            (pairInputs x (bobView x k c))
            (directSumBCoins Q j coin xOther k_lt k_gt)) = _ at hout
      rw [hout, spliceBobViews_eq]
      have hmulti := multiAIFn_eq_coord j (spliceVec j x xOther) (spliceKVec j k k_lt k_gt)
        (spliceCVec j c xOther k_lt k_gt) (fun i hij => by
          dsimp only [spliceVec, spliceKVec, spliceCVec]
          by_cases hlt : i < j
          · simp [hlt, hij]
          · have hgt : j < i := lt_of_le_of_ne (Fin.not_lt.mp hlt) hij.symm
            simp [hlt, hgt, hij])
      rw [hmulti, spliceVec_at]
      simp [spliceKVec, spliceCVec]
    calc ∑ coin : Q.Coin, Q.coinDist.p coin *
          (if ((directSumPrivProto Q j coin xOther k_lt).out _) ≠ aiFn x k c then 1 else 0)
        = probEvent Q.coinDist (fun coin =>
            Q.evalOut (spliceVec j x xOther)
              (fun i => bobView (spliceVec j x xOther i)
                (spliceKVec j k k_lt k_gt i) (spliceCVec j c xOther k_lt k_gt i)) coin ≠
              multiAIFn (spliceVec j x xOther) (spliceKVec j k k_lt k_gt)
                (spliceCVec j c xOther k_lt k_gt)) := by
          unfold probEvent
          refine Finset.sum_congr rfl fun coin _ => ?_
          by_cases h : (directSumPrivProto Q j coin xOther k_lt).out
              ((directSumPrivProto Q j coin xOther k_lt).toDinur.evalRun
                (pairInputs x (bobView x k c)) (directSumBCoins Q j coin xOther k_lt k_gt)) ≠
              aiFn x k c
          · have h' := (hev coin).mp h; simp [h, h']
          · have h' := mt (hev coin).mpr h; simp [h, h']
      _ ≤ ε := hQ (spliceVec j x xOther) (spliceKVec j k k_lt k_gt)
          (spliceCVec j c xOther k_lt k_gt)
  -- Express `probEvent (transcriptDist ...)` via `coinB = unifProbDist k_gt`.
  have hprob : ∀ coin : Q.Coin, ∀ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
      ∀ k_lt : {i : Fin m // i < j} → Fin n,
      probEvent ((directSumPrivProto Q j coin xOther k_lt).transcriptDist x (bobView x k c))
        (fun τ => (directSumPrivProto Q j coin xOther k_lt).out τ ≠ aiFn x k c) =
      ∑ k_gt : {i : Fin m // j < i} → Fin n,
        (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt *
          if (directSumPrivProto Q j coin xOther k_lt).out
              ((directSumPrivProto Q j coin xOther k_lt).toDinur.evalRun
                (pairInputs x (bobView x k c))
                (directSumBCoins Q j coin xOther k_lt k_gt)) ≠ aiFn x k c
          then 1 else 0 := fun coin xOther k_lt => by
    let P := directSumPrivProto Q j coin xOther k_lt
    unfold probEvent TwoPartyPrivProto.transcriptDist PrivCoinProtocol.transcriptDist
      mapProbDist piProbDist
    dsimp only
    let e : (∀ i : Fin 2, P.toDinur.PrivCoin i) ≃ ({i : Fin m // j < i} → Fin n) :=
      { toFun := fun rAll => cast (by simp [P, TwoPartyPrivProto.toDinur, directSumPrivProto]) (rAll 1)
        invFun := directSumBCoins Q j coin xOther k_lt
        left_inv := fun rAll => by
          funext i
          cases i using Fin.cases with
          | zero => exact PUnit.ext _ _
          | succ k0 =>
            have hk0 : k0 = 0 := Fin.eq_zero k0
            subst hk0
            dsimp only [directSumBCoins]
            simp
        right_inv := fun _ => by dsimp only [directSumBCoins]; simp }
    rw [← e.sum_comp (fun k_gt : {i : Fin m // j < i} → Fin n => _)]
    let eval : (∀ i : Fin 2, P.toDinur.PrivCoin i) → (Fin P.C → Bool) :=
      fun rAll => P.toDinur.evalRun (pairInputs x (bobView x k c)) rAll
    have hsum_all : (∑ τ : Fin P.C → Bool,
        if P.out τ ≠ aiFn x k c then
          ∑ rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i,
            if eval rAll = τ then ∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i) else 0
        else 0) =
        ∑ rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i,
          (∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i)) *
            if P.out (eval rAll) ≠ aiFn x k c then 1 else 0 := by
      have h1 : ∀ τ : Fin P.C → Bool,
          (if P.out τ ≠ aiFn x k c then
            ∑ rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i,
              if eval rAll = τ then ∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i) else 0
          else 0) =
          ∑ rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i,
            if τ = eval rAll ∧ P.out (eval rAll) ≠ aiFn x k c then
              ∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i) else 0 := fun τ => by
        by_cases hτ : P.out τ ≠ aiFn x k c
        · simp only [eq_true hτ, ↓reduceIte]
          refine Finset.sum_congr rfl fun rAll _ => ?_
          by_cases he : τ = eval rAll
          · have h2' : P.out (eval rAll) ≠ aiFn x k c := by rw [← he]; exact hτ
            simp only [eq_true he.symm, eq_true he, eq_true h2', and_self, ↓reduceIte]
          · have h1' : eval rAll ≠ τ := Ne.symm he
            simp only [eq_false h1', eq_false he, false_and, ↓reduceIte]
        · simp only [eq_false hτ, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun rAll _ => ?_
          by_cases he : τ = eval rAll
          · subst he
            simp only [eq_false hτ, and_false, ↓reduceIte]
          · simp only [eq_false he, false_and, ↓reduceIte]
      refine (Finset.sum_congr rfl fun τ _ => h1 τ).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rAll _ => ?_
      by_cases ho : P.out (eval rAll) ≠ aiFn x k c
      · have ht : ∀ τ : Fin P.C → Bool,
            (if τ = eval rAll ∧ P.out (eval rAll) ≠ aiFn x k c then
              ∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i) else 0) =
            if τ = eval rAll then
              ∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i) else 0 := fun τ => by
          by_cases he : τ = eval rAll
          · simp only [eq_true he, eq_true ho, and_self, ↓reduceIte]
          · simp only [eq_false he, false_and, ↓reduceIte]
        simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [eq_true ho, ↓reduceIte, mul_one]
      · simp only [eq_false ho, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun τ _ => by simp only [and_false, ↓reduceIte]
    refine hsum_all.trans ?_
    refine Finset.sum_congr rfl fun rAll _ => ?_
    rw [Fin.prod_univ_two]
    have h0 : (P.toDinur.coinDist 0).p (rAll 0) = 1 := by
      rw [toDinur_coinDist_zero_p P (rAll 0)]
      simp [P, directSumPrivProto, diracProbDist]
    have h1c : (P.toDinur.coinDist 1).p (rAll 1) =
        (unifProbDist ({i : Fin m // j < i} → Fin n)).p (e rAll) := by
      have hr1 : e rAll = rAll 1 := rfl
      rw [hr1, toDinur_coinDist_one_p P (rAll 1)]
      rfl
    rw [h0, one_mul, h1c]
    have he1 : rAll = e.symm (e rAll) := (e.symm_apply_apply rAll).symm
    conv_lhs => rhs; rw [he1]
    rfl
  -- Sum over `(xOther, k_lt, k_gt)` and push `coin` innermost.
  have hrewrite : (∑ coin : Q.Coin, ∑ zk : ({i : Fin m // i ≠ j} → Fin n → Bool) ×
        ({i : Fin m // i < j} → Fin n),
        Q.coinDist.p coin * ((unifProbDist _).p zk.1 * (unifProbDist _).p zk.2) *
          probEvent ((directSumPrivProto Q j coin zk.1 zk.2).transcriptDist x (bobView x k c))
            (fun τ => (directSumPrivProto Q j coin zk.1 zk.2).out τ ≠ aiFn x k c)) =
      ∑ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
      ∑ k_lt : {i : Fin m // i < j} → Fin n,
      ∑ k_gt : {i : Fin m // j < i} → Fin n,
        (unifProbDist ({i : Fin m // i ≠ j} → Fin n → Bool)).p xOther *
        (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
        (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt *
        ∑ coin : Q.Coin, Q.coinDist.p coin *
          if (directSumPrivProto Q j coin xOther k_lt).out
              ((directSumPrivProto Q j coin xOther k_lt).toDinur.evalRun
                (pairInputs x (bobView x k c))
                (directSumBCoins Q j coin xOther k_lt k_gt)) ≠ aiFn x k c
          then 1 else 0 := by
    have hexp : ∀ coin : Q.Coin,
        (∑ zk : ({i : Fin m // i ≠ j} → Fin n → Bool) × ({i : Fin m // i < j} → Fin n),
          Q.coinDist.p coin * ((unifProbDist _).p zk.1 * (unifProbDist _).p zk.2) *
            probEvent ((directSumPrivProto Q j coin zk.1 zk.2).transcriptDist x (bobView x k c))
              (fun τ => (directSumPrivProto Q j coin zk.1 zk.2).out τ ≠ aiFn x k c)) =
        ∑ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
        ∑ k_lt : {i : Fin m // i < j} → Fin n,
        ∑ k_gt : {i : Fin m // j < i} → Fin n,
          (unifProbDist _).p xOther * (unifProbDist _).p k_lt * (unifProbDist _).p k_gt *
            (Q.coinDist.p coin *
              if (directSumPrivProto Q j coin xOther k_lt).out
                  ((directSumPrivProto Q j coin xOther k_lt).toDinur.evalRun
                    (pairInputs x (bobView x k c))
                    (directSumBCoins Q j coin xOther k_lt k_gt)) ≠ aiFn x k c
              then 1 else 0) := fun coin => by
      rw [Fintype.sum_prod_type]; dsimp only
      refine Finset.sum_congr rfl fun xOther _ => Finset.sum_congr rfl fun k_lt _ => ?_
      rw [hprob coin xOther k_lt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k_gt _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xOther _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k_lt _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k_gt _ => ?_
    rw [Finset.mul_sum]
  rw [hrewrite]
  have h1 : ∀ xOther k_lt k_gt,
      (unifProbDist ({i : Fin m // i ≠ j} → Fin n → Bool)).p xOther *
      (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
      (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt *
      (∑ coin : Q.Coin, Q.coinDist.p coin *
        if (directSumPrivProto Q j coin xOther k_lt).out
            ((directSumPrivProto Q j coin xOther k_lt).toDinur.evalRun
              (pairInputs x (bobView x k c))
              (directSumBCoins Q j coin xOther k_lt k_gt)) ≠ aiFn x k c
        then 1 else 0) ≤
      (unifProbDist ({i : Fin m // i ≠ j} → Fin n → Bool)).p xOther *
      (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
      (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt * ε := fun xOther k_lt k_gt =>
    mul_le_mul_of_nonneg_left (hterm xOther k_lt k_gt)
      (mul_nonneg (mul_nonneg ((unifProbDist _).nonneg _) ((unifProbDist _).nonneg _))
        ((unifProbDist _).nonneg _))
  calc ∑ xOther, ∑ k_lt, ∑ k_gt, _
      ≤ ∑ xOther, ∑ k_lt, ∑ k_gt,
          (unifProbDist ({i : Fin m // i ≠ j} → Fin n → Bool)).p xOther *
          (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
          (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt * ε :=
        Finset.sum_le_sum fun xOther _ => Finset.sum_le_sum fun k_lt _ =>
          Finset.sum_le_sum fun k_gt _ => h1 xOther k_lt k_gt
    _ = ε := by
        have hs3 : ∀ (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
            (k_lt : {i : Fin m // i < j} → Fin n),
            (∑ k_gt : {i : Fin m // j < i} → Fin n,
              (unifProbDist _).p xOther * (unifProbDist _).p k_lt *
                (unifProbDist _).p k_gt * ε) =
            (unifProbDist _).p xOther * (unifProbDist _).p k_lt * ε := fun xOther k_lt => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, (unifProbDist _).sum_one, mul_one]
        have hs2 : ∀ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
            (∑ k_lt : {i : Fin m // i < j} → Fin n,
              (unifProbDist _).p xOther * (unifProbDist _).p k_lt * ε) =
            (unifProbDist _).p xOther * ε := fun xOther => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, (unifProbDist _).sum_one, mul_one]
        simp_rw [hs3, hs2, ← Finset.sum_mul, (unifProbDist _).sum_one, one_mul]

/-- Canonical equivalence splitting `Fin m → Fin n → Bool` at coordinate `j`. -/
private def splitXEquiv {m n : Nat} (j : Fin m) :
    ((Fin n → Bool) × ({i : Fin m // i ≠ j} → Fin n → Bool)) ≃ (Fin m → Fin n → Bool) where
  toFun := fun ⟨xj, xOther⟩ => spliceVec j xj xOther
  invFun x := (x j, fun i => x i.1)
  left_inv := fun ⟨xj, xOther⟩ =>
    Prod.ext (by simp [spliceVec]) (funext fun ⟨i, hi⟩ => by simp [spliceVec, hi])
  right_inv x := by
    funext i
    dsimp only [spliceVec]
    split_ifs with h
    · subst h; rfl
    · rfl

/-- Canonical equivalence splitting `Fin m → Fin n` at coordinate `j` into `(k_j, k_lt, k_gt)`. -/
private def splitKEquiv {m n : Nat} (j : Fin m) :
    (Fin n × ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n)) ≃
      (Fin m → Fin n) where
  toFun := fun ⟨kj, klt, kgt⟩ => spliceKVec j kj klt kgt
  invFun k := (k j, fun i => k i.1, fun i => k i.1)
  left_inv := fun ⟨kj, klt, kgt⟩ => by
    refine Prod.ext ?_ (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_))
    · simp [spliceKVec]
    · simp [spliceKVec, hi]
    · simp [spliceKVec, hi, lt_asymm hi]
  right_inv k := by
    funext i
    dsimp only [spliceKVec]
    by_cases hlt : i < j
    · simp [hlt]
    · by_cases hgt : j < i
      · simp [hlt, hgt]
      · have heq : i = j := le_antisymm (Fin.not_lt.mp hgt) (Fin.not_lt.mp hlt)
        subst heq; simp

private theorem sum_splitKEquiv {m n : Nat} (j : Fin m) (f : (Fin m → Fin n) → ℝ) :
    ∑ k : Fin m → Fin n, f k =
      ∑ kj : Fin n, ∑ pk : ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n),
        f (spliceKVec j kj pk.1 pk.2) := by
  rw [← (splitKEquiv j).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Canonical equivalence between `Fin l → Fin n` and `{i : Fin m // i.1 < l} → Fin n` for
`l ≤ m`. -/
private def prefixKEquiv {m n l : Nat} (hl : l ≤ m) :
    ({i : Fin m // i.1 < l} → Fin n) ≃ (Fin l → Fin n) where
  toFun f idx := f ⟨⟨idx.1, lt_of_lt_of_le idx.2 hl⟩, idx.2⟩
  invFun g i := g ⟨i.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def succKEquiv {m n : Nat} (j : Fin m) :
    (({i : Fin m // i < j} → Fin n) × Fin n) ≃ (Fin (j.1 + 1) → Fin n) where
  toFun p idx :=
    if h : idx.1 < j.1 then p.1 ⟨⟨idx.1, lt_trans h j.isLt⟩, h⟩ else p.2
  invFun u :=
    (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩, u ⟨j.1, Nat.lt_succ_self j.1⟩)
  left_inv := fun ⟨k_lt, kj⟩ => by
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) ?_
    · have hij : i.1 < j.1 := hi
      simp [hij]
    · simp
  right_inv u := by
    funext ⟨idx, hidx⟩
    by_cases h : idx < j.1
    · simp [h]
    · have heq : idx = j.1 := by omega
      subst heq
      simp

/-- Prefix conditional entropy of `M_m` given `(k_{0..l-1})` under fixed `(x, coin)`. -/
noncomputable def prefixMmJoint {m n p s : Nat} [NeZero n]
    (Q : MultiAIPubProto m n p s) (x : Fin m → Fin n → Bool) (coin : Q.Coin)
    (l : Nat) (hl : l ≤ m) :
    ProbDist ((Fin p → Fin s → Bool) × (Fin l → Fin n)) :=
  mapProbDist
    (fun k : Fin m → Fin n =>
      (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin,
       fun i : Fin l => k ⟨i.1, lt_of_lt_of_le i.2 hl⟩))
    (unifProbDist (Fin m → Fin n))

private noncomputable def aiEasyBobDist (n : Nat) [NeZero n] :
    ProbDist ((Fin n → Bool) × BobView n) := by
  classical
  exact mapProbDist (fun z : (Fin n → Bool) × Fin n × Bool => (z.1, bobView z.1 z.2.1 z.2.2))
    (aiEasyDist n)

private theorem aiEasyBobDist_p {n : Nat} [NeZero n] (x : Fin n → Bool) (y : BobView n) :
    (aiEasyBobDist n).p (x, y) =
      if y = bobView x y.1 (x y.1) then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0 := by
  classical
  unfold aiEasyBobDist mapProbDist; dsimp only
  rw [Fintype.sum_prod_type]; dsimp only
  have hx : ∀ x' : Fin n → Bool,
      (∑ kc : Fin n × Bool,
        if (x', bobView x' kc.1 kc.2) = (x, y) then (aiEasyDist n).p (x', kc) else 0) =
      if x' = x then
        (if y = bobView x y.1 (x y.1) then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) else 0 := fun x' => by
    by_cases hx' : x' = x
    · subst hx'
      rw [Fintype.sum_prod_type]; dsimp only
      have hk : ∀ k : Fin n,
          (∑ c : Bool,
            if (x', bobView x' k c) = (x', y) then (aiEasyDist n).p (x', k, c) else 0) =
          if k = y.1 then
            (if y = bobView x' y.1 (x' y.1) then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) else 0 :=
        fun k => by
          by_cases hk' : k = y.1
          · subst hk'
            have hc : ∀ c : Bool,
                (if (x', bobView x' y.1 c) = (x', y) then (aiEasyDist n).p (x', y.1, c) else 0) =
                if c = y.2.2 then
                  (if y = bobView x' y.1 (x' y.1) then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) else 0 :=
              fun c => by
                by_cases hcc : c = y.2.2
                · subst hcc
                  by_cases hy : y = bobView x' y.1 (x' y.1)
                  · have hy2 : y = bobView x' y.1 y.2.2 := by
                      conv_lhs => rw [hy]
                      have : x' y.1 = (bobView x' y.1 (x' y.1)).2.2 := rfl
                      rw [← hy] at this
                      rw [this]
                    have heq : (x', bobView x' y.1 y.2.2) = (x', y) := by rw [← hy2]
                    have hxbit : x' y.1 = y.2.2 := by
                      have := congrArg (fun b : BobView n => b.2.2) hy
                      exact this.symm
                    simp only [heq, hxbit, aiEasyDist, ↓reduceIte]
                    by_cases h : y = bobView x' y.1 y.2.2
                    · simp only [eq_true h, ↓reduceIte]
                    · exact absurd hy2 h
                  · by_cases heq : bobView x' y.1 y.2.2 = y
                    · have hbit : x' y.1 ≠ y.2.2 := fun h =>
                        hy (heq.symm.trans (congrArg (bobView x' y.1) h.symm))
                      have h1 : (x', bobView x' y.1 y.2.2) = (x', y) := Prod.ext rfl heq
                      simp only [h1, ↓reduceIte, aiEasyDist, eq_false hbit, eq_false hy]
                    · have h1 : (x', bobView x' y.1 y.2.2) ≠ (x', y) := fun h =>
                        heq (congrArg Prod.snd h)
                      simp [h1, hy]
                · have hne : (x', bobView x' y.1 c) ≠ (x', y) := fun h =>
                    hcc (congrArg (fun b : BobView n => b.2.2) (congrArg Prod.snd h))
                  simp [hcc, hne]
            simp_rw [hc, Finset.sum_ite_eq', Finset.mem_univ]
          · have hne : ∀ c : Bool, (x', bobView x' k c) ≠ (x', y) := fun c h =>
              hk' (congrArg Sigma.fst (congrArg Prod.snd h))
            simp [hk', hne]
      simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ]
    · have hne : ∀ kc : Fin n × Bool, (x', bobView x' kc.1 kc.2) ≠ (x, y) := fun kc h =>
        hx' (congrArg Prod.fst h)
      simp [hx', hne]
  simp_rw [hx, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]

private theorem bobView_easy_inj {n : Nat} (x : Fin n → Bool) :
    Function.Injective (fun k : Fin n => bobView x k (x k)) := fun _ _ h =>
  (bobView_eq_iff.mp h).1

private theorem bobView_pair_inj {n : Nat} (x : Fin n → Bool) :
    Function.Injective (fun kc : Fin n × Bool => bobView x kc.1 kc.2) := fun _ _ h =>
  let h' := bobView_eq_iff.mp h
  Prod.ext h'.1 h'.2.1

private theorem aiEasyBobDist_fst_p {n : Nat} [NeZero n] (x : Fin n → Bool) :
    ∑ y : BobView n, (aiEasyBobDist n).p (x, y) = ((2 : ℝ) ^ n)⁻¹ := by
  classical
  simp_rw [aiEasyBobDist_p]
  have hpart : (∑ y : BobView n, if y = bobView x y.1 (x y.1) then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) =
      ∑ k : Fin n, ∑ y : BobView n,
        if y = bobView x k (x k) then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = bobView x y.1 (x y.1)
    · have hif : ∀ k : Fin n,
          (if y = bobView x k (x k) then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) =
          if k = y.1 then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0 := fun k => by
        by_cases hk : k = y.1
        · subst hk; simp [← hy]
        · have hne : y ≠ bobView x k (x k) := fun h => hk (congrArg Sigma.fst h).symm
          simp [hk, hne]
      simp_rw [hif, Finset.sum_ite_eq', Finset.mem_univ]
    · have hne : ∀ k : Fin n, y ≠ bobView x k (x k) := fun k h => by
        subst h; exact hy rfl
      simp only [hy, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => by split_ifs with h; exact absurd h (hne k); rfl
  rw [hpart]
  simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hn.ne', h2]

private theorem icostBPriv_eq_protoJointTYX_bob {n : Nat} [NeZero n]
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool) :
    icostBPriv P (aiEasyDist n) = condMutualInfo2 (protoJointTYX P (aiEasyBobDist n)) := by
  classical
  unfold icostBPriv condMutualInfo2
  have hsnd1 : ∀ x : Fin n → Bool,
      (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x = ((2 : ℝ) ^ n)⁻¹ := fun x => by
    unfold sndMarginal aiJointKCTX aiJointFull jointProbDist; dsimp only
    rw [Fintype.sum_prod_type]; dsimp only
    rw [Finset.sum_comm]
    have hk : ∀ k : Fin n, ∑ c : Bool, ∑ t : Fin P.C → Bool,
        (aiEasyDist n).p (x, k, c) * (P.transcriptDist x (bobView x k c)).p t =
        ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ := fun k => by
      rw [Fintype.sum_bool]
      have hterm : ∀ c : Bool, ∑ t : Fin P.C → Bool,
          (aiEasyDist n).p (x, k, c) * (P.transcriptDist x (bobView x k c)).p t =
          (aiEasyDist n).p (x, k, c) := fun c => by
        rw [← Finset.mul_sum, (P.transcriptDist x (bobView x k c)).sum_one, mul_one]
      rw [hterm true, hterm false]
      cases hxk : x k <;> simp [aiEasyDist, hxk]
    have hprod : (∑ kc : Fin n × Bool, ∑ t : Fin P.C → Bool,
        (aiEasyDist n).p (x, kc) * (P.transcriptDist x (bobView x kc.1 kc.2)).p t) =
        ∑ k : Fin n, ∑ c : Bool, ∑ t : Fin P.C → Bool,
          (aiEasyDist n).p (x, k, c) * (P.transcriptDist x (bobView x k c)).p t := by
      rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, hprod]
    simp_rw [hk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hn.ne', h2]
  have hsnd2 : ∀ x : Fin n → Bool,
      (sndMarginal (protoJointTYX P (aiEasyBobDist n))).p x = ((2 : ℝ) ^ n)⁻¹ := fun x => by
    unfold sndMarginal protoJointTYX jointProbDist; dsimp only
    rw [Fintype.sum_prod_type]; dsimp only
    rw [Finset.sum_comm]
    have hy : ∀ y : BobView n, ∑ t : Fin P.C → Bool,
        (aiEasyBobDist n).p (x, y) * (P.transcriptDist x y).p t = (aiEasyBobDist n).p (x, y) := fun y => by
      rw [← Finset.mul_sum, (P.transcriptDist x y).sum_one, mul_one]
    simp_rw [hy]
    exact aiEasyBobDist_fst_p x
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsnd1 x, hsnd2 x]
  congr 1
  have hx1 : 0 < (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x := by
    rw [hsnd1 x]; positivity
  have hx2 : 0 < (sndMarginal (protoJointTYX P (aiEasyBobDist n))).p x := by
    rw [hsnd2 x]; positivity
  have hmap : condFst (protoJointTYX P (aiEasyBobDist n)) x =
      mapProbDist (fun t_kc : (Fin P.C → Bool) × (Fin n × Bool) =>
          (t_kc.1, bobView x t_kc.2.1 t_kc.2.2))
        (swapProbDist (condFst (aiJointKCTX P (aiEasyDist n)) x)) := by
    ext ⟨t, y⟩
    rw [condFst_p_of_pos _ hx2, hsnd2 x]
    unfold mapProbDist swapProbDist protoJointTYX jointProbDist; dsimp only
    rw [Fintype.sum_prod_type]; dsimp only
    have ht' : ∀ t' : Fin P.C → Bool, (∑ kc : Fin n × Bool,
        if (t', bobView x kc.1 kc.2) = (t, y) then
          (condFst (aiJointKCTX P (aiEasyDist n)) x).p (kc, t') else 0) =
        if t' = t then ∑ kc : Fin n × Bool,
          if bobView x kc.1 kc.2 = y then
            (condFst (aiJointKCTX P (aiEasyDist n)) x).p (kc, t') else 0 else 0 := fun t' => by
      by_cases ht'' : t' = t
      · subst ht''; simp
      · have hne : ∀ kc : Fin n × Bool, (t', bobView x kc.1 kc.2) ≠ (t, y) := fun kc h =>
          ht'' (congrArg Prod.fst h)
        simp [ht'', hne]
    simp_rw [ht', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hcf : ∀ kc : Fin n × Bool,
        (condFst (aiJointKCTX P (aiEasyDist n)) x).p (kc, t) =
          ((2 : ℝ) ^ n)⁻¹⁻¹ * ((aiEasyDist n).p (x, kc) *
            (P.transcriptDist x (bobView x kc.1 kc.2)).p t) := fun kc => by
      rw [condFst_p_of_pos _ hx1, hsnd1 x, div_eq_inv_mul]
      rfl
    have hcf' : ∀ kc : Fin n × Bool,
        (if bobView x kc.1 kc.2 = y then
          (condFst (aiJointKCTX P (aiEasyDist n)) x).p (kc, t) else 0) =
        ((2 : ℝ) ^ n)⁻¹⁻¹ * (if bobView x kc.1 kc.2 = y then
          (aiEasyDist n).p (x, kc) * (P.transcriptDist x (bobView x kc.1 kc.2)).p t else 0) :=
      fun kc => by rw [hcf kc]; split_ifs <;> ring
    simp_rw [hcf', ← Finset.mul_sum]
    rw [aiEasyBobDist_p, Fintype.sum_prod_type]; dsimp only
    by_cases hy : y = bobView x y.1 (x y.1)
    · have hk : ∀ k : Fin n, (∑ c : Bool,
          if bobView x k c = y then (aiEasyDist n).p (x, k, c) * (P.transcriptDist x (bobView x k c)).p t
          else 0) =
          if k = y.1 then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ * (P.transcriptDist x y).p t else 0 := fun k => by
        by_cases hk' : k = y.1
        · subst hk'
          have hc : ∀ c : Bool,
              (if bobView x y.1 c = y then
                (aiEasyDist n).p (x, y.1, c) * (P.transcriptDist x (bobView x y.1 c)).p t else 0) =
              if c = x y.1 then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ * (P.transcriptDist x y).p t else 0 :=
            fun c => by
              by_cases hcc : c = x y.1
              · subst hcc
                have heq : bobView x y.1 (x y.1) = y := hy.symm
                simp [heq, aiEasyDist]
              · have hne : bobView x y.1 c ≠ y := fun h => by
                  have := congrArg (fun b : BobView n => b.2.2) (h.trans hy)
                  exact hcc this
                simp [hcc, hne]
          simp_rw [hc, Finset.sum_ite_eq', Finset.mem_univ]
        · have hne : ∀ c : Bool, bobView x k c ≠ y := fun c h =>
            hk' (congrArg Sigma.fst h)
          simp [hk', hne]
      simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte, eq_true hy]
      field_simp
    · have hzero : ∀ k : Fin n, ∀ c : Bool,
          (if bobView x k c = y then
            (aiEasyDist n).p (x, k, c) * (P.transcriptDist x (bobView x k c)).p t else 0) = 0 :=
        fun k c => by
          by_cases heq : bobView x k c = y
          · subst heq
            have hne : x k ≠ c := fun h => hy (by simp [bobView, h])
            simp [aiEasyDist, hne]
          · simp [heq]
      simp [hy, hzero]
  symm
  let _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [hmap, mutualInfo2_map_snd_inj (fun kc : Fin n × Bool => bobView x kc.1 kc.2)
    (bobView_pair_inj x), mutualInfo2_swap]

private noncomputable def stepMmKJoint {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m) (coin : Q.Coin)
    (x : Fin m → Fin n → Bool) (k_lt : {i : Fin m // i < j} → Fin n) :
    ProbDist ((Fin p → Fin s → Bool) × Fin n) :=
  mapProbDist
    (fun pk : Fin n × ({i : Fin m // j < i} → Fin n) =>
      let kAll := spliceKVec j pk.1 k_lt pk.2
      (Q.msgMm x (fun i => bobView (x i) (kAll i) (x i (kAll i))) coin, pk.1))
    (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n)))

private theorem unifProbDist_fin_map_eq {m n : Nat} (j : Fin m) (x_j : Fin n → Bool)
    (xOther : {i : Fin m // i ≠ j} → Fin n → Bool) :
    (unifProbDist (Fin m → Fin n → Bool)).p (spliceVec j x_j xOther) =
      (unifProbDist (Fin n → Bool)).p x_j *
        (unifProbDist ({i : Fin m // i ≠ j} → Fin n → Bool)).p xOther := by
  unfold unifProbDist; dsimp only
  have hcard : Fintype.card (Fin m → Fin n → Bool) =
      Fintype.card ((Fin n → Bool) × ({i : Fin m // i ≠ j} → Fin n → Bool)) :=
    (Fintype.card_congr (splitXEquiv j)).symm
  rw [hcard, Fintype.card_prod, Nat.cast_mul, mul_inv]

private theorem unifProbDist_k_map_eq {m n : Nat} [NeZero n] (j : Fin m) (kj : Fin n)
    (k_lt : {i : Fin m // i < j} → Fin n) (k_gt : {i : Fin m // j < i} → Fin n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
    (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj k_lt k_gt) =
      (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
        (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
          (kj, k_gt) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  unfold unifProbDist prodProbDist; dsimp only
  have hcard : Fintype.card (Fin m → Fin n) =
      Fintype.card (Fin n × ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n)) :=
    (Fintype.card_congr (splitKEquiv j)).symm
  rw [hcard, Fintype.card_prod, Fintype.card_prod]
  push_cast
  ring_nf

private theorem directSum_condFst_eq_step {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m)
    (coin : Q.Coin) (xOther : {i : Fin m // i ≠ j} → Fin n → Bool)
    (k_lt : {i : Fin m // i < j} → Fin n) (_x_j : Fin n → Bool) :
    let r' : (directSumProto Q j).PubCoin := (coin, xOther, k_lt)
    let P := (directSumProto Q j).priv r'
    condMutualInfo2 (protoJointBYXP P (aiEasyBobDist n)) =
      ∑ x_j' : Fin n → Bool, (unifProbDist (Fin n → Bool)).p x_j' *
        mutualInfo2 (stepMmKJoint Q j coin (spliceVec j x_j' xOther) k_lt) := by
  classical
  intro r' P
  unfold condMutualInfo2
  have hsnd : ∀ x : Fin n → Bool,
      (sndMarginal (protoJointBYXP P (aiEasyBobDist n))).p x =
        (unifProbDist (Fin n → Bool)).p x := fun x => by
    unfold sndMarginal; dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [protoJointBYXP_p]
    rw [Finset.sum_comm]
    have hy : ∀ y : BobView n,
        (∑ b : BobBitIdx P → Bool,
          (aiEasyBobDist n).p (x, y) * ∑ t : Fin P.C → Bool,
            if projBobBits P t = b then (P.transcriptDist x y).p t else 0) =
        (aiEasyBobDist n).p (x, y) := fun y => by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : (∑ t : Fin P.C → Bool, ∑ b : BobBitIdx P → Bool,
          if projBobBits P t = b then (P.transcriptDist x y).p t else 0) = 1 := by
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ]
        simp only [↓reduceIte]
        exact (P.transcriptDist x y).sum_one
      rw [h1, mul_one]
    simp_rw [hy, aiEasyBobDist_fst_p]
    simp [unifProbDist, Fintype.card_fin, Fintype.card_bool]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsnd x]
  congr 1
  have hx_pos : 0 < (sndMarginal (protoJointBYXP P (aiEasyBobDist n))).p x := by
    rw [hsnd x]; unfold unifProbDist; dsimp only; positivity
  let eB : (Fin p → Fin s → Bool) → (BobBitIdx P → Bool) := (directSumBobEquiv Q j r').symm
  let eY : Fin n → BobView n := fun kj => bobView x kj (x kj)
  have hmap : condFst (protoJointBYXP P (aiEasyBobDist n)) x =
      mapProbDist (fun mk : (Fin p → Fin s → Bool) × Fin n => (eB mk.1, eY mk.2))
        (stepMmKJoint Q j coin (spliceVec j x xOther) k_lt) := by
    ext ⟨b, y⟩
    rw [condFst_p_of_pos _ hx_pos, hsnd x, protoJointBYXP_p]
    have hcardx : (unifProbDist (Fin n → Bool)).p x = ((2 : ℝ) ^ n)⁻¹ := by
      simp [unifProbDist, Fintype.card_fin, Fintype.card_bool]
    rw [hcardx]
    unfold stepMmKJoint mapProbDist; dsimp only
    let μ := prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))
    have hswap : (∑ ω : (Fin p → Fin s → Bool) × Fin n, if (eB ω.1, eY ω.2) = (b, y) then
          ∑ a : Fin n × ({i : Fin m // j < i} → Fin n), if (Q.msgMm (spliceVec j x xOther) (fun i =>
            bobView (spliceVec j x xOther i) (spliceKVec j a.1 k_lt a.2 i)
              (spliceVec j x xOther i (spliceKVec j a.1 k_lt a.2 i))) coin, a.1) = ω then μ.p a else 0
        else 0) = ∑ a : Fin n × ({i : Fin m // j < i} → Fin n), if (eB (Q.msgMm (spliceVec j x xOther)
          (fun i => bobView (spliceVec j x xOther i) (spliceKVec j a.1 k_lt a.2 i)
            (spliceCVec j (x a.1) xOther k_lt a.2 i)) coin), eY a.1) = (b, y) then μ.p a else 0 := by
      calc (∑ ω : (Fin p → Fin s → Bool) × Fin n, if (eB ω.1, eY ω.2) = (b, y) then
            ∑ a : Fin n × ({i : Fin m // j < i} → Fin n), if (Q.msgMm (spliceVec j x xOther) (fun i =>
              bobView (spliceVec j x xOther i) (spliceKVec j a.1 k_lt a.2 i)
                (spliceVec j x xOther i (spliceKVec j a.1 k_lt a.2 i))) coin, a.1) = ω then μ.p a else 0
          else 0)
          = ∑ ω : (Fin p → Fin s → Bool) × Fin n, ∑ a : Fin n × ({i : Fin m // j < i} → Fin n),
              if (eB ω.1, eY ω.2) = (b, y) then if (Q.msgMm (spliceVec j x xOther) (fun i =>
                bobView (spliceVec j x xOther i) (spliceKVec j a.1 k_lt a.2 i)
                  (spliceVec j x xOther i (spliceKVec j a.1 k_lt a.2 i))) coin, a.1) = ω then μ.p a else 0
              else 0 := Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
        _ = ∑ a : Fin n × ({i : Fin m // j < i} → Fin n), ∑ ω : (Fin p → Fin s → Bool) × Fin n,
              if (eB ω.1, eY ω.2) = (b, y) then if (Q.msgMm (spliceVec j x xOther) (fun i =>
                bobView (spliceVec j x xOther i) (spliceKVec j a.1 k_lt a.2 i)
                  (spliceVec j x xOther i (spliceKVec j a.1 k_lt a.2 i))) coin, a.1) = ω then μ.p a else 0
              else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            let M := Q.msgMm (spliceVec j x xOther) (fun i => bobView (spliceVec j x xOther i)
              (spliceKVec j a.1 k_lt a.2 i) (spliceVec j x xOther i (spliceKVec j a.1 k_lt a.2 i))) coin
            have hc : ∀ i : Fin m, spliceVec j x xOther i (spliceKVec j a.1 k_lt a.2 i) =
                spliceCVec j (x a.1) xOther k_lt a.2 i := fun i => by
              dsimp only [spliceVec, spliceKVec, spliceCVec]
              by_cases hij : i < j
              · simp [hij, ne_of_lt hij]
              · by_cases hji : j < i
                · simp [hij, hji, ne_of_gt hji]
                · obtain rfl : i = j := le_antisymm (Fin.not_lt.mp hji) (Fin.not_lt.mp hij); simp
            have hM : M = Q.msgMm (spliceVec j x xOther) (fun i => bobView (spliceVec j x xOther i)
                (spliceKVec j a.1 k_lt a.2 i) (spliceCVec j (x a.1) xOther k_lt a.2 i)) coin := by
              dsimp only [M]; congr 2; funext i; rw [hc i]
            rw [Finset.sum_eq_single (M, a.1)
              (fun ω _ hne => by split_ifs with h1 h2 <;> first | rfl | exact absurd h2.symm hne)
              (fun h => absurd (Finset.mem_univ _) h)]
            rw [ite_tt (rfl : (Q.msgMm (spliceVec j x xOther) (fun i => bobView (spliceVec j x xOther i)
                (spliceKVec j a.1 k_lt a.2 i) (spliceVec j x xOther i (spliceKVec j a.1 k_lt a.2 i))) coin, a.1) =
              (M, a.1)), hM]
    rw [hswap, aiEasyBobDist_p]
    by_cases hy : y = bobView x y.1 (x y.1)
    · have hy_eY : y = eY y.1 := hy
      have hdiv_lhs : (if y = bobView x y.1 (x y.1) then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) *
            (∑ t : Fin P.C → Bool, if projBobBits P t = b then (P.transcriptDist x y).p t else 0) /
            ((2 : ℝ) ^ n)⁻¹ =
          (n : ℝ)⁻¹ * (∑ t : Fin P.C → Bool,
            if projBobBits P t = b then (P.transcriptDist x y).p t else 0) := by
        rw [ite_tt hy]
        have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hn.ne', h2]
      rw [hdiv_lhs]
      -- Expand `transcriptDist x y` over `k_gt : {i // j < i} → Fin n`.
      let ePriv : (∀ i : Fin 2, P.toDinur.PrivCoin i) ≃ ({i : Fin m // j < i} → Fin n) :=
        { toFun := fun rAll =>
            cast (by simp [P, r', directSumProto, TwoPartyPrivProto.toDinur, directSumPrivProto])
              (rAll 1)
          invFun := fun k_gt i => if h : i.1 = 0 then
              cast (by simp [P, r', directSumProto, TwoPartyPrivProto.toDinur, directSumPrivProto, h]) ()
            else
              cast (by simp [P, r', directSumProto, TwoPartyPrivProto.toDinur, directSumPrivProto, h]) k_gt
          left_inv := fun rAll => by
            funext i; fin_cases i
            · change rAll 0 = rAll 0; rfl
            · dsimp only; simp
          right_inv := fun _ => by dsimp only; simp }
      have htrans : (∑ t : Fin P.C → Bool,
            if projBobBits P t = b then (P.transcriptDist x y).p t else 0) =
          ∑ k_gt : {i : Fin m // j < i} → Fin n,
            (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt *
              if eB (Q.msgMm (spliceVec j x xOther)
                (fun i => bobView (spliceVec j x xOther i) (spliceKVec j y.1 k_lt k_gt i)
                  (spliceCVec j (x y.1) xOther k_lt k_gt i)) coin) = b then 1 else 0 := by
        let eval : (∀ i : Fin 2, P.toDinur.PrivCoin i) → Fin P.C → Bool :=
          fun rAll => P.toDinur.evalRun (pairInputs x y) rAll
        have htrans0 : (∑ t : Fin P.C → Bool,
            if projBobBits P t = b then (P.transcriptDist x y).p t else 0) =
            ∑ rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i,
              (∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i)) *
                if projBobBits P (eval rAll) = b then 1 else 0 := by
          have hp : ∀ t : Fin P.C → Bool, (P.transcriptDist x y).p t =
              ∑ rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i,
                if eval rAll = t then ∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i) else 0 :=
            fun _ => rfl
          simp_rw [hp]
          have h1 : ∀ t : Fin P.C → Bool,
              (if projBobBits P t = b then
                ∑ rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i,
                  if eval rAll = t then ∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i) else 0 else 0) =
              ∑ rAll : ∀ i : Fin 2, P.toDinur.PrivCoin i,
                if eval rAll = t ∧ projBobBits P t = b then
                  ∏ i : Fin 2, (P.toDinur.coinDist i).p (rAll i) else 0 := fun t => by
            by_cases hb : projBobBits P t = b <;> simp [hb]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun rAll _ => ?_
          rw [Finset.sum_eq_single (eval rAll)
            (fun t _ hne => by simp only [eq_false hne.symm, false_and, ↓reduceIte])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases ho : projBobBits P (eval rAll) = b
          · simp only [eq_true ho, and_true, ↓reduceIte, mul_one]
          · simp only [eq_false ho, and_false, ↓reduceIte, mul_zero]
        rw [htrans0, ← ePriv.sum_comp]
        refine Finset.sum_congr rfl fun rAll _ => ?_
        rw [Fin.prod_univ_two]
        have h0 : (P.toDinur.coinDist 0).p (rAll 0) = 1 := by
          rw [toDinur_coinDist_zero_p P (rAll 0)]
          simp [P, r', directSumProto, directSumPrivProto, diracProbDist]
        have h1c : (P.toDinur.coinDist 1).p (rAll 1) =
            (unifProbDist ({i : Fin m // j < i} → Fin n)).p (ePriv rAll) := by
          have hr1 : ePriv rAll = rAll 1 := rfl
          rw [hr1, toDinur_coinDist_one_p P (rAll 1)]
          rfl
        rw [h0, one_mul, h1c]
        have he1 : rAll = ePriv.symm (ePriv rAll) := (ePriv.symm_apply_apply rAll).symm
        conv_lhs => rhs; rw [he1]
        have heval := (directSumPrivProto_evalRun_eq Q j coin xOther k_lt (ePriv rAll) x y).1
        have hproj : projBobBits P (P.toDinur.evalRun (pairInputs x y) (ePriv.symm (ePriv rAll))) =
            eB (Q.msgMm (spliceVec j x xOther)
              (fun i => bobView (spliceVec j x xOther i) (spliceKVec j y.1 k_lt (ePriv rAll) i)
                (spliceCVec j (x y.1) xOther k_lt (ePriv rAll) i)) coin) := by
          apply (directSumBobEquiv Q j r').injective
          rw [Equiv.apply_symm_apply]
          funext r q
          dsimp only [directSumBobEquiv, projBobBits, Equiv.coe_fn_mk]
          have heq := heval r q
          rw [← spliceBobViews_eq, ← hy]
          dsimp only [P, r', directSumProto, ePriv]
          exact heq
        rw [hproj]
      have hun : (unifProbDist (Fin n)).p y.1 = (n : ℝ)⁻¹ := by
        simp [unifProbDist, Fintype.card_fin]
      rw [htrans, Finset.mul_sum, Fintype.sum_prod_type]; dsimp only
      rw [Finset.sum_eq_single y.1
        (fun kj _ hne => Finset.sum_eq_zero fun k_gt _ => by
          have hne_y : eY kj ≠ y := fun h => hne (bobView_easy_inj x (h.trans hy_eY))
          have hne_p : (eB (Q.msgMm (spliceVec j x xOther) (fun i => bobView (spliceVec j x xOther i)
              (spliceKVec j kj k_lt k_gt i) (spliceCVec j (x kj) xOther k_lt k_gt i)) coin), eY kj) ≠ (b, y) :=
            fun h => hne_y (congrArg Prod.snd h)
          rw [ite_ff hne_p])
        (fun h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun k_gt _ => ?_
      simp only [μ, prodProbDist, hun]
      by_cases hb : eB (Q.msgMm (spliceVec j x xOther) (fun i => bobView (spliceVec j x xOther i)
          (spliceKVec j y.1 k_lt k_gt i) (spliceCVec j (x y.1) xOther k_lt k_gt i)) coin) = b
      · rw [ite_tt hb, ite_tt (Prod.ext hb hy_eY.symm)]
        ring
      · have hne_p : (eB (Q.msgMm (spliceVec j x xOther) (fun i => bobView (spliceVec j x xOther i)
            (spliceKVec j y.1 k_lt k_gt i) (spliceCVec j (x y.1) xOther k_lt k_gt i)) coin), eY y.1) ≠ (b, y) :=
          fun h => hb (congrArg Prod.fst h)
        rw [ite_ff hb, ite_ff hne_p]
        ring
    · have hne : ∀ kj : Fin n, eY kj ≠ y := fun kj h => by
        have hk : kj = y.1 := congrArg Sigma.fst h
        subst hk
        exact hy h.symm
      simp [hy, hne]
  rw [hmap, mutualInfo2_map_inj eB (Equiv.injective _) eY (bobView_easy_inj x)]

private theorem prefixMmJoint_fst_eq {m n p s : Nat} [NeZero n]
    (Q : MultiAIPubProto m n p s) (x : Fin m → Fin n → Bool) (coin : Q.Coin)
    (l : Nat) (hl : l ≤ m) :
    fstMarginal (prefixMmJoint Q x coin l hl) =
      fstMarginal (prefixMmJoint Q x coin m (le_refl m)) := by
  ext mm
  unfold fstMarginal prefixMmJoint mapProbDist; dsimp only
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hmm : Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin = mm
  · simp [hmm]
  · simp [hmm]

private theorem condEntropy2_prefixMmJoint_zero {m n p s : Nat} [NeZero n]
    (Q : MultiAIPubProto m n p s) (x : Fin m → Fin n → Bool) (coin : Q.Coin) :
    condEntropy2 (prefixMmJoint Q x coin 0 (Nat.zero_le m)) =
      entropy2 (fstMarginal (prefixMmJoint Q x coin m (le_refl m))) := by
  rw [condEntropy2_eq_expect]
  have hsnd0 : (sndMarginal (prefixMmJoint Q x coin 0 (Nat.zero_le m))).p (fun i => Fin.elim0 i) = 1 := by
    have h1 := (sndMarginal (prefixMmJoint Q x coin 0 (Nat.zero_le m))).sum_one
    rwa [Fintype.sum_unique] at h1
  rw [Fintype.sum_unique]
  change (sndMarginal (prefixMmJoint Q x coin 0 (Nat.zero_le m))).p (fun i => Fin.elim0 i) *
      entropy2 (condFst (prefixMmJoint Q x coin 0 (Nat.zero_le m)) (fun i => Fin.elim0 i)) = _
  rw [hsnd0, one_mul]
  congr 1
  ext mm
  rw [condFst_p_of_pos _ (by rw [hsnd0]; norm_num), hsnd0, div_one,
    ← prefixMmJoint_fst_eq Q x coin 0 (Nat.zero_le m)]
  change (prefixMmJoint Q x coin 0 (Nat.zero_le m)).p (mm, fun i => Fin.elim0 i) =
      ∑ b : Fin 0 → Fin n, (prefixMmJoint Q x coin 0 (Nat.zero_le m)).p (mm, b)
  rw [Fintype.sum_unique]
  rfl

private theorem prefix_step_mutualInfo_eq {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m) (coin : Q.Coin) (x : Fin m → Fin n → Bool) :
    (∑ k_lt : {i : Fin m // i < j} → Fin n,
        (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
          mutualInfo2 (stepMmKJoint Q j coin x k_lt)) =
      condEntropy2 (prefixMmJoint Q x coin j.1 j.isLt.le) -
        condEntropy2 (prefixMmJoint Q x coin (j.1 + 1) j.isLt) := by
  classical
  simp_rw [mutualInfo2_eq_entropy2_sub_condEntropy2, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · -- First term: `∑ k_lt, P(k_lt) * H₂(M_m | k_lt) = H₂(M_m | K_{<j})`.
    rw [condEntropy2_eq_expect, ← (prefixKEquiv (n := n) j.isLt.le).sum_comp]
    refine Finset.sum_congr rfl fun k_lt _ => ?_
    have hsnd : (sndMarginal (prefixMmJoint Q x coin j.1 j.isLt.le)).p
          (prefixKEquiv (n := n) j.isLt.le k_lt) =
        (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt := by
      unfold sndMarginal prefixMmJoint mapProbDist; dsimp only
      rw [Finset.sum_comm]
      have hcomm : (∑ k : Fin m → Fin n, ∑ mm : Fin p → Fin s → Bool,
          if (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin,
              fun i : Fin j.1 => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
              (mm, prefixKEquiv j.isLt.le k_lt) then
            (unifProbDist (Fin m → Fin n)).p k else 0) =
          ∑ k : Fin m → Fin n,
            if (fun i : Fin j.1 => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) = prefixKEquiv j.isLt.le k_lt then
              (unifProbDist (Fin m → Fin n)).p k else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : (fun i : Fin j.1 => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
            prefixKEquiv j.isLt.le k_lt
        · simp [hk]
        · simp [hk]
      rw [hcomm, sum_splitKEquiv j (fun k =>
        if (fun i : Fin j.1 => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) = prefixKEquiv j.isLt.le k_lt then
          (unifProbDist (Fin m → Fin n)).p k else 0)]
      have hiff : ∀ kj : Fin n, ∀ k_lt' : {i : Fin m // i < j} → Fin n,
          ∀ k_gt : {i : Fin m // j < i} → Fin n,
          (fun i : Fin j.1 => spliceKVec j kj k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
            prefixKEquiv j.isLt.le k_lt ↔ k_lt' = k_lt := fun kj k_lt' k_gt => by
        constructor
        · intro h; funext ⟨i, hi⟩
          have hi' := congrFun h ⟨i.1, hi⟩
          dsimp only [spliceKVec, prefixKEquiv] at hi'
          have hij : (⟨i.1, lt_of_lt_of_le hi j.isLt.le⟩ : Fin m) < j := hi
          simpa [hij] using hi'
        · rintro rfl; funext i
          dsimp only [spliceKVec, prefixKEquiv]
          have hij : (⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩ : Fin m) < j := i.2
          simp [hij]
      have hterm : ∀ kj : Fin n,
          (∑ pk : ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n),
            if (fun i : Fin j.1 =>
                spliceKVec j kj pk.1 pk.2 ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
                prefixKEquiv j.isLt.le k_lt then
              (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj pk.1 pk.2) else 0) =
          (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
            ∑ k_gt : {i : Fin m // j < i} → Fin n,
              (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
                (kj, k_gt) := fun kj => by
        rw [Fintype.sum_prod_type]; dsimp only
        have hk' : ∀ k_lt' : {i : Fin m // i < j} → Fin n,
            (∑ k_gt : {i : Fin m // j < i} → Fin n,
              if (fun i : Fin j.1 =>
                  spliceKVec j kj k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
                  prefixKEquiv j.isLt.le k_lt then
                (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj k_lt' k_gt) else 0) =
            if k_lt' = k_lt then ∑ k_gt : {i : Fin m // j < i} → Fin n,
              (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
                (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
                  (kj, k_gt) else 0 := fun k_lt' => by
          by_cases hll : k_lt' = k_lt
          · subst hll; simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun k_gt _ => ?_
            have hpre := (hiff kj k_lt' k_gt).mpr rfl
            simp only [hpre, ↓reduceIte, unifProbDist_k_map_eq]
          · have hne : ∀ k_gt, (fun i : Fin j.1 =>
                spliceKVec j kj k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) ≠
                prefixKEquiv j.isLt.le k_lt := fun k_gt h => hll ((hiff kj k_lt' k_gt).mp h)
            simp [hll, hne]
        simp_rw [hk', Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
      simp_rw [hterm, ← Finset.mul_sum]
      have htot : (∑ kj : Fin n, ∑ k_gt : {i : Fin m // j < i} → Fin n,
          (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
            (kj, k_gt)) = 1 := by
        rw [← Fintype.sum_prod_type]; exact (prodProbDist _ _).sum_one
      rw [htot, mul_one]
    rw [hsnd]
    have hk_pos : 0 < (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt := by
      unfold unifProbDist; dsimp only; positivity
    congr 2
    ext mm
    rw [condFst_p_of_pos _ (hsnd ▸ hk_pos), hsnd]
    have hiff : ∀ kj : Fin n, ∀ k_lt' : {i : Fin m // i < j} → Fin n,
        ∀ k_gt : {i : Fin m // j < i} → Fin n,
        (fun i : Fin j.1 => spliceKVec j kj k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
          prefixKEquiv j.isLt.le k_lt ↔ k_lt' = k_lt := fun kj k_lt' k_gt => by
      constructor
      · intro h; funext ⟨i, hi⟩
        have hi' := congrFun h ⟨i.1, hi⟩
        dsimp only [spliceKVec, prefixKEquiv] at hi'
        have hij : (⟨i.1, lt_of_lt_of_le hi j.isLt.le⟩ : Fin m) < j := hi
        simpa [hij] using hi'
      · rintro rfl; funext i
        dsimp only [spliceKVec, prefixKEquiv]
        have hij : (⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩ : Fin m) < j := i.2
        simp [hij]
    have hL : (prefixMmJoint Q x coin j.1 j.isLt.le).p (mm, prefixKEquiv j.isLt.le k_lt) =
        (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
          ∑ kj : Fin n, ∑ k_gt : {i : Fin m // j < i} → Fin n,
            if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
                  (x i (spliceKVec j kj k_lt k_gt i))) coin = mm then
              (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
                (kj, k_gt) else 0 := by
      unfold prefixMmJoint mapProbDist; dsimp only
      rw [sum_splitKEquiv j (fun k => if (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin,
          fun i : Fin j.1 => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
          (mm, prefixKEquiv j.isLt.le k_lt) then (unifProbDist (Fin m → Fin n)).p k else 0)]
      have hrow : ∀ kj : Fin n,
          (∑ pk : ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n),
            if (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj pk.1 pk.2 i)
                  (x i (spliceKVec j kj pk.1 pk.2 i))) coin,
                fun i : Fin j.1 => spliceKVec j kj pk.1 pk.2 ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
                (mm, prefixKEquiv j.isLt.le k_lt) then
              (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj pk.1 pk.2) else 0) =
          (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
            ∑ k_gt : {i : Fin m // j < i} → Fin n,
              if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
                    (x i (spliceKVec j kj k_lt k_gt i))) coin = mm then
                (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
                  (kj, k_gt) else 0 := fun kj => by
        rw [Fintype.sum_prod_type]; dsimp only
        have hk' : ∀ k_lt' : {i : Fin m // i < j} → Fin n,
            (∑ k_gt : {i : Fin m // j < i} → Fin n,
              if (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt' k_gt i)
                    (x i (spliceKVec j kj k_lt' k_gt i))) coin,
                  fun i : Fin j.1 => spliceKVec j kj k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) =
                  (mm, prefixKEquiv j.isLt.le k_lt) then
                (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj k_lt' k_gt) else 0) =
            if k_lt' = k_lt then
              (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
                ∑ k_gt : {i : Fin m // j < i} → Fin n,
                  if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
                        (x i (spliceKVec j kj k_lt k_gt i))) coin = mm then
                    (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
                      (kj, k_gt) else 0 else 0 := fun k_lt' => by
          by_cases hll : k_lt' = k_lt
          · subst hll; simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k_gt _ => ?_
            have hpre := (hiff kj k_lt' k_gt).mpr rfl
            by_cases hmm : Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt' k_gt i)
                (x i (spliceKVec j kj k_lt' k_gt i))) coin = mm
            · simp [hmm, hpre, unifProbDist_k_map_eq]
            · simp [hmm]
          · have hne : ∀ k_gt, (fun i : Fin j.1 =>
                spliceKVec j kj k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt.le⟩) ≠
                prefixKEquiv j.isLt.le k_lt := fun k_gt h => hll ((hiff kj k_lt' k_gt).mp h)
            simp [hll, hne]
        simp_rw [hk', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hrow, ← Finset.mul_sum]
    rw [hL, mul_div_cancel_left₀ _ hk_pos.ne']
    unfold fstMarginal stepMmKJoint mapProbDist; dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type]; dsimp only
    refine Finset.sum_congr rfl fun kj _ => Finset.sum_congr rfl fun k_gt _ => ?_
    have hrow : (∑ b : Fin n,
        if (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
              (x i (spliceKVec j kj k_lt k_gt i))) coin, kj) = (mm, b) then
          (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
            (kj, k_gt) else 0) =
        if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
              (x i (spliceKVec j kj k_lt k_gt i))) coin = mm then
          (prodProbDist (unifProbDist (Fin n)) (unifProbDist ({i : Fin m // j < i} → Fin n))).p
            (kj, k_gt) else 0 := by
      by_cases hmm : Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
          (x i (spliceKVec j kj k_lt k_gt i))) coin = mm
      · simp [hmm]
      · simp [hmm]
    exact hrow
  · -- Second term: `∑ k_lt, P(k_lt) * H₂(M_m | K_j, k_lt) = H₂(M_m | K_{≤j})`.
    rw [condEntropy2_eq_expect, ← (succKEquiv (n := n) j).sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ k_lt : {i : Fin m // i < j} → Fin n,
        (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt * condEntropy2 (stepMmKJoint Q j coin x k_lt) =
        ∑ kj : Fin n,
          (sndMarginal (prefixMmJoint Q x coin (j.1 + 1) j.isLt)).p (succKEquiv j (k_lt, kj)) *
            entropy2 (condFst (prefixMmJoint Q x coin (j.1 + 1) j.isLt) (succKEquiv j (k_lt, kj))) :=
      fun k_lt => by
        rw [condEntropy2_eq_expect, Finset.mul_sum]
        refine Finset.sum_congr rfl fun kj _ => ?_
        have hsnd_step : (sndMarginal (stepMmKJoint Q j coin x k_lt)).p kj =
            (unifProbDist (Fin n)).p kj := by
          unfold sndMarginal stepMmKJoint mapProbDist prodProbDist; dsimp only
          rw [Finset.sum_comm, Fintype.sum_prod_type]; dsimp only
          have hrow : ∀ kj' : Fin n, (∑ k_gt : {i : Fin m // j < i} → Fin n, ∑ mm : Fin p → Fin s → Bool,
              if (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt k_gt i)
                    (x i (spliceKVec j kj' k_lt k_gt i))) coin, kj') = (mm, kj) then
                (unifProbDist (Fin n)).p kj' * (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt
              else 0) =
              if kj' = kj then (unifProbDist (Fin n)).p kj else 0 := fun kj' => by
            by_cases hkk : kj' = kj
            · subst hkk; simp only [↓reduceIte]
              have hkg : ∀ k_gt : {i : Fin m // j < i} → Fin n,
                  (∑ mm : Fin p → Fin s → Bool,
                    if (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt k_gt i)
                          (x i (spliceKVec j kj' k_lt k_gt i))) coin, kj') = (mm, kj') then
                      (unifProbDist (Fin n)).p kj' *
                        (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt else 0) =
                  (unifProbDist (Fin n)).p kj' *
                    (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt := fun k_gt => by
                let M := Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt k_gt i)
                  (x i (spliceKVec j kj' k_lt k_gt i))) coin
                rw [Finset.sum_eq_single M (fun mm _ hmm => by
                    have hne : (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt k_gt i)
                      (x i (spliceKVec j kj' k_lt k_gt i))) coin, kj') ≠ (mm, kj') :=
                      fun h => hmm (congrArg Prod.fst h).symm
                    rw [ite_ff hne])
                  (fun h => absurd (Finset.mem_univ _) h),
                  ite_tt (rfl : (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt k_gt i)
                    (x i (spliceKVec j kj' k_lt k_gt i))) coin, kj') = (M, kj'))]
              simp_rw [hkg, ← Finset.mul_sum, (unifProbDist _).sum_one, mul_one]
            · simp [hkk]
          simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hsnd_pref : (sndMarginal (prefixMmJoint Q x coin (j.1 + 1) j.isLt)).p
              (succKEquiv j (k_lt, kj)) =
            (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt * (unifProbDist (Fin n)).p kj := by
          unfold sndMarginal prefixMmJoint mapProbDist; dsimp only
          rw [Finset.sum_comm]
          have hcomm : (∑ k : Fin m → Fin n, ∑ mm : Fin p → Fin s → Bool,
              if (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin,
                  fun i : Fin (j.1 + 1) => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                  (mm, succKEquiv j (k_lt, kj)) then
                (unifProbDist (Fin m → Fin n)).p k else 0) =
              ∑ k : Fin m → Fin n,
                if (fun i : Fin (j.1 + 1) => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                    succKEquiv j (k_lt, kj) then
                  (unifProbDist (Fin m → Fin n)).p k else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : (fun i : Fin (j.1 + 1) => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                succKEquiv j (k_lt, kj)
            · simp [hk]
            · simp [hk]
          rw [hcomm, sum_splitKEquiv j (fun k =>
            if (fun i : Fin (j.1 + 1) => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                succKEquiv j (k_lt, kj) then (unifProbDist (Fin m → Fin n)).p k else 0)]
          have hiff : ∀ kj' : Fin n, ∀ k_lt' : {i : Fin m // i < j} → Fin n,
              ∀ k_gt : {i : Fin m // j < i} → Fin n,
              (fun i : Fin (j.1 + 1) => spliceKVec j kj' k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                succKEquiv j (k_lt, kj) ↔ kj' = kj ∧ k_lt' = k_lt := fun kj' k_lt' k_gt => by
            constructor
            · intro h
              refine ⟨?_, funext fun ⟨i, hi⟩ => ?_⟩
              · have hj := congrFun h ⟨j.1, Nat.lt_succ_self j.1⟩
                dsimp only [spliceKVec, succKEquiv] at hj
                simpa [Nat.lt_irrefl] using hj
              · have hi' := congrFun h ⟨i.1, Nat.lt_succ_of_lt hi⟩
                dsimp only [spliceKVec, succKEquiv] at hi'
                have hij : i.1 < j.1 := hi
                simpa [Fin.lt_def, hij] using hi'
            · rintro ⟨rfl, rfl⟩
              funext ⟨i, hi⟩
              dsimp only [spliceKVec, succKEquiv]
              by_cases hij : i < j.1
              · simp [Fin.lt_def, hij]
              · have heq : i = j.1 := by omega
                subst heq; simp
          have hrow : ∀ kj' : Fin n,
              (∑ pk : ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n),
                if (fun i : Fin (j.1 + 1) =>
                      spliceKVec j kj' pk.1 pk.2 ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                    succKEquiv j (k_lt, kj) then
                  (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj' pk.1 pk.2) else 0) =
              if kj' = kj then
                (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt * (unifProbDist (Fin n)).p kj
              else 0 := fun kj' => by
            by_cases hkk : kj' = kj
            · subst hkk; simp only [↓reduceIte]
              rw [Fintype.sum_prod_type]; dsimp only
              have hk' : ∀ k_lt' : {i : Fin m // i < j} → Fin n,
                  (∑ k_gt : {i : Fin m // j < i} → Fin n,
                    if (fun i : Fin (j.1 + 1) =>
                          spliceKVec j kj' k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                        succKEquiv j (k_lt, kj') then
                      (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj' k_lt' k_gt) else 0) =
                  if k_lt' = k_lt then
                    (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt * (unifProbDist (Fin n)).p kj'
                  else 0 := fun k_lt' => by
                by_cases hll : k_lt' = k_lt
                · subst hll; simp only [↓reduceIte]
                  have heq_t : ∀ k_gt,
                      (if (fun i : Fin (j.1 + 1) =>
                            spliceKVec j kj' k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                          succKEquiv j (k_lt', kj') then
                        (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj' k_lt' k_gt) else 0) =
                      (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt' *
                        ((unifProbDist (Fin n)).p kj' *
                          (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt) := fun k_gt => by
                    have hpre := (hiff kj' k_lt' k_gt).mpr ⟨rfl, rfl⟩
                    simp only [hpre, ↓reduceIte, unifProbDist_k_map_eq, prodProbDist]
                  simp_rw [heq_t, ← Finset.mul_sum, (unifProbDist _).sum_one, mul_one]
                · have hne : ∀ k_gt, (fun i : Fin (j.1 + 1) =>
                      spliceKVec j kj' k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) ≠
                      succKEquiv j (k_lt, kj') := fun k_gt h => hll ((hiff kj' k_lt' k_gt).mp h).2
                  simp [hll, hne]
              simp_rw [hk', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            · have hne : ∀ pk : ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n),
                  (fun i : Fin (j.1 + 1) =>
                    spliceKVec j kj' pk.1 pk.2 ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) ≠
                    succKEquiv j (k_lt, kj) := fun pk h => hkk ((hiff kj' pk.1 pk.2).mp h).1
              simp [hkk, hne]
          simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsnd_step, hsnd_pref, ← mul_assoc]
        congr 2
        have hlt_pos : 0 < (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt := by
          unfold unifProbDist; dsimp only; positivity
        have hkj_pos : 0 < (unifProbDist (Fin n)).p kj := by
          unfold unifProbDist; dsimp only; positivity
        ext mm
        rw [condFst_p_of_pos _ (hsnd_step ▸ hkj_pos), hsnd_step,
          condFst_p_of_pos _ (hsnd_pref ▸ mul_pos hlt_pos hkj_pos), hsnd_pref]
        have hiff : ∀ kj' : Fin n, ∀ k_lt' : {i : Fin m // i < j} → Fin n,
            ∀ k_gt : {i : Fin m // j < i} → Fin n,
            (fun i : Fin (j.1 + 1) => spliceKVec j kj' k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
              succKEquiv j (k_lt, kj) ↔ kj' = kj ∧ k_lt' = k_lt := fun kj' k_lt' k_gt => by
          constructor
          · intro h
            refine ⟨?_, funext fun ⟨i, hi⟩ => ?_⟩
            · have hj := congrFun h ⟨j.1, Nat.lt_succ_self j.1⟩
              dsimp only [spliceKVec, succKEquiv] at hj
              simpa [Nat.lt_irrefl] using hj
            · have hi' := congrFun h ⟨i.1, Nat.lt_succ_of_lt hi⟩
              dsimp only [spliceKVec, succKEquiv] at hi'
              have hij : i.1 < j.1 := hi
              simpa [Fin.lt_def, hij] using hi'
          · rintro ⟨rfl, rfl⟩
            funext ⟨i, hi⟩
            dsimp only [spliceKVec, succKEquiv]
            by_cases hij : i < j.1
            · simp [Fin.lt_def, hij]
            · have heq : i = j.1 := by omega
              subst heq; simp
        have hR : (prefixMmJoint Q x coin (j.1 + 1) j.isLt).p (mm, succKEquiv j (k_lt, kj)) =
            (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
              ∑ k_gt : {i : Fin m // j < i} → Fin n,
                if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
                      (x i (spliceKVec j kj k_lt k_gt i))) coin = mm then
                  (unifProbDist (Fin n)).p kj * (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt
                else 0 := by
          unfold prefixMmJoint mapProbDist; dsimp only
          rw [sum_splitKEquiv j (fun k => if (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin,
              fun i : Fin (j.1 + 1) => k ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
              (mm, succKEquiv j (k_lt, kj)) then (unifProbDist (Fin m → Fin n)).p k else 0)]
          have hrow : ∀ kj' : Fin n,
              (∑ pk : ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n),
                if (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' pk.1 pk.2 i)
                      (x i (spliceKVec j kj' pk.1 pk.2 i))) coin,
                    fun i : Fin (j.1 + 1) =>
                      spliceKVec j kj' pk.1 pk.2 ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                    (mm, succKEquiv j (k_lt, kj)) then
                  (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj' pk.1 pk.2) else 0) =
              if kj' = kj then
                (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
                  ∑ k_gt : {i : Fin m // j < i} → Fin n,
                    if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
                          (x i (spliceKVec j kj k_lt k_gt i))) coin = mm then
                      (unifProbDist (Fin n)).p kj * (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt
                    else 0 else 0 := fun kj' => by
            by_cases hkk : kj' = kj
            · subst hkk; simp only [↓reduceIte]
              rw [Fintype.sum_prod_type]; dsimp only
              have hk' : ∀ k_lt' : {i : Fin m // i < j} → Fin n,
                  (∑ k_gt : {i : Fin m // j < i} → Fin n,
                    if (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt' k_gt i)
                          (x i (spliceKVec j kj' k_lt' k_gt i))) coin,
                        fun i : Fin (j.1 + 1) =>
                          spliceKVec j kj' k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) =
                        (mm, succKEquiv j (k_lt, kj')) then
                      (unifProbDist (Fin m → Fin n)).p (spliceKVec j kj' k_lt' k_gt) else 0) =
                  if k_lt' = k_lt then
                    (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
                      ∑ k_gt : {i : Fin m // j < i} → Fin n,
                        if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt k_gt i)
                              (x i (spliceKVec j kj' k_lt k_gt i))) coin = mm then
                          (unifProbDist (Fin n)).p kj' * (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt
                        else 0 else 0 := fun k_lt' => by
                by_cases hll : k_lt' = k_lt
                · subst hll; simp only [↓reduceIte, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k_gt _ => ?_
                  have hpre := (hiff kj' k_lt' k_gt).mpr ⟨rfl, rfl⟩
                  by_cases hmm : Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt' k_gt i)
                      (x i (spliceKVec j kj' k_lt' k_gt i))) coin = mm
                  · simp [hmm, hpre, unifProbDist_k_map_eq, prodProbDist]
                  · simp [hmm]
                · have hne : ∀ k_gt, (fun i : Fin (j.1 + 1) =>
                      spliceKVec j kj' k_lt' k_gt ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) ≠
                      succKEquiv j (k_lt, kj') := fun k_gt h => hll ((hiff kj' k_lt' k_gt).mp h).2
                  simp [hll, hne]
              simp_rw [hk', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            · have hne : ∀ pk : ({i : Fin m // i < j} → Fin n) × ({i : Fin m // j < i} → Fin n),
                  (fun i : Fin (j.1 + 1) =>
                    spliceKVec j kj' pk.1 pk.2 ⟨i.1, lt_of_lt_of_le i.2 j.isLt⟩) ≠
                    succKEquiv j (k_lt, kj) := fun pk h => hkk ((hiff kj' pk.1 pk.2).mp h).1
              simp [hkk, hne]
          simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hL' : (stepMmKJoint Q j coin x k_lt).p (mm, kj) =
            ∑ k_gt : {i : Fin m // j < i} → Fin n,
              if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
                    (x i (spliceKVec j kj k_lt k_gt i))) coin = mm then
                (unifProbDist (Fin n)).p kj * (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt
              else 0 := by
          unfold stepMmKJoint mapProbDist prodProbDist; dsimp only
          rw [Fintype.sum_prod_type]; dsimp only
          have hrow : ∀ kj' : Fin n, (∑ k_gt : {i : Fin m // j < i} → Fin n,
              if (Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj' k_lt k_gt i)
                    (x i (spliceKVec j kj' k_lt k_gt i))) coin, kj') = (mm, kj) then
                (unifProbDist (Fin n)).p kj' * (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt
              else 0) =
              if kj' = kj then ∑ k_gt : {i : Fin m // j < i} → Fin n,
                if Q.msgMm x (fun i => bobView (x i) (spliceKVec j kj k_lt k_gt i)
                      (x i (spliceKVec j kj k_lt k_gt i))) coin = mm then
                  (unifProbDist (Fin n)).p kj * (unifProbDist ({i : Fin m // j < i} → Fin n)).p k_gt
                else 0 else 0 := fun kj' => by
            by_cases hkk : kj' = kj
            · subst hkk; simp
            · simp [hkk]
          simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hL', hR]
        field_simp [hlt_pos.ne', hkj_pos.ne']
    exact Finset.sum_congr rfl fun k_lt _ => hinner k_lt

/-- Telescoping step connecting `icostBPub (directSumProto Q j) μ₀` to
`H₂(M_m | K_{<j}, X, R) - H₂(M_m | K_{≤j}, X, R)`. -/
theorem directSum_icostB_eq_step {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) (j : Fin m) :
    icostBPub (directSumProto Q j) (aiEasyDist n) =
      ∑ coin : Q.Coin, Q.coinDist.p coin *
        ∑ x : Fin m → Fin n → Bool, (unifProbDist (Fin m → Fin n → Bool)).p x *
          (condEntropy2 (prefixMmJoint Q x coin j.1 j.isLt.le) -
           condEntropy2 (prefixMmJoint Q x coin (j.1 + 1) j.isLt)) := by
  classical
  unfold icostBPub
  change (∑ r' : Q.Coin × ({i : Fin m // i ≠ j} → Fin n → Bool) × ({i : Fin m // i < j} → Fin n),
      (prodProbDist Q.coinDist
        (prodProbDist (unifProbDist ({i : Fin m // i ≠ j} → Fin n → Bool))
          (unifProbDist ({i : Fin m // i < j} → Fin n)))).p r' *
      icostBPriv (directSumPrivProto Q j r'.1 r'.2.1 r'.2.2) (aiEasyDist n)) = _
  have hstep : ∀ r' : Q.Coin × ({i : Fin m // i ≠ j} → Fin n → Bool) × ({i : Fin m // i < j} → Fin n),
      icostBPriv (directSumPrivProto Q j r'.1 r'.2.1 r'.2.2) (aiEasyDist n) =
        ∑ x_j : Fin n → Bool, (unifProbDist (Fin n → Bool)).p x_j *
          mutualInfo2 (stepMmKJoint Q j r'.1 (spliceVec j x_j r'.2.1) r'.2.2) := fun r' => by
    rw [icostBPriv_eq_protoJointTYX_bob,
      lem_a_1_alice_det _ (directSumPrivProto_aliceDeterministic Q j r'.1 r'.2.1 r'.2.2)]
    exact directSum_condFst_eq_step Q j r'.1 r'.2.1 r'.2.2 (fun _ => false)
  simp_rw [hstep]
  unfold prodProbDist; dsimp only
  rw [Fintype.sum_prod_type]; dsimp only
  refine Finset.sum_congr rfl fun coin _ => ?_
  have hprod : (∑ xk : ({i : Fin m // i ≠ j} → Fin n → Bool) × ({i : Fin m // i < j} → Fin n),
      Q.coinDist.p coin * ((unifProbDist _).p xk.1 * (unifProbDist _).p xk.2) *
        ∑ x_j : Fin n → Bool, (unifProbDist (Fin n → Bool)).p x_j *
          mutualInfo2 (stepMmKJoint Q j coin (spliceVec j x_j xk.1) xk.2)) =
      Q.coinDist.p coin *
        ∑ x_j : Fin n → Bool, ∑ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
          (unifProbDist (Fin m → Fin n → Bool)).p (spliceVec j x_j xOther) *
            ∑ k_lt : {i : Fin m // i < j} → Fin n,
              (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
                mutualInfo2 (stepMmKJoint Q j coin (spliceVec j x_j xOther) k_lt) := by
    rw [Fintype.sum_prod_type]; dsimp only
    simp_rw [Finset.mul_sum]
    have hsw1 : ∀ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
        (∑ k_lt : {i : Fin m // i < j} → Fin n, ∑ x_j : Fin n → Bool,
          Q.coinDist.p coin * ((unifProbDist _).p xOther * (unifProbDist _).p k_lt) *
            ((unifProbDist (Fin n → Bool)).p x_j *
              mutualInfo2 (stepMmKJoint Q j coin (spliceVec j x_j xOther) k_lt))) =
        ∑ x_j : Fin n → Bool, ∑ k_lt : {i : Fin m // i < j} → Fin n,
          Q.coinDist.p coin * ((unifProbDist _).p xOther * (unifProbDist _).p k_lt) *
            ((unifProbDist (Fin n → Bool)).p x_j *
              mutualInfo2 (stepMmKJoint Q j coin (spliceVec j x_j xOther) k_lt)) := fun _ =>
      Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x_j _ => ?_
    refine Finset.sum_congr rfl fun xOther _ => ?_
    refine Finset.sum_congr rfl fun k_lt _ => ?_
    rw [unifProbDist_fin_map_eq j x_j xOther]
    ring
  rw [hprod]
  congr 1
  let F : (Fin m → Fin n → Bool) → ℝ := fun x =>
    (unifProbDist (Fin m → Fin n → Bool)).p x *
      ∑ k_lt : {i : Fin m // i < j} → Fin n,
        (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
          mutualInfo2 (stepMmKJoint Q j coin x k_lt)
  have hcomp : (∑ x_j : Fin n → Bool, ∑ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
      F (spliceVec j x_j xOther)) = ∑ x : Fin m → Fin n → Bool, F x := by
    rw [← Fintype.sum_prod_type (f := fun p : (Fin n → Bool) × ({i : Fin m // i ≠ j} → Fin n → Bool) =>
      F (spliceVec j p.1 p.2))]
    exact (splitXEquiv j).sum_comp F
  rw [show (∑ x_j : Fin n → Bool, ∑ xOther : {i : Fin m // i ≠ j} → Fin n → Bool,
      (unifProbDist (Fin m → Fin n → Bool)).p (spliceVec j x_j xOther) *
        ∑ k_lt : {i : Fin m // i < j} → Fin n,
          (unifProbDist ({i : Fin m // i < j} → Fin n)).p k_lt *
            mutualInfo2 (stepMmKJoint Q j coin (spliceVec j x_j xOther) k_lt)) =
      ∑ x : Fin m → Fin n → Bool, F x from hcomp]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [F]
  rw [prefix_step_mutualInfo_eq Q j coin x]

private theorem icostMulti_aiEasyDist_eq {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) :
    icostMulti Q (aiEasyDist n) =
      ∑ coin : Q.Coin, Q.coinDist.p coin *
        ∑ x : Fin m → Fin n → Bool, (unifProbDist (Fin m → Fin n → Bool)).p x *
          (condEntropy2 (prefixMmJoint Q x coin 0 (Nat.zero_le m)) -
           condEntropy2 (prefixMmJoint Q x coin m (le_refl m))) := by
  classical
  unfold icostMulti condMutualInfo2
  refine Finset.sum_congr rfl fun coin _ => ?_
  congr 1
  have hsnd : ∀ x : Fin m → Fin n → Bool,
      (sndMarginal (multiJointAtCoin Q (aiEasyDist n) coin)).p x =
        (unifProbDist (Fin m → Fin n → Bool)).p x := fun x => by
    unfold sndMarginal multiJointAtCoin mapProbDist prodVecDist; dsimp only
    rw [Finset.sum_comm]
    have hcomm : (∑ z : Fin m → (Fin n → Bool) × Fin n × Bool,
        ∑ mkc : (Fin p → Fin s → Bool) × (Fin m → Fin n × Bool),
          if ((Q.msgMm (fun i => (z i).1)
                  (fun i => bobView (z i).1 (z i).2.1 (z i).2.2) coin, fun i => (z i).2),
                fun i => (z i).1) = (mkc, x) then
            ∏ i : Fin m, (aiEasyDist n).p (z i) else 0) =
        ∑ z : Fin m → (Fin n → Bool) × Fin n × Bool,
          if (fun i => (z i).1) = x then ∏ i : Fin m, (aiEasyDist n).p (z i) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hx : (fun i => (z i).1) = x
      · simp [hx]
      · simp [hx]
    have hsum_z : (∑ z : Fin m → (Fin n → Bool) × Fin n × Bool,
        ∑ mkc : (Fin p → Fin s → Bool) × (Fin m → Fin n × Bool),
          if ((Q.msgMm (fun i => (z i).1)
                  (fun i => bobView (z i).1 (z i).2.1 (z i).2.2) coin, fun i => (z i).2),
                fun i => (z i).1) = (mkc, x) then
            ∏ i : Fin m, (aiEasyDist n).p (z i) else 0) =
        (unifProbDist (Fin m → Fin n → Bool)).p x := by
      rw [hcomm]
      let eZ : (Fin m → (Fin n → Bool) × Fin n × Bool) ≃
          ((Fin m → Fin n → Bool) × (Fin m → Fin n × Bool)) :=
        { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
          invFun := fun xkc i => (xkc.1 i, xkc.2 i)
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← (Fintype.sum_equiv eZ.symm
          (fun xkc : (Fin m → Fin n → Bool) × (Fin m → Fin n × Bool) =>
            if xkc.1 = x then ∏ i : Fin m, (aiEasyDist n).p (xkc.1 i, xkc.2 i) else 0)
          (fun z : Fin m → (Fin n → Bool) × Fin n × Bool =>
            if (fun i => (z i).1) = x then ∏ i : Fin m, (aiEasyDist n).p (z i) else 0)
          (fun _ => rfl)), Fintype.sum_prod_type]
      have hx' : ∀ x' : Fin m → Fin n → Bool, (∑ kc : Fin m → Fin n × Bool,
          if x' = x then ∏ i : Fin m, (aiEasyDist n).p (x' i, kc i) else 0) =
          if x' = x then ∏ i : Fin m, ∑ kc : Fin n × Bool, (aiEasyDist n).p (x i, kc) else 0 :=
        fun x' => by
          by_cases hxx : x' = x
          · subst hxx; simp only [↓reduceIte]
            exact (Fintype.prod_sum (fun i kc => (aiEasyDist n).p (x' i, kc))).symm
          · simp [hxx]
      simp_rw [hx', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hmarg : ∀ i : Fin m, ∑ kc : Fin n × Bool, (aiEasyDist n).p (x i, kc) = ((2 : ℝ) ^ n)⁻¹ :=
        fun i => by
          rw [Fintype.sum_prod_type]
          have hk : ∀ k : Fin n, ∑ c : Bool, (aiEasyDist n).p (x i, k, c) = ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ :=
            fun k => by rw [Fintype.sum_bool]; cases hx : x i k <;> simp [aiEasyDist, hx]
          simp_rw [hk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hn.ne', h2]
      simp_rw [hmarg, Finset.prod_const, Finset.card_fin, ← inv_pow, ← pow_mul]
      simp only [unifProbDist, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm n m]
      push_cast; rw [inv_pow]
    exact hsum_z
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsnd x]
  congr 1
  have hx_pos : 0 < (sndMarginal (multiJointAtCoin Q (aiEasyDist n) coin)).p x := by
    rw [hsnd x]; unfold unifProbDist; dsimp only; positivity
  let eKC : (Fin m → Fin n) → (Fin m → Fin n × Bool) := fun k i => (k i, x i (k i))
  have heKC : Function.Injective eKC := fun k₁ k₂ h => by
    funext i; exact congrArg Prod.fst (congrFun h i)
  have hmap : condFst (multiJointAtCoin Q (aiEasyDist n) coin) x =
      mapProbDist (fun mk : (Fin p → Fin s → Bool) × (Fin m → Fin n) => (mk.1, eKC mk.2))
        (prefixMmJoint Q x coin m (le_refl m)) := by
    ext ⟨mm, kc⟩
    rw [condFst_p_of_pos _ hx_pos, hsnd x]
    have hx_val : (unifProbDist (Fin m → Fin n → Bool)).p x = ((2 : ℝ) ^ (m * n))⁻¹ := by
      unfold unifProbDist; dsimp only
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm n m]
      push_cast; rfl
    rw [hx_val]
    have hmap_p : (mapProbDist (fun mk : (Fin p → Fin s → Bool) × (Fin m → Fin n) => (mk.1, eKC mk.2))
        (prefixMmJoint Q x coin m (le_refl m))).p (mm, kc) =
        if kc = eKC (fun i => (kc i).1) ∧
            Q.msgMm x (fun i => bobView (x i) (kc i).1 (x i (kc i).1)) coin = mm then
          ((n : ℝ) ^ m : ℝ)⁻¹ else 0 := by
      unfold prefixMmJoint; unfold mapProbDist; dsimp only
      have hswap_w : (∑ ω : (Fin p → Fin s → Bool) × (Fin m → Fin n),
          if (ω.1, eKC ω.2) = (mm, kc) then ∑ k : Fin m → Fin n,
            if (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin,
                fun i : Fin m => k ⟨i.1, lt_of_lt_of_le i.2 (le_refl m)⟩) = ω then
              (unifProbDist (Fin m → Fin n)).p k else 0 else 0) =
          ∑ k : Fin m → Fin n,
            if (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin, eKC k) = (mm, kc) then
              (unifProbDist (Fin m → Fin n)).p k else 0 := by
        calc _ = ∑ ω, ∑ k : Fin m → Fin n, if (ω.1, eKC ω.2) = (mm, kc) then
              if (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin, k) = ω then
                (unifProbDist (Fin m → Fin n)).p k else 0 else 0 :=
            Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
          _ = ∑ k : Fin m → Fin n, ∑ ω, if (ω.1, eKC ω.2) = (mm, kc) then
              if (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin, k) = ω then
                (unifProbDist (Fin m → Fin n)).p k else 0 else 0 := Finset.sum_comm
          _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            let M := Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin
            rw [Finset.sum_eq_single (M, k)
              (fun ω _ hne => by split_ifs with h1 h2 <;> first | rfl | exact absurd h2.symm hne)
              (fun h => absurd (Finset.mem_univ _) h)]
            rw [ite_tt (rfl : (Q.msgMm x (fun i => bobView (x i) (k i) (x i (k i))) coin, k) = (M, k))]
      rw [hswap_w]
      have hunif_m : ∀ k : Fin m → Fin n, (unifProbDist (Fin m → Fin n)).p k = ((n : ℝ) ^ m : ℝ)⁻¹ :=
        fun _ => by simp [unifProbDist, Fintype.card_fin]
      simp_rw [hunif_m]
      by_cases he : kc = eKC (fun i => (kc i).1)
      · rw [Finset.sum_eq_single (fun i => (kc i).1) (fun k _ hk => ite_ff
            fun h => hk (heKC ((congrArg Prod.snd h).trans he))) (fun h => absurd (Finset.mem_univ _) h)]
        by_cases hmm : Q.msgMm x (fun i => bobView (x i) (kc i).1 (x i (kc i).1)) coin = mm
        · rw [ite_tt (Prod.ext hmm he.symm), ite_tt ⟨he, hmm⟩]
        · rw [ite_ff fun h => hmm (congrArg Prod.fst h), ite_ff fun h => hmm h.2]
      · rw [Finset.sum_eq_zero (fun k _ => ite_ff fun h => by
          have hs : eKC k = kc := congrArg Prod.snd h
          exact he (by rw [← hs])),
          ite_ff fun h => he h.1]
    rw [hmap_p]
    conv_lhs => unfold multiJointAtCoin mapProbDist prodVecDist; dsimp only
    let eZ : (Fin m → (Fin n → Bool) × Fin n × Bool) ≃
        ((Fin m → Fin n → Bool) × (Fin m → Fin n × Bool)) :=
      { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        invFun := fun xkc i => (xkc.1 i, xkc.2 i)
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← (Fintype.sum_equiv eZ.symm
        (fun xkc : (Fin m → Fin n → Bool) × (Fin m → Fin n × Bool) =>
          if ((Q.msgMm xkc.1 (fun i => bobView (xkc.1 i) (xkc.2 i).1 (xkc.2 i).2) coin, xkc.2),
              xkc.1) = ((mm, kc), x) then
            ∏ i : Fin m, (aiEasyDist n).p (xkc.1 i, xkc.2 i) else 0)
        (fun z : Fin m → (Fin n → Bool) × Fin n × Bool =>
          if ((Q.msgMm (fun i => (z i).1)
                (fun i => bobView (z i).1 (z i).2.1 (z i).2.2) coin, fun i => (z i).2),
              fun i => (z i).1) = ((mm, kc), x) then
            ∏ i : Fin m, (aiEasyDist n).p (z i) else 0)
        (fun _ => rfl)), Fintype.sum_prod_type]
    have hx' : ∀ x' : Fin m → Fin n → Bool, (∑ kc' : Fin m → Fin n × Bool,
        if ((Q.msgMm x' (fun i => bobView (x' i) (kc' i).1 (kc' i).2) coin, kc'), x') =
            ((mm, kc), x) then
          ∏ i : Fin m, (aiEasyDist n).p (x' i, kc' i) else 0) =
        if x' = x then
          if kc = eKC (fun i => (kc i).1) ∧
              Q.msgMm x (fun i => bobView (x i) (kc i).1 (x i (kc i).1)) coin = mm then
            ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ ^ m else 0 else 0 := fun x' => by
      by_cases hxx : x' = x
      · subst hxx; simp only [↓reduceIte]
        have hkc' : ∀ kc' : Fin m → Fin n × Bool,
            (if ((Q.msgMm x' (fun i => bobView (x' i) (kc' i).1 (kc' i).2) coin, kc'), x') =
                ((mm, kc), x') then
              ∏ i : Fin m, (aiEasyDist n).p (x' i, kc' i) else 0) =
            if kc' = kc then
              if Q.msgMm x' (fun i => bobView (x' i) (kc i).1 (kc i).2) coin = mm then
                ∏ i : Fin m, (aiEasyDist n).p (x' i, kc i) else 0 else 0 := fun kc' => by
          by_cases hcc : kc' = kc
          · subst hcc; simp
          · simp [hcc]
        simp_rw [hkc', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_cases heasy : ∀ i : Fin m, x' i (kc i).1 = (kc i).2
        · have heq_kc : kc = eKC (fun i => (kc i).1) := funext fun i => Prod.ext rfl (heasy i).symm
          have hprod : ∏ i : Fin m, (aiEasyDist n).p (x' i, kc i) = ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ ^ m := by
            have ht : ∀ i, (aiEasyDist n).p (x' i, kc i) = ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ := fun i => by
              simp [aiEasyDist, heasy i]
            simp [ht]
          have hmsg : (fun i : Fin m => bobView (x' i) (kc i).1 (kc i).2) =
              fun i => bobView (x' i) (kc i).1 (x' i (kc i).1) := by
            funext i; rw [heasy i]
          by_cases hmm : Q.msgMm x' (fun i => bobView (x' i) (kc i).1 (x' i (kc i).1)) coin = mm
          · rw [hmsg, hprod]; simp only [eq_true heq_kc, eq_true hmm, and_self, ↓reduceIte]
          · rw [hmsg]; simp only [eq_false hmm, and_false, ↓reduceIte]
        · push Not at heasy
          rcases heasy with ⟨i₀, hi₀⟩
          have hne_kc : kc ≠ eKC (fun i => (kc i).1) := fun h =>
            hi₀ (congrArg Prod.snd (congrFun h i₀)).symm
          have hzero : ∏ i : Fin m, (aiEasyDist n).p (x' i, kc i) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            simp [aiEasyDist, hi₀]
          simp only [eq_false hne_kc, false_and, ↓reduceIte, hzero, ite_self]
      · simp [hxx]
    simp_rw [hx', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : kc = eKC (fun i => (kc i).1) ∧
        Q.msgMm x (fun i => bobView (x i) (kc i).1 (x i (kc i).1)) coin = mm
    · rw [ite_tt hc, ite_tt hc]
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have h2 : (2 : ℝ) ^ (m * n) ≠ 0 := by positivity
      conv_lhs => arg 1; rw [inv_pow, mul_pow, ← pow_mul, mul_comm n m, mul_inv]
      field_simp [hn.ne', h2]
    · rw [ite_ff hc, ite_ff hc, zero_div]
  let _ : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [hmap, mutualInfo2_map_snd_inj eKC heKC,
    mutualInfo2_eq_entropy2_sub_condEntropy2, condEntropy2_prefixMmJoint_zero]

/-- **CCK10 Theorem 3.2 (Direct Sum Theorem for `AI_n`, `thm_3_2_direct_sum`):**
For every public-coin `[p, s, ε]`-protocol `Q` solving `MULTI-AI_{m,n}` (`m ≥ 1`, `n ≥ 1`),
every coordinate `j : Fin m` defines a public-coin `ε`-error `AI_n` protocol `directSumProto Q j`
of transcript length `≤ 2 * p * s + 1`, and there exists `j₀ : Fin m` with
`m · icost^B_{μ₀}(P_{j₀}) ≤ icost_{μ₀^{⊗ m}}(Q) ≤ p · s`. -/
theorem thm_3_2_direct_sum {m n p s : Nat} [NeZero m] [NeZero n]
    (Q : MultiAIPubProto m n p s) {ε : ℝ} (hQ : Q.SolvesWithErr ε) :
    (∀ j : Fin m, (directSumProto Q j).C ≤ 2 * p * s + 1 ∧
      ∀ x k c,
        ∑ r' : (directSumProto Q j).PubCoin, (directSumProto Q j).pubDist.p r' *
          probEvent (((directSumProto Q j).priv r').transcriptDist x (bobView x k c))
            (fun τ => ((directSumProto Q j).priv r').out τ ≠ aiFn x k c) ≤ ε) ∧
    ∃ j₀ : Fin m,
      (m : ℝ) * icostBPub (directSumProto Q j₀) (aiEasyDist n) ≤
        icostMulti Q (aiEasyDist n) ∧
      icostMulti Q (aiEasyDist n) ≤ (p * s : ℝ) := by
  refine ⟨fun j => ⟨le_rfl, directSumProto_worstCase_err Q hQ j⟩, ?_⟩
  have hsum : (∑ j : Fin m, icostBPub (directSumProto Q j) (aiEasyDist n)) =
      icostMulti Q (aiEasyDist n) := by
    simp_rw [directSum_icostB_eq_step]
    rw [Finset.sum_comm]
    have hcoin : ∀ coin : Q.Coin,
        (∑ j : Fin m, Q.coinDist.p coin * ∑ x : Fin m → Fin n → Bool,
            (unifProbDist (Fin m → Fin n → Bool)).p x *
              (condEntropy2 (prefixMmJoint Q x coin j.1 j.isLt.le) -
               condEntropy2 (prefixMmJoint Q x coin (j.1 + 1) j.isLt))) =
          Q.coinDist.p coin * ∑ x : Fin m → Fin n → Bool,
            (unifProbDist (Fin m → Fin n → Bool)).p x *
              (condEntropy2 (prefixMmJoint Q x coin 0 (Nat.zero_le m)) -
               condEntropy2 (prefixMmJoint Q x coin m (le_refl m))) := fun coin => by
      rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      let g : Nat → ℝ := fun t => if h : t ≤ m then condEntropy2 (prefixMmJoint Q x coin t h) else 0
      have hterm : ∀ j : Fin m,
          condEntropy2 (prefixMmJoint Q x coin j.1 j.isLt.le) -
            condEntropy2 (prefixMmJoint Q x coin (j.1 + 1) j.isLt) = g j.1 - g (j.1 + 1) :=
        fun j => by simp only [g, j.isLt.le, Nat.succ_le_of_lt j.isLt, ↓reduceDIte]
      simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun t => g t - g (t + 1))]
      rw [Finset.sum_range_sub']; simp [g]
    simp_rw [hcoin, ← icostMulti_aiEasyDist_eq Q]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (fun j => icostBPub (directSumProto Q j) (aiEasyDist n)) Finset.univ_nonempty
  refine ⟨j₀, ?_, icostMulti_le_ps Q (aiEasyDist n)⟩
  calc (m : ℝ) * icostBPub (directSumProto Q j₀) (aiEasyDist n)
      = ∑ _ : Fin m, icostBPub (directSumProto Q j₀) (aiEasyDist n) := by simp [Finset.sum_const]
    _ ≤ ∑ j : Fin m, icostBPub (directSumProto Q j) (aiEasyDist n) :=
          Finset.sum_le_sum fun j _ => hj₀ j (Finset.mem_univ j)
    _ = icostMulti Q (aiEasyDist n) := hsum

/-- **CCK10 Theorem 3.1 (`MULTI-AI_{m,n}` Lower Bound, `thm_3_1_multi_ai_lb`):**
Every `[p, s, 1 / (log₂ n)²]`-protocol `Q` (even with private coins `MultiAIPrivProto`)
solving `MULTI-AI_{m,n}` with `1 ≤ m` and `n ≥ 2 ^ 9600` satisfies
`p * s ≥ (1 / 4800) * min m n`. -/
theorem thm_3_1_multi_ai_lb {m n p s : Nat} [NeZero m] [NeZero n]
    (hn_ge : 2 ^ 9600 ≤ n) (Q : MultiAIPrivProto m n p s)
    (hQ : Q.SolvesWithErr (1 / (Real.logb 2 n) ^ 2)) :
    (1 / 4800 : ℝ) * (min (m : ℝ) (n : ℝ)) ≤ (p * s : ℝ) := by
  obtain ⟨hproto, j₀, hm_le, hicost_le⟩ := thm_3_2_direct_sum Q.toPub hQ
  obtain ⟨hC_le, hwc⟩ := hproto j₀
  have htr := thm_2_3_ai_icost_tradeoff_pub_worstCase hn_ge (directSumProto Q.toPub j₀) hwc
  rcases htr with hA | hB
  · have hA_C : icostAPub (directSumProto Q.toPub j₀) (aiEasyDist n) ≤ ((2 * p * s + 1 : Nat) : ℝ) :=
      le_trans (icostAPub_le_C (directSumProto Q.toPub j₀) (aiEasyDist n)) (by exact_mod_cast hC_le)
    have hps_n : (1 / 480 : ℝ) * (n : ℝ) ≤ 2 * (p * s : ℝ) + 1 := by
      have hcast : ((2 * p * s + 1 : Nat) : ℝ) = 2 * (p * s : ℝ) + 1 := by push_cast; ring
      linarith
    have hn_ge_real : (2 : ℝ) ^ 9600 ≤ (n : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hn_ge
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have hn4800 : (4800 : ℝ) ≤ (n : ℝ) :=
      le_trans (by norm_num : (4800 : ℝ) ≤ (2 : ℝ) ^ 13)
        (le_trans (pow_le_pow_right₀ (by norm_num) (by decide : 13 ≤ 9600)) hn_ge_real)
    have hmul480 : (n : ℝ) ≤ 960 * ((p : ℝ) * (s : ℝ)) + 480 := by
      have h := mul_le_mul_of_nonneg_left hps_n (by norm_num : (0 : ℝ) ≤ 480)
      linarith [show (480 : ℝ) * ((1 / 480 : ℝ) * (n : ℝ)) = (n : ℝ) by ring,
        show (480 : ℝ) * (2 * ((p : ℝ) * (s : ℝ)) + 1) = 960 * ((p : ℝ) * (s : ℝ)) + 480 by ring]
    have h5 : 5 * (n : ℝ) ≤ 4800 * ((p : ℝ) * (s : ℝ)) + 2400 := by linarith only [hmul480]
    have h4 : (2400 : ℝ) ≤ 4 * (n : ℝ) := by linarith only [hn4800]
    have h4800 : (n : ℝ) ≤ 4800 * ((p : ℝ) * (s : ℝ)) := by linarith only [h5, h4]
    have hps_ge : (1 / 4800 : ℝ) * (n : ℝ) ≤ (p * s : ℝ) := by
      rw [mul_comm (1 / 4800 : ℝ) (n : ℝ), ← div_eq_mul_one_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 4800),
        mul_comm ((p : ℝ) * (s : ℝ)) 4800]
      exact h4800
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hps_ge
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have hmul := mul_le_mul_of_nonneg_left hB hm_pos.le
    have hps_ge : (1 / 4800 : ℝ) * (m : ℝ) ≤ (p * s : ℝ) := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hps_ge
end MultiAIDirectSum

end PNP.CCK10MultiAIDirectSumCore
