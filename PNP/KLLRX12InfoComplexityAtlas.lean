/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLLRX12ZeroCommRelaxedPartCore
import PNP.KLLRX12RejectionCompressionCore
import PNP.KLLRX12InfoBoundHierarchyTheorem
import PNP.DeterministicQueryLiftingCore
import PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
import PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
import PNP.BNS92SharpnessAndWitnessTheorem
import PNP.SherstovDiscrepancyAndCommLB
import PNP.SpectralSensitivityAdv1EquivCore
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HHL20SignRankVsDiscrepancyAtlas

/-!
# Synthesis Atlas: Information Complexity Lower Bounds via Zero-Communication Protocols

Zero-black-box synthesis for Kerenidis, Laplante, Lerays, Roland, and Xiao, *"Lower Bounds on
Information Complexity via Zero-Communication Protocols and Applications"*, *FOCS 2012*
(`https://doi.org/10.1109/FOCS.2012.68`), *SICOMP* **44**(5):1550–1572, 2015
(`https://doi.org/10.1137/130928273`), `arXiv:1204.1505v2` (`https://doi.org/10.48550/arXiv.1204.1505`),
with zero direct `Mathlib` imports (`PNP.*` only): `IC_μ(π) ≤ π.C`, inline `ic_direct_sum`, `Cor 1.4`,
`Sherstov`/`CHHS23`/`IP_n` bridges, clocked `Type 0` `BMPolyTimeFn` witnesses, and 4-barrier capstones.
-/

set_option autoImplicit false

namespace PNP.KLLRX12InfoComplexityAtlas

open scoped BigOperators Classical Matrix
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist)
open PNP.Dinur23HellingerAndMissingElementCore (piProbDist)
open PNP.LRT22EntropyAndInfoTheoryCore (FinDist log2 log_two_pos log_two_ne_zero log2_one log2_two
  log2_mul log2_div log2_pow log2_le_log2 negMulLog2 negMulLog2_nonneg binEntropy binEntropy_le_one
  entropyOf entropy condEntropy condEntropy_nonneg condEntropy_eq_entropy_pair_sub
  entropy_comp_equiv condEntropy_comp_equiv_right entropy_pair_comm condEntropy_le_entropy
  condEntropy_le_of_det)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.KLLRX12ZeroCommRelaxedPartCore
open PNP.KLLRX12RejectionCompressionCore
open PNP.KLLRX12InfoBoundHierarchyTheorem

/-! ## Section 1: `IC_μ(π) ≤ π.C`, Deterministic Embedding, Inline `IC` Direct Sum, & `Cor 1.4` -/

private def alicePrefConsistent {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (rPub : π.Pub) : (m : ℕ) → m ≤ π.C → (Fin m → Bool) → π.PrivA → Prop
  | 0, _, _, _ => True
  | m + 1, hm, pref, rA =>
      let prev : Fin m → Bool := fun i => pref i.castSucc
      alicePrefConsistent π x rPub m (Nat.le_of_succ_le hm) prev rA ∧
        (π.owner ⟨m, hm⟩ rPub prev = false → π.aliceStep ⟨m, hm⟩ rPub prev x rA = pref (Fin.last m))
private def bobPrefConsistent {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (y : Y) (rPub : π.Pub) : (m : ℕ) → m ≤ π.C → (Fin m → Bool) → π.PrivB → Prop
  | 0, _, _, _ => True
  | m + 1, hm, pref, rB =>
      let prev : Fin m → Bool := fun i => pref i.castSucc
      bobPrefConsistent π y rPub m (Nat.le_of_succ_le hm) prev rB ∧
        (π.owner ⟨m, hm⟩ rPub prev = true → π.bobStep ⟨m, hm⟩ rPub prev y rB = pref (Fin.last m))
private theorem evalPrefix_iff_prefConsistent {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) (rPub : π.Pub) (rA : π.PrivA) (rB : π.PrivB) :
    ∀ (m : ℕ) (hm : m ≤ π.C) (pref : Fin m → Bool), π.evalPrefix x y rPub rA rB m hm = pref ↔
      alicePrefConsistent π x rPub m hm pref rA ∧ bobPrefConsistent π y rPub m hm pref rB
  | 0, _, _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => funext fun i => Fin.elim0 i⟩
  | m + 1, hm, pref => by
      let hm' := Nat.le_of_succ_le hm; let prev : Fin m → Bool := fun i => pref i.castSucc
      have hsnoc : π.evalPrefix x y rPub rA rB (m + 1) hm = pref ↔
          π.evalPrefix x y rPub rA rB m hm' = prev ∧
          (if π.owner ⟨m, hm⟩ rPub (π.evalPrefix x y rPub rA rB m hm') = false
           then π.aliceStep ⟨m, hm⟩ rPub (π.evalPrefix x y rPub rA rB m hm') x rA
           else π.bobStep ⟨m, hm⟩ rPub (π.evalPrefix x y rPub rA rB m hm') y rB) = pref (Fin.last m) :=
        ⟨fun heq => ⟨funext fun i => by
            simpa [TwoPartyProtocol.evalPrefix, Fin.snoc_castSucc, prev] using congrFun heq i.castSucc,
          by simpa [TwoPartyProtocol.evalPrefix, Fin.snoc_last] using congrFun heq (Fin.last m)⟩,
         fun ⟨hp, hb⟩ => funext fun i => Fin.lastCases
          (by simpa [TwoPartyProtocol.evalPrefix, Fin.snoc_last] using hb)
          (fun j => by simpa [TwoPartyProtocol.evalPrefix, Fin.snoc_castSucc, prev] using congrFun hp j) i⟩
      rw [hsnoc]; refine ⟨fun ⟨hp, hb⟩ => ?_, fun ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ => ?_⟩
      · rw [hp] at hb; obtain ⟨ha1, hb1⟩ := (evalPrefix_iff_prefConsistent π x y rPub rA rB m hm' prev).mp hp
        refine ⟨⟨ha1, fun ho => ?_⟩, ⟨hb1, fun ho => ?_⟩⟩
        · change π.owner ⟨m, hm⟩ rPub prev = false at ho; simp only [ho, ↓reduceIte] at hb; exact hb
        · change π.owner ⟨m, hm⟩ rPub prev = true at ho; simp only [ho, Bool.true_eq_false, ↓reduceIte] at hb; exact hb
      · have hp := (evalPrefix_iff_prefConsistent π x y rPub rA rB m hm' prev).mpr ⟨ha1, hb1⟩
        refine ⟨hp, ?_⟩; rw [hp]; cases ho : π.owner ⟨m, hm⟩ rPub prev <;>
          [exact (by simp only [↓reduceIte]; exact ha2 ho);
           exact (by simp only [Bool.true_eq_false, ↓reduceIte]; exact hb2 ho)]

private theorem sum_transcriptDist_prefix_product {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) (rPub : π.Pub) (m : ℕ) (hm : m ≤ π.C) (pref : Fin m → Bool) :
    (∑ τ : Fin π.C → Bool, if transcriptPrefix τ m hm = pref then (π.transcriptDist x y).p (rPub, τ) else 0) =
    (π.pubDist.p rPub * probOf π.privADist (alicePrefConsistent π x rPub m hm pref)) *
      probOf π.privBDist (bobPrefConsistent π y rPub m hm pref) := by
  unfold TwoPartyProtocol.transcriptDist probOf; dsimp only
  simp_rw [show ∀ τ : Fin π.C → Bool,
    (if transcriptPrefix τ m hm = pref then π.pubDist.p rPub * ∑ rA : π.PrivA, ∑ rB : π.PrivB,
        if π.evalBits x y rPub rA rB = τ then π.privADist.p rA * π.privBDist.p rB else 0 else 0) =
    π.pubDist.p rPub * ∑ rA : π.PrivA, ∑ rB : π.PrivB,
      if transcriptPrefix τ m hm = pref ∧ π.evalBits x y rPub rA rB = τ then
        π.privADist.p rA * π.privBDist.p rB else 0 by
    intro τ; split_ifs with h
    · congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [h]
    · symm; rw [mul_eq_zero]; exact Or.inr (Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [h])]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset π.PrivB))]
  have heval : ∀ (rA : π.PrivA) (rB : π.PrivB),
      (∑ τ : Fin π.C → Bool, if transcriptPrefix τ m hm = pref ∧ π.evalBits x y rPub rA rB = τ then
          π.privADist.p rA * π.privBDist.p rB else 0) =
      if π.evalPrefix x y rPub rA rB m hm = pref then π.privADist.p rA * π.privBDist.p rB else 0 := fun rA rB => by
    have hpre : transcriptPrefix (π.evalBits x y rPub rA rB) m hm = π.evalPrefix x y rPub rA rB m hm := by
      have : ∀ (k : ℕ) (hk : k ≤ π.C) (hm_k : m ≤ k),
          transcriptPrefix (π.evalPrefix x y rPub rA rB k hk) m hm_k = π.evalPrefix x y rPub rA rB m hm := by
        intro k hk hm_k; induction k with
        | zero => have hm0 := Nat.eq_zero_of_le_zero hm_k; subst hm0; exact funext fun i => Fin.elim0 i
        | succ r ih =>
            rcases Nat.of_le_succ hm_k with hle | heq
            · rw [← ih (Nat.le_of_succ_le hk) hle]; ext i; dsimp only [transcriptPrefix, TwoPartyProtocol.evalPrefix]
              exact Fin.snoc_castSucc _ _ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
            · subst heq; ext _; rfl
      exact this π.C le_rfl hm
    rw [Finset.sum_eq_single (π.evalBits x y rPub rA rB)]
    · simp [hpre]
    · intro τ _ hne; simp [hne.symm]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  simp_rw [heval]
  suffices h : (∑ rA : π.PrivA, ∑ rB : π.PrivB,
      if π.evalPrefix x y rPub rA rB m hm = pref then π.privADist.p rA * π.privBDist.p rB else 0) =
      probOf π.privADist (alicePrefConsistent π x rPub m hm pref) *
      probOf π.privBDist (bobPrefConsistent π y rPub m hm pref) by rw [Finset.sum_comm, h]; unfold probOf; ring
  unfold probOf; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun rA _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rB _ => ?_; simp only [evalPrefix_iff_prefConsistent]
  by_cases ha : alicePrefConsistent π x rPub m hm pref rA <;>
    by_cases hb : bobPrefConsistent π y rPub m hm pref rB <;> simp [ha, hb]

/-- **Universal Communication-Upper-Bounds-Information Inequality (`internalInfoCost_le_cost`):**
For EVERY two-party interactive protocol `π` and input distribution `μ`, `IC_μ(π) ≤ π.C`. -/
theorem internalInfoCost_le_cost {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) : internalInfoCost π μ ≤ (π.C : ℝ) := by
  set D := protoJointFinDist π μ
  let rvPref (m : ℕ) (hm : m ≤ π.C) (ω : (X × Y) × Transcript π) : π.Pub × (Fin m → Bool) :=
    (ω.2.1, transcriptPrefix ω.2.2 m hm)
  let infoAt (m : ℕ) (hm : m ≤ π.C) : ℝ :=
    (condEntropy D (rvPref m hm) (fun ω => ω.1.2) - condEntropy D (rvPref m hm) Prod.fst) +
    (condEntropy D (rvPref m hm) (fun ω => ω.1.1) - condEntropy D (rvPref m hm) Prod.fst)
  have hmap_pref : ∀ (m : ℕ) (hm : m ≤ π.C) (p : π.Pub × (Fin m → Bool)) (xy : X × Y),
      (D.map (fun ω => (rvPref m hm ω, ω.1))).prob (p, xy) =
        μ.p xy * ((π.pubDist.p p.1 * probOf π.privADist (alicePrefConsistent π xy.1 p.1 m hm p.2)) *
          probOf π.privBDist (bobPrefConsistent π xy.2 p.1 m hm p.2)) := fun m hm p xy => by
    rw [← sum_transcriptDist_prefix_product π xy.1 xy.2 p.1 m hm p.2, Finset.mul_sum]
    unfold FinDist.map; dsimp only [D, protoJointFinDist, rvPref]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single xy]
    · simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single p.1]
      · refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases ht : transcriptPrefix τ m hm = p.2 <;>
          [simp [ht]; (simp [ht]; intro h; exact absurd (congrArg Prod.snd h) ht)]
      · intro r' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro xy' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have h0 : ∀ hm : 0 ≤ π.C, infoAt 0 hm = 0 := fun hm => by
    have hp0 : ∀ (p : π.Pub × (Fin 0 → Bool)) (xy : X × Y),
        (D.map (fun ω => (rvPref 0 hm ω, ω.1))).prob (p, xy) = μ.p xy * π.pubDist.p p.1 := fun p xy => by
      rw [hmap_pref 0 hm p xy]; simp [alicePrefConsistent, bobPrefConsistent, probOf_true]
    have hP0 : ∀ p : π.Pub × (Fin 0 → Bool), (D.map (rvPref 0 hm)).prob p = π.pubDist.p p.1 := fun p => by
      rw [← FinDist.map_pair_fst D (rvPref 0 hm) Prod.fst p]; simp_rw [hp0, ← Finset.sum_mul, μ.sum_one, one_mul]
    have hXY : condEntropy D (rvPref 0 hm) Prod.fst = entropy D (rvPref 0 hm) := by
      unfold condEntropy entropy entropyOf
      have hpt : ∀ xy : X × Y, (D.map Prod.fst).prob xy *
          (∑ p : π.Pub × (Fin 0 → Bool), negMulLog2 ((D.map (fun ω => (rvPref 0 hm ω, ω.1))).prob (p, xy) /
              (D.map Prod.fst).prob xy)) =
          (D.map Prod.fst).prob xy * ∑ p : π.Pub × (Fin 0 → Bool), negMulLog2 (π.pubDist.p p.1) := fun xy => by
        have hμxy : (D.map Prod.fst).prob xy = μ.p xy := by
          rw [← FinDist.map_pair_snd D (rvPref 0 hm) Prod.fst xy]; simp_rw [hp0, ← Finset.mul_sum]
          have hcard1 : (∑ p : π.Pub × (Fin 0 → Bool), π.pubDist.p p.1) = 1 := by
            rw [Fintype.sum_prod_type]
            simp_rw [show ∀ r : π.Pub, (∑ _f : Fin 0 → Bool, π.pubDist.p r) = π.pubDist.p r from
              fun r => by simp [Finset.univ_unique]]
            exact π.pubDist.sum_one
          rw [hcard1, mul_one]
        rw [hμxy]; rcases (μ.nonneg xy).eq_or_lt with h0 | hpos
        · simp [← h0]
        · congr 1; exact Finset.sum_congr rfl fun p _ => by rw [hp0 p xy, mul_div_cancel_left₀ _ hpos.ne']
      simp_rw [hpt, ← Finset.sum_mul, (D.map Prod.fst).sum_one, one_mul, hP0]
    linarith [hXY, condEntropy_le_entropy D (rvPref 0 hm) (fun ω => ω.1.2),
      condEntropy_le_entropy D (rvPref 0 hm) (fun ω => ω.1.1),
      condEntropy_le_of_det D (rvPref 0 hm) Prod.fst (fun ω => ω.1.2) ⟨Prod.snd, fun _ _ => rfl⟩,
      condEntropy_le_of_det D (rvPref 0 hm) Prod.fst (fun ω => ω.1.1) ⟨Prod.fst, fun _ _ => rfl⟩]
  have hstep : ∀ (m : ℕ) (hm : m + 1 ≤ π.C), infoAt (m + 1) hm - infoAt m (Nat.le_of_succ_le hm) ≤ 1 := by
    intro m hm; let hm' := Nat.le_of_succ_le hm; let t₀ : Fin π.C := ⟨m, hm⟩
    let rvBit (ω : (X × Y) × Transcript π) : Bool := ω.2.2 t₀
    let eSnoc : (π.Pub × (Fin m → Bool)) × Bool ≃ π.Pub × (Fin (m + 1) → Bool) :=
      { toFun := fun pb => (pb.1.1, Fin.snoc pb.1.2 pb.2)
        invFun := fun p => ((p.1, fun i => p.2 i.castSucc), p.2 (Fin.last m))
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun i =>
          Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc]) i) }
    have hchain : ∀ {β : Type} [Fintype β] [DecidableEq β] (W : (X × Y) × Transcript π → β),
        condEntropy D (rvPref (m + 1) hm) W - condEntropy D (rvPref m hm') W =
          condEntropy D rvBit (fun ω => (rvPref m hm' ω, W ω)) := by
      intro β _ _ W
      rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
      let eW : (Bool × ((π.Pub × (Fin m → Bool)) × β)) ≃ ((π.Pub × (Fin (m + 1) → Bool)) × β) :=
        { toFun := fun q => (eSnoc (q.2.1, q.1), q.2.2)
          invFun := fun p => ((eSnoc.symm p.1).2, ((eSnoc.symm p.1).1, p.2))
          left_inv := fun ⟨_, _, _⟩ => by simp, right_inv := fun ⟨_, _⟩ => by simp }
      have hfun : (fun ω => (rvPref (m + 1) hm ω, W ω)) =
          eW ∘ (fun ω => (rvBit ω, (rvPref m hm' ω, W ω))) := by
        funext ω; dsimp only [Function.comp_apply, eW, eSnoc, rvPref, rvBit]
        exact Prod.ext (Prod.ext rfl (funext fun i => Fin.lastCases
          (by simp [Fin.snoc_last, transcriptPrefix, t₀]) (fun _ => by simp [Fin.snoc_castSucc, transcriptPrefix]) i))
          rfl
      rw [hfun, entropy_comp_equiv]; ring
    rw [show infoAt (m + 1) hm - infoAt m hm' =
        (condEntropy D rvBit (fun ω => (rvPref m hm' ω, ω.1.2)) -
          condEntropy D rvBit (fun ω => (rvPref m hm' ω, ω.1))) +
        (condEntropy D rvBit (fun ω => (rvPref m hm' ω, ω.1.1)) -
          condEntropy D rvBit (fun ω => (rvPref m hm' ω, ω.1))) by
      dsimp only [infoAt]; linarith [hchain (fun ω => ω.1.2), hchain (fun ω => ω.1.1), hchain Prod.fst]]
    let pA (x : X) (pm : π.Pub × (Fin m → Bool)) : ℝ :=
      π.pubDist.p pm.1 * probOf π.privADist (alicePrefConsistent π x pm.1 m hm' pm.2)
    let pB (y : Y) (pm : π.Pub × (Fin m → Bool)) : ℝ := probOf π.privBDist (bobPrefConsistent π y pm.1 m hm' pm.2)
    let pA1 (x : X) (pm : π.Pub × (Fin m → Bool)) (b : Bool) : ℝ :=
      π.pubDist.p pm.1 * probOf π.privADist (alicePrefConsistent π x pm.1 (m + 1) hm (Fin.snoc pm.2 b))
    let pB1 (y : Y) (pm : π.Pub × (Fin m → Bool)) (b : Bool) : ℝ :=
      probOf π.privBDist (bobPrefConsistent π y pm.1 (m + 1) hm (Fin.snoc pm.2 b))
    have hbit_XY : ∀ b pm (xy : X × Y), (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1)))).prob (b, (pm, xy)) =
        μ.p xy * (pA1 xy.1 pm b * pB1 xy.2 pm b) := fun b pm xy => by
      rw [← hmap_pref (m + 1) hm (pm.1, Fin.snoc pm.2 b) xy]
      unfold FinDist.map; refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (rvBit ω = b ∧ rvPref m hm' ω = pm ∧ ω.1 = xy) ↔
          (rvPref (m + 1) hm ω = (pm.1, Fin.snoc pm.2 b) ∧ ω.1 = xy) := by
        dsimp only [rvBit, rvPref]; simp only [Prod.ext_iff]
        exact ⟨fun ⟨hb, ⟨hr, hp⟩, hxy⟩ => ⟨⟨hr, funext fun i => Fin.lastCases
            (by simpa [Fin.snoc_last, transcriptPrefix, t₀] using hb)
            (fun j => by simpa [Fin.snoc_castSucc, transcriptPrefix] using congrFun hp j) i⟩, hxy⟩,
          fun ⟨⟨hr, hp⟩, hxy⟩ => ⟨by simpa [Fin.snoc_last, transcriptPrefix, t₀] using congrFun hp (Fin.last m),
            ⟨hr, funext fun j => by simpa [Fin.snoc_castSucc, transcriptPrefix] using congrFun hp j.castSucc⟩, hxy⟩⟩
      have h1 : (rvBit ω, (rvPref m hm' ω, ω.1)) = (b, (pm, xy)) ↔
          rvBit ω = b ∧ rvPref m hm' ω = pm ∧ ω.1 = xy := by simp [Prod.ext_iff]
      have h2 : (rvPref (m + 1) hm ω, ω.1) = ((pm.1, Fin.snoc pm.2 b), xy) ↔
          rvPref (m + 1) hm ω = (pm.1, Fin.snoc pm.2 b) ∧ ω.1 = xy := by simp [Prod.ext_iff]
      by_cases h : rvBit ω = b ∧ rvPref m hm' ω = pm ∧ ω.1 = xy
      · simp [h1.mpr h, h2.mpr (hiff.mp h)]
      · simp [show ¬ (rvBit ω, (rvPref m hm' ω, ω.1)) = (b, (pm, xy)) from fun hc => h (h1.mp hc),
          show ¬ (rvPref (m + 1) hm ω, ω.1) = ((pm.1, Fin.snoc pm.2 b), xy) from fun hc => h (hiff.mpr (h2.mp hc))]
    have hpm_XY : ∀ pm (xy : X × Y),
        (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, xy) = μ.p xy * (pA xy.1 pm * pB xy.2 pm) := hmap_pref m hm'
    have hmarg_fst : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (R : (X × Y) × Transcript π → γ) (g : γ) (x : X),
        (D.map (fun ω => (R ω, ω.1.1))).prob (g, x) = ∑ y : Y, (D.map (fun ω => (R ω, ω.1))).prob (g, (x, y)) :=
      fun R g x => by
        unfold FinDist.map; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only; simp only [Prod.mk.injEq]; by_cases h : R ω = g ∧ ω.1.1 = x
        · simp only [h.1, h.2, true_and, ↓reduceIte]; rw [Finset.sum_eq_single ω.1.2]
          · simp [← h.2]
          · intro y' _ hne; simp [show ω.1 ≠ (x, y') from fun hc => hne (congrArg Prod.snd hc).symm]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        · simp only [h, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun y _ =>
            by simp [show ¬ (R ω = g ∧ ω.1 = (x, y)) from fun ⟨h1, h2⟩ => h ⟨h1, congrArg Prod.fst h2⟩]
    have hmarg_snd : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (R : (X × Y) × Transcript π → γ) (g : γ) (y : Y),
        (D.map (fun ω => (R ω, ω.1.2))).prob (g, y) = ∑ x : X, (D.map (fun ω => (R ω, ω.1))).prob (g, (x, y)) :=
      fun R g y => by
        unfold FinDist.map; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only; simp only [Prod.mk.injEq]; by_cases h : R ω = g ∧ ω.1.2 = y
        · simp only [h.1, h.2, true_and, ↓reduceIte]; rw [Finset.sum_eq_single ω.1.1]
          · simp [← h.2]
          · intro x' _ hne; simp [show ω.1 ≠ (x', y) from fun hc => hne (congrArg Prod.fst hc).symm]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        · simp only [h, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun x _ =>
            by simp [show ¬ (R ω = g ∧ ω.1 = (x, y)) from fun ⟨h1, h2⟩ => h ⟨h1, congrArg Prod.snd h2⟩]
    have hbit_X : ∀ b pm (x : X), (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1.1)))).prob (b, (pm, x)) =
        pA1 x pm b * ∑ y : Y, μ.p (x, y) * pB1 y pm b := fun b pm x => by
      rw [show (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1.1)))).prob (b, (pm, x)) =
          ∑ y : Y, (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1)))).prob (b, (pm, (x, y))) by
        simpa [FinDist.map, Prod.mk.injEq, and_assoc] using hmarg_fst (fun ω => (rvBit ω, rvPref m hm' ω)) (b, pm) x]
      simp_rw [hbit_XY, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hpm_X : ∀ pm (x : X), (D.map (fun ω => (rvPref m hm' ω, ω.1.1))).prob (pm, x) =
        pA x pm * ∑ y : Y, μ.p (x, y) * pB y pm := fun pm x => by
      rw [hmarg_fst _ pm x]; simp_rw [hpm_XY, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hbit_Y : ∀ b pm (y : Y), (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1.2)))).prob (b, (pm, y)) =
        pB1 y pm b * ∑ x : X, μ.p (x, y) * pA1 x pm b := fun b pm y => by
      rw [show (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1.2)))).prob (b, (pm, y)) =
          ∑ x : X, (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1)))).prob (b, (pm, (x, y))) by
        simpa [FinDist.map, Prod.mk.injEq, and_assoc] using hmarg_snd (fun ω => (rvBit ω, rvPref m hm' ω)) (b, pm) y]
      simp_rw [hbit_XY, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hpm_Y : ∀ pm (y : Y), (D.map (fun ω => (rvPref m hm' ω, ω.1.2))).prob (pm, y) =
        pB y pm * ∑ x : X, μ.p (x, y) * pA x pm := fun pm y => by
      rw [hmarg_snd _ pm y]; simp_rw [hpm_XY, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hcond_fiber_le : ∀ {γ : Type} [Fintype γ] [DecidableEq γ]
        (G : (X × Y) × Transcript π → γ) (pm : π.Pub × (Fin m → Bool)) (g : γ),
        (D.map (fun ω => (rvPref m hm' ω, G ω))).prob (pm, g) *
          (∑ b : Bool, negMulLog2 ((D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).prob (b, (pm, g)) /
              (D.map (fun ω => (rvPref m hm' ω, G ω))).prob (pm, g))) ≤
        (D.map (fun ω => (rvPref m hm' ω, G ω))).prob (pm, g) := fun G pm g => by
      set pg := (D.map (fun ω => (rvPref m hm' ω, G ω))).prob (pm, g)
      rcases (show 0 ≤ pg from (D.map _).nonneg (pm, g)).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · conv_rhs => rw [← mul_one pg]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le; rw [Fintype.sum_bool]
        have hpSum : (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).prob (true, (pm, g)) +
            (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).prob (false, (pm, g)) = pg := by
          have hs := FinDist.map_pair_snd D rvBit (fun ω => (rvPref m hm' ω, G ω)) (pm, g)
          rwa [Fintype.sum_bool] at hs
        have hpFalse : (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).prob (false, (pm, g)) / pg =
            1 - (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).prob (true, (pm, g)) / pg := by
          have : (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).prob (true, (pm, g)) / pg +
              (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).prob (false, (pm, g)) / pg = 1 := by
            rw [← add_div, hpSum, div_self hpos.ne']
          linarith only [this]
        rw [hpFalse]
        have hfn := (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).nonneg (false, (pm, g))
        exact binEntropy_le_one (div_nonneg ((D.map _).nonneg _) hpos.le)
          ((div_le_one hpos).mpr (by linarith only [hpSum, hfn]))
    have hcond_group : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (G : (X × Y) × Transcript π → γ),
        condEntropy D rvBit (fun ω => (rvPref m hm' ω, G ω)) =
          ∑ pm : π.Pub × (Fin m → Bool), ∑ g : γ, (D.map (fun ω => (rvPref m hm' ω, G ω))).prob (pm, g) *
            ∑ b : Bool, negMulLog2 ((D.map (fun ω => (rvBit ω, (rvPref m hm' ω, G ω)))).prob (b, (pm, g)) /
                (D.map (fun ω => (rvPref m hm' ω, G ω))).prob (pm, g)) := fun _ => by
      unfold condEntropy; rw [Fintype.sum_prod_type]
    have hcancel_alg : ∀ {α β : Type} [Fintype α] [Fintype β]
        (w : α → β → ℝ) (f : α → ℝ) (f1 : α → Bool → ℝ) (hw : ∀ a d, 0 ≤ w a d) (hf : ∀ a, 0 ≤ f a)
        (P1 : α → ℝ) (P1b : α → Bool → ℝ) (P2 : α → β → ℝ) (P2b : α → β → Bool → ℝ)
        (hP1 : ∀ a, P1 a = f a * ∑ d : β, w a d) (hP1b : ∀ a b, P1b a b = f1 a b * ∑ d : β, w a d)
        (hP2 : ∀ a d, P2 a d = f a * w a d) (hP2b : ∀ a d b, P2b a d b = f1 a b * w a d),
        (∑ a : α, P1 a * ∑ b : Bool, negMulLog2 (P1b a b / P1 a)) =
          ∑ a : α, ∑ d : β, P2 a d * ∑ b : Bool, negMulLog2 (P2b a d b / P2 a d) := by
      intro α β _ _ w f f1 hw hf P1 P1b P2 P2b hP1 hP1b hP2 hP2b
      refine Finset.sum_congr rfl fun a _ => ?_
      set Sa := ∑ d : β, w a d; have hSa_nn : 0 ≤ Sa := Finset.sum_nonneg fun d _ => hw a d
      rcases (mul_nonneg (hf a) hSa_nn).eq_or_lt with h0 | hpos
      · rw [hP1 a, ← h0, zero_mul]; symm; refine Finset.sum_eq_zero fun d _ => ?_
        have hle := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun d' _ => hw a d') (Finset.mem_univ d)) (hf a)
        rw [hP2 a d, le_antisymm (by linarith) (mul_nonneg (hf a) (hw a d)), zero_mul]
      · have hSa : 0 < Sa := by have := hf a; nlinarith
        have hL : P1 a * (∑ b : Bool, negMulLog2 (P1b a b / P1 a)) =
            ∑ d : β, (f a * w a d) * ∑ b : Bool, negMulLog2 (f1 a b / f a) := by
          rw [hP1 a, ← Finset.sum_mul]; congr 1
          · rw [Finset.mul_sum]
          · exact Finset.sum_congr rfl fun b _ => by
              rw [hP1b a b]; change negMulLog2 ((f1 a b * Sa) / (f a * Sa)) = _; rw [mul_div_mul_right _ _ hSa.ne']
        rw [hL]; refine Finset.sum_congr rfl fun d _ => ?_; rw [hP2 a d]
        rcases (hw a d).eq_or_lt with hd0 | hdpos
        · simp [← hd0]
        · congr 1; exact Finset.sum_congr rfl fun b _ => by rw [hP2b a d b, mul_div_mul_right _ _ hdpos.ne']
    have hnn_XY : ∀ pm, 0 ≤ ∑ xy : X × Y, (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, xy) *
        ∑ b : Bool, negMulLog2 ((D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1)))).prob (b, (pm, xy)) /
            (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, xy)) := fun pm =>
      Finset.sum_nonneg fun xy _ => mul_nonneg ((D.map _).nonneg _) (Finset.sum_nonneg fun b _ => by
        by_cases hp : 0 < (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, xy)
        · exact negMulLog2_nonneg (div_nonneg ((D.map _).nonneg _) hp.le)
            ((div_le_one hp).mpr (FinDist.map_pair_le_snd D rvBit _ b (pm, xy)))
        · simp [le_antisymm (not_lt.mp hp) ((D.map _).nonneg _)])
    rw [hcond_group (fun ω => ω.1.2), hcond_group Prod.fst, hcond_group (fun ω => ω.1.1),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun pm _ => ?_).trans_eq (D.map (rvPref m hm')).sum_one
    have hsum_XY : (∑ xy : X × Y, (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, xy) *
          ∑ b : Bool, negMulLog2 ((D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1)))).prob (b, (pm, xy)) /
              (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, xy))) =
        ∑ x : X, ∑ y : Y, (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, (x, y)) *
          ∑ b : Bool, negMulLog2 ((D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1)))).prob (b, (pm, (x, y))) /
              (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, (x, y))) := Fintype.sum_prod_type _
    cases ho : π.owner t₀ pm.1 pm.2
    · have hpB1_eq : ∀ y b, pB1 y pm b = pB y pm := fun y b => probOf_congr _ fun rB => by
        dsimp only [bobPrefConsistent]
        simp only [show (fun i : Fin m => Fin.snoc (α := fun _ => Bool) pm.2 b i.castSucc) = pm.2 from
          funext fun i => Fin.snoc_castSucc _ _ i]
        exact ⟨fun h => h.1, fun h => ⟨h, fun ht => absurd (ho.symm.trans ht) Bool.false_ne_true⟩⟩
      have hX_eq := hcancel_alg (fun x y => μ.p (x, y) * pB y pm) (fun x => pA x pm) (fun x b => pA1 x pm b)
        (fun x y => mul_nonneg (μ.nonneg (x, y)) (probOf_nonneg _ _))
        (fun _ => mul_nonneg (π.pubDist.nonneg pm.1) (probOf_nonneg _ _))
        (fun x => (D.map (fun ω => (rvPref m hm' ω, ω.1.1))).prob (pm, x))
        (fun x b => (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1.1)))).prob (b, (pm, x)))
        (fun x y => (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, (x, y)))
        (fun x y b => (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1)))).prob (b, (pm, (x, y))))
        (fun x => hpm_X pm x) (fun x b => by rw [hbit_X]; simp_rw [hpB1_eq])
        (fun x y => by rw [hpm_XY]; ring) (fun x y b => by rw [hbit_XY, hpB1_eq]; ring)
      rw [← hsum_XY] at hX_eq; rw [hX_eq, sub_self, add_zero]
      exact (sub_le_self _ (hnn_XY pm)).trans
        ((Finset.sum_le_sum fun y _ => hcond_fiber_le (fun ω => ω.1.2) pm y).trans_eq
          (FinDist.map_pair_fst D (rvPref m hm') (fun ω => ω.1.2) pm))
    · have hpA1_eq : ∀ x b, pA1 x pm b = pA x pm := fun x b => by
        dsimp only [pA1, pA]; congr 1; exact probOf_congr _ fun rA => by
          dsimp only [alicePrefConsistent]
          simp only [show (fun i : Fin m => Fin.snoc (α := fun _ => Bool) pm.2 b i.castSucc) = pm.2 from
            funext fun i => Fin.snoc_castSucc _ _ i]
          exact ⟨fun h => h.1, fun h => ⟨h, fun hf => absurd (hf.symm.trans ho) Bool.false_ne_true⟩⟩
      have hY_eq := hcancel_alg (fun y x => μ.p (x, y) * pA x pm) (fun y => pB y pm) (fun y b => pB1 y pm b)
        (fun y x => mul_nonneg (μ.nonneg (x, y)) (mul_nonneg (π.pubDist.nonneg pm.1) (probOf_nonneg _ _)))
        (fun _ => probOf_nonneg _ _)
        (fun y => (D.map (fun ω => (rvPref m hm' ω, ω.1.2))).prob (pm, y))
        (fun y b => (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1.2)))).prob (b, (pm, y)))
        (fun y x => (D.map (fun ω => (rvPref m hm' ω, ω.1))).prob (pm, (x, y)))
        (fun y x b => (D.map (fun ω => (rvBit ω, (rvPref m hm' ω, ω.1)))).prob (b, (pm, (x, y))))
        (fun y => hpm_Y pm y) (fun y b => by rw [hbit_Y]; simp_rw [hpA1_eq])
        (fun y x => by rw [hpm_XY]; ring) (fun y x b => by rw [hbit_XY, hpA1_eq]; ring)
      rw [Finset.sum_comm, ← hsum_XY] at hY_eq; rw [hY_eq, sub_self, zero_add]
      exact (sub_le_self _ (hnn_XY pm)).trans
        ((Finset.sum_le_sum fun x _ => hcond_fiber_le (fun ω => ω.1.1) pm x).trans_eq
          (FinDist.map_pair_fst D (rvPref m hm') (fun ω => ω.1.1) pm))
  have hind : ∀ (m : ℕ) (hm : m ≤ π.C), infoAt m hm ≤ (m : ℝ) := by
    intro m; induction m with
    | zero => intro hm; rw [h0 hm, Nat.cast_zero]
    | succ r ih => intro hm; push_cast; linarith only [ih (Nat.le_of_succ_le hm), hstep r hm]
  have hrv : rvPref π.C le_rfl = Prod.snd := funext fun ω => Prod.ext rfl (funext fun _ => rfl)
  rw [← show infoAt π.C le_rfl = internalInfoCost π μ by
    dsimp only [infoAt]; rw [hrv, (internalInfoCost_eq_condEntropy π μ).1]]
  exact hind π.C le_rfl

private def detNavList {X Y Z : Type} : DetCommProtocol X Y Z → List Bool → DetCommProtocol X Y Z
  | P, [] => P | .leaf v, _ :: _ => .leaf v
  | .alice _ l r, b :: bs => detNavList (if b then r else l) bs
  | .bob _ l r, b :: bs => detNavList (if b then r else l) bs
private theorem detNavList_append_singleton {X Y Z : Type} :
    ∀ (P : DetCommProtocol X Y Z) (bs : List Bool) (b : Bool), detNavList P (bs ++ [b]) =
      match detNavList P bs with
      | .leaf v => .leaf v | .alice _ l r => if b then r else l | .bob _ l r => if b then r else l
  | P, [], _ => by cases P <;> rfl
  | .leaf _, _ :: _, _ => rfl
  | .alice _ l r, b₀ :: bs, b => detNavList_append_singleton (if b₀ then r else l) bs b
  | .bob _ l r, b₀ :: bs, b => detNavList_append_singleton (if b₀ then r else l) bs b

/-- Canonical embedding of any deterministic `DetCommProtocol X Y Z` into `TwoPartyProtocol X Y Z`. -/
noncomputable def detCommToTwoParty {X Y Z : Type} [Nonempty Z]
    (P : DetCommProtocol X Y Z) : TwoPartyProtocol X Y Z where
  C := P.ccCost; Pub := PUnit; PrivA := PUnit; PrivB := PUnit
  pubDist := unifProbDist PUnit; privADist := unifProbDist PUnit; privBDist := unifProbDist PUnit
  owner _ _ pref := match detNavList P (List.ofFn pref) with | .bob _ _ _ => true | _ => false
  aliceStep _ _ pref x _ := match detNavList P (List.ofFn pref) with | .alice f _ _ => f x | _ => false
  bobStep _ _ pref y _ := match detNavList P (List.ofFn pref) with | .bob g _ _ => g y | _ => false
  out _ τ := match detNavList P (List.ofFn τ) with | .leaf v => v | _ => Classical.arbitrary Z

/-- `detCommToTwoParty P` evaluates to `P.eval x y` on every input `(x, y)` and has matching
distributional error and `IC_μ ≤ P.ccCost`. -/
theorem detCommToTwoParty_correct_and_ic_le {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [Nonempty Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (P : DetCommProtocol X Y Z) (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) :
    (∀ x y, (detCommToTwoParty P).evalOut x y () () () = P.eval x y) ∧
    (detCommToTwoParty P).errDist f μ =
      (∑ xy ∈ f.promise, if P.eval xy.1 xy.2 ≠ f.val xy.1 xy.2 then μ.p xy else 0) ∧
    internalInfoCost (detCommToTwoParty P) μ ≤ (P.ccCost : ℝ) := by
  let π := detCommToTwoParty P
  have hnav : ∀ (m : ℕ) (hm : m ≤ P.ccCost) (x : X) (y : Y),
      (detNavList P (List.ofFn (π.evalPrefix x y () () () m hm))).ccCost ≤ P.ccCost - m ∧
      (detNavList P (List.ofFn (π.evalPrefix x y () () () m hm))).eval x y = P.eval x y := by
    intro m; induction m with
    | zero => intro hm x y; rw [show List.ofFn (π.evalPrefix x y () () () 0 hm) = [] by simp]; exact ⟨le_rfl, rfl⟩
    | succ r ih =>
        intro hm x y; let hm' := Nat.le_of_succ_le hm; obtain ⟨hcost, hev⟩ := ih hm' x y
        let prev := π.evalPrefix x y () () () r hm'
        let bit := if π.owner ⟨r, hm⟩ () prev = false
          then π.aliceStep ⟨r, hm⟩ () prev x () else π.bobStep ⟨r, hm⟩ () prev y ()
        have hofFn : List.ofFn (π.evalPrefix x y () () () (r + 1) hm) = List.ofFn prev ++ [bit] := by
          change List.ofFn (Fin.snoc prev bit) = List.ofFn prev ++ [bit]
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_; rw [List.getElem_ofFn]
          have hi : i < r + 1 := by simpa [List.length_ofFn] using hi1
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · rw [show (⟨i, hi⟩ : Fin (r + 1)) = (⟨i, hlt⟩ : Fin r).castSucc from rfl,
              Fin.snoc_castSucc, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          · subst heq; rw [show (⟨i, hi⟩ : Fin (i + 1)) = Fin.last i from rfl,
              Fin.snoc_last, List.getElem_append_right (by simp)]; simp
        rw [hofFn, detNavList_append_singleton]
        change (match detNavList P (List.ofFn prev) with
          | .leaf v => DetCommProtocol.leaf v | .alice _ l rr => if bit then rr else l
          | .bob _ l rr => if bit then rr else l).ccCost ≤ P.ccCost - (r + 1) ∧
          (match detNavList P (List.ofFn prev) with
          | .leaf v => DetCommProtocol.leaf v | .alice _ l rr => if bit then rr else l
          | .bob _ l rr => if bit then rr else l).eval x y = P.eval x y
        rw [show bit = if (match detNavList P (List.ofFn prev) with | .bob _ _ _ => true | _ => false) = false
          then (match detNavList P (List.ofFn prev) with | .alice fa _ _ => fa x | _ => false)
          else (match detNavList P (List.ofFn prev) with | .bob gb _ _ => gb y | _ => false) from rfl]
        change (detNavList P (List.ofFn prev)).ccCost ≤ P.ccCost - r at hcost
        change (detNavList P (List.ofFn prev)).eval x y = P.eval x y at hev
        cases hnode : detNavList P (List.ofFn prev) with
        | leaf v => rw [hnode] at hev; exact ⟨by simp [DetCommProtocol.ccCost], hev⟩
        | alice fa l rr =>
            rw [hnode] at hcost hev; simp only [DetCommProtocol.ccCost] at hcost; simp only [↓reduceIte]
            cases hfx : fa x <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]]
            · exact ⟨(le_max_left l.ccCost rr.ccCost).trans (by omega), by simpa [DetCommProtocol.eval, hfx] using hev⟩
            · exact ⟨(le_max_right l.ccCost rr.ccCost).trans (by omega), by simpa [DetCommProtocol.eval, hfx] using hev⟩
        | bob gb l rr =>
            rw [hnode] at hcost hev; simp only [DetCommProtocol.ccCost, Bool.true_eq_false, ↓reduceIte] at hcost ⊢
            cases hgy : gb y <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]]
            · exact ⟨(le_max_left l.ccCost rr.ccCost).trans (by omega), by simpa [DetCommProtocol.eval, hgy] using hev⟩
            · exact ⟨(le_max_right l.ccCost rr.ccCost).trans (by omega), by simpa [DetCommProtocol.eval, hgy] using hev⟩
  have heval : ∀ x y, π.evalOut x y () () () = P.eval x y := fun x y => by
    obtain ⟨hcost0, hev⟩ := hnav P.ccCost le_rfl x y; rw [Nat.sub_self, Nat.le_zero] at hcost0
    change (match detNavList P (List.ofFn (π.evalPrefix x y () () () P.ccCost le_rfl)) with
      | .leaf v => v | _ => Classical.arbitrary Z) = P.eval x y
    cases hnode : detNavList P (List.ofFn (π.evalPrefix x y () () () P.ccCost le_rfl)) with
    | leaf _ => rw [hnode] at hev; exact hev
    | alice _ _ _ => rw [hnode] at hcost0; simp [DetCommProtocol.ccCost] at hcost0
    | bob _ _ _ => rw [hnode] at hcost0; simp [DetCommProtocol.ccCost] at hcost0
  refine ⟨heval, ?_, internalInfoCost_le_cost π μ⟩
  unfold TwoPartyProtocol.errDist probOf; refine Finset.sum_congr rfl fun xy _ => ?_
  have hpunit_p : ∀ a : PUnit, (unifProbDist PUnit).p a = 1 := fun _ => by simp [unifProbDist]
  let u₀ : Transcript π := (PUnit.unit, (detCommToTwoParty P).evalBits xy.1 xy.2 PUnit.unit PUnit.unit PUnit.unit)
  have hτ_eq : ∀ u : Transcript π, (π.transcriptDist xy.1 xy.2).p u = if u = u₀ then 1 else 0 := fun u => by
    unfold TwoPartyProtocol.transcriptDist; have hpu : u.1 = PUnit.unit := rfl
    change (unifProbDist PUnit).p u.1 * (∑ rA : PUnit, ∑ rB : PUnit,
      if (detCommToTwoParty P).evalBits xy.1 xy.2 u.1 rA rB = u.2 then
        (unifProbDist PUnit).p rA * (unifProbDist PUnit).p rB else 0) = _
    rw [hpunit_p u.1, one_mul, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
      show (default : PUnit) = PUnit.unit from rfl, hpu, hpunit_p PUnit.unit, mul_one]
    by_cases h : (detCommToTwoParty P).evalBits xy.1 xy.2 PUnit.unit PUnit.unit PUnit.unit = u.2
    · simp only [h, show u = u₀ from Prod.ext hpu h.symm, ↓reduceIte]
    · simp only [h, show u ≠ u₀ from fun heq => h (congrArg Prod.snd heq).symm, ↓reduceIte]
  have hsum_u : (∑ u : Transcript π, if π.out u.1 u.2 ≠ f.val xy.1 xy.2 then (π.transcriptDist xy.1 xy.2).p u else 0) =
      if P.eval xy.1 xy.2 ≠ f.val xy.1 xy.2 then 1 else 0 := by
    rw [Finset.sum_eq_single u₀]
    · rw [hτ_eq u₀]; simp only [↓reduceIte]; rw [show π.out u₀.1 u₀.2 = P.eval xy.1 xy.2 from heval xy.1 xy.2]
    · intro u _ hne; rw [hτ_eq u]; simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hsum_u' : (∑ u : Transcript π,
      @ite ℝ ((fun u : Transcript π => (detCommToTwoParty P).out u.1 u.2 ≠ f.val xy.1 xy.2) u)
        (Classical.propDecidable _) (((detCommToTwoParty P).transcriptDist xy.1 xy.2).p u) 0) =
      if P.eval xy.1 xy.2 ≠ f.val xy.1 xy.2 then 1 else 0 :=
    (Finset.sum_congr rfl fun u _ => by
      dsimp only [π]; by_cases h : (detCommToTwoParty P).out u.1 u.2 ≠ f.val xy.1 xy.2 <;> simp [h]).trans hsum_u
  dsimp only; rw [hsum_u']; split_ifs <;> ring

/-- `k`-fold independent product input distribution `μ^k` on `(Fin k → X) × (Fin k → Y)`. -/
noncomputable def productDistPow {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist (X × Y)) (k : ℕ) : ProbDist ((Fin k → X) × (Fin k → Y)) where
  p xy := ∏ i : Fin k, μ.p (xy.1 i, xy.2 i)
  nonneg xy := Finset.prod_nonneg fun i _ => μ.nonneg (xy.1 i, xy.2 i)
  sum_one := by
    let e : (Fin k → X × Y) ≃ (Fin k → X) × (Fin k → Y) :=
      ⟨fun g => (fun i => (g i).1, fun i => (g i).2), fun xy i => (xy.1 i, xy.2 i), fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]; exact (piProbDist (fun _ : Fin k => X × Y) (fun _ => μ)).sum_one

/-- `k`-fold direct-sum partial function `f^k : PartialFn (Fin k → X) (Fin k → Y) (Fin k → Z)`. -/
def partialFnPow {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : PartialFn X Y Z) (k : ℕ) : PartialFn (Fin k → X) (Fin k → Y) (Fin k → Z) where
  promise := Finset.univ.filter fun xy => ∀ j : Fin k, (xy.1 j, xy.2 j) ∈ f.promise
  val x y j := f.val (x j) (y j)

/-- Marginal distribution `μ_X` of `μ` on `X`. -/
noncomputable def margXDist {X Y : Type} [Fintype X] [Fintype Y] (μ : ProbDist (X × Y)) : ProbDist X where
  p := margX μ; nonneg x := Finset.sum_nonneg fun y _ => μ.nonneg (x, y)
  sum_one := by unfold margX; rw [← Fintype.sum_prod_type]; exact μ.sum_one

/-- Marginal distribution `μ_Y` of `μ` on `Y`. -/
noncomputable def margYDist {X Y : Type} [Fintype X] [Fintype Y] (μ : ProbDist (X × Y)) : ProbDist Y where
  p := margY μ; nonneg y := Finset.sum_nonneg fun x _ => μ.nonneg (x, y)
  sum_one := by unfold margY; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact μ.sum_one

/-- Guarded conditional distribution `μ_{Y | X = x}` (uniform fallback when `margX μ x = 0`). -/
noncomputable def condYGivenX {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : ProbDist (X × Y)) (x : X) : ProbDist Y where
  p y := if 0 < margX μ x then μ.p (x, y) / margX μ x else (unifProbDist Y).p y
  nonneg y := by split_ifs with hx <;> [exact div_nonneg (μ.nonneg (x, y)) hx.le; exact (unifProbDist Y).nonneg y]
  sum_one := by
    by_cases hx : 0 < margX μ x <;>
      [exact (by simp only [hx, ↓reduceIte, ← Finset.sum_div]; exact div_self hx.ne');
       exact (by simp only [hx, ↓reduceIte]; exact (unifProbDist Y).sum_one)]

private theorem margX_mul_condYGivenX {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : ProbDist (X × Y)) (x : X) (y : Y) : margX μ x * (condYGivenX μ x).p y = μ.p (x, y) := by
  dsimp only [condYGivenX]; split_ifs with hx
  · exact mul_div_cancel₀ _ hx.ne'
  · have hx0 := le_antisymm (not_lt.mp hx) (Finset.sum_nonneg fun y' _ => μ.nonneg (x, y'))
    rw [hx0, le_antisymm ((Finset.single_le_sum (fun y' _ => μ.nonneg (x, y'))
      (Finset.mem_univ y)).trans_eq hx0) (μ.nonneg (x, y)), zero_mul]

/-- Guarded conditional distribution `μ_{X | Y = y}` (uniform fallback when `margY μ y = 0`). -/
noncomputable def condXGivenY {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (μ : ProbDist (X × Y)) (y : Y) : ProbDist X where
  p x := if 0 < margY μ y then μ.p (x, y) / margY μ y else (unifProbDist X).p x
  nonneg x := by split_ifs with hy <;> [exact div_nonneg (μ.nonneg (x, y)) hy.le; exact (unifProbDist X).nonneg x]
  sum_one := by
    by_cases hy : 0 < margY μ y <;>
      [exact (by simp only [hy, ↓reduceIte, ← Finset.sum_div]; exact div_self hy.ne');
       exact (by simp only [hy, ↓reduceIte]; exact (unifProbDist X).sum_one)]

private theorem margY_mul_condXGivenY {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (μ : ProbDist (X × Y)) (x : X) (y : Y) : margY μ y * (condXGivenY μ y).p x = μ.p (x, y) := by
  dsimp only [condXGivenY]; split_ifs with hy
  · exact mul_div_cancel₀ _ hy.ne'
  · have hy0 := le_antisymm (not_lt.mp hy) (Finset.sum_nonneg fun x' _ => μ.nonneg (x', y))
    rw [hy0, le_antisymm ((Finset.single_le_sum (fun x' _ => μ.nonneg (x', y))
      (Finset.mem_univ x)).trans_eq hy0) (μ.nonneg (x, y)), zero_mul]

/-- Product `ProbDist` over an arbitrary finite index type `ι`. -/
noncomputable def genPiProbDist {ι : Type} [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ i, Fintype (α i)] (D : ∀ i, ProbDist (α i)) : ProbDist (∀ i, α i) where
  p f := ∏ i : ι, (D i).p (f i); nonneg f := Finset.prod_nonneg fun i _ => (D i).nonneg (f i)
  sum_one := by rw [← Fintype.prod_sum]; simp [(D _).sum_one]

/-- Finite lookup-table distribution over `A → B` sampling `tbl a ∼ ν a` independently. -/
noncomputable def tableProbDist {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (ν : A → ProbDist B) : ProbDist (A → B) := genPiProbDist (fun _ : A => B) ν

private theorem tableProbDist_eval_marginal {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ν : A → ProbDist B) (a₀ : A) (b₀ : B) :
    (∑ tbl : A → B, if tbl a₀ = b₀ then (tableProbDist ν).p tbl else 0) = (ν a₀).p b₀ := by
  have hprod : (∏ a : A, ∑ b : B, if a = a₀ then (if b = b₀ then (ν a).p b else 0) else (ν a).p b) =
      ∑ tbl : A → B, ∏ a : A, if a = a₀ then (if tbl a = b₀ then (ν a).p (tbl a) else 0) else (ν a).p (tbl a) :=
    Fintype.prod_sum _
  have hL : (∏ a : A, ∑ b : B, if a = a₀ then (if b = b₀ then (ν a).p b else 0) else (ν a).p b) = (ν a₀).p b₀ := by
    rw [Finset.prod_eq_single a₀]; · simp
    · intro a _ hne; simp [hne, (ν a).sum_one]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hL] at hprod; rw [hprod]; refine Finset.sum_congr rfl fun tbl _ => ?_
  by_cases h : tbl a₀ = b₀
  · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]; dsimp only [tableProbDist, genPiProbDist]
    exact Finset.prod_congr rfl fun a _ => by by_cases ha : a = a₀ <;> [subst ha; skip] <;> simp [*]
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
    exact (Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [h])).symm
private theorem multi_tableProbDist_eval {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] [DecidableEq A] [DecidableEq B] (ν : A → ProbDist B) (aVec : S → A) (bVec : S → B) :
    (∑ tbls : S → A → B, if (∀ s : S, tbls s (aVec s) = bVec s) then
        (genPiProbDist (fun _ : S => A → B) (fun _ => tableProbDist ν)).p tbls else 0) =
    ∏ s : S, (ν (aVec s)).p (bVec s) := by
  have hprod : (∏ s : S, ∑ tbl : A → B, if tbl (aVec s) = bVec s then (tableProbDist ν).p tbl else 0) =
      ∑ tbls : S → A → B, ∏ s : S, if tbls s (aVec s) = bVec s then (tableProbDist ν).p (tbls s) else 0 :=
    Fintype.prod_sum _
  simp_rw [tableProbDist_eval_marginal] at hprod; rw [hprod]; refine Finset.sum_congr rfl fun tbls _ => ?_
  by_cases hall : ∀ s : S, tbls s (aVec s) = bVec s
  · rw [ite_eq_left_iff.mpr fun hn => absurd hall hn]; exact Finset.prod_congr rfl fun s _ => by simp [hall s]
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp hall]; push Not at hall; obtain ⟨s₀, hs₀⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])).symm

/-- Strict prefix index subtype `{i : Fin k // i < j}` for hybrid coordinate `j`. -/
abbrev IdxLt {k : ℕ} (j : Fin k) : Type := {i : Fin k // i < j}

/-- Strict suffix index subtype `{i : Fin k // j < i}` for hybrid coordinate `j`. -/
abbrev IdxGt {k : ℕ} (j : Fin k) : Type := {i : Fin k // j < i}

private def mergeVec {α : Type} {k : ℕ} (j : Fin k) (mid : α)
    (vLt : IdxLt j → α) (vGt : IdxGt j → α) (i : Fin k) : α :=
  if hlt : i < j then vLt ⟨i, hlt⟩ else if hgt : j < i then vGt ⟨i, hgt⟩ else mid
private def splitVecEquiv (α : Type) {k : ℕ} (j : Fin k) :
    ((IdxLt j → α) × α × (IdxGt j → α)) ≃ (Fin k → α) where
  toFun p := mergeVec j p.2.1 p.1 p.2.2
  invFun v := (fun i => v i.1, v j, fun i => v i.1)
  left_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun i => by simp [mergeVec, i.2])
    (Prod.ext (by simp [mergeVec]) (funext fun i => by simp [mergeVec, not_lt.mpr i.2.le, i.2]))
  right_inv v := funext fun i => by
    dsimp only [mergeVec]; rcases lt_trichotomy i j with hlt | rfl | hgt <;>
      [simp [hlt]; simp; simp [not_lt.mpr hgt.le, hgt]]
private theorem prod_fin_split {k : ℕ} (j : Fin k) (g : Fin k → ℝ) :
    (∏ i : Fin k, g i) = (∏ i : IdxLt j, g i.1) * g j * (∏ i : IdxGt j, g i.1) := by
  have hpart : (Finset.univ : Finset (Fin k)) =
      insert j ((Finset.univ.filter (· < j)) ∪ (Finset.univ.filter (j < ·))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h1 | rfl | h2 <;>
      [exact Or.inr (Or.inl h1); exact Or.inl rfl; exact Or.inr (Or.inr h2)]
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  conv_lhs => rw [hpart]; rw [Finset.prod_insert (by simp), Finset.prod_union hdisj]
  rw [← Finset.prod_subtype (Finset.univ.filter (· < j)) (fun _ => by simp),
    ← Finset.prod_subtype (Finset.univ.filter (j < ·)) (fun _ => by simp)]; ring

/-- Coordinate-`j` hybrid simulation protocol (`hybridCoordProtocol π μ j`) drawing `(X_{<j}, Y_{>j})`
from public randomness and `(X_{>j} | Y_{>j})`, `(Y_{<j} | X_{<j})` via private lookup tables. -/
noncomputable def hybridCoordProtocol {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (π : TwoPartyProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : ProbDist (X × Y)) (j : Fin k) : TwoPartyProtocol X Y Z where
  C := π.C; Pub := π.Pub × (IdxLt j → X) × (IdxGt j → Y)
  PrivA := π.PrivA × (IdxGt j → Y → X); PrivB := π.PrivB × (IdxLt j → X → Y)
  pubDist :=
    let dXlt := genPiProbDist (fun _ : IdxLt j => X) (fun _ => margXDist μ)
    let dYgt := genPiProbDist (fun _ : IdxGt j => Y) (fun _ => margYDist μ)
    { p := fun r => π.pubDist.p r.1 * dXlt.p r.2.1 * dYgt.p r.2.2
      nonneg := fun r => mul_nonneg (mul_nonneg (π.pubDist.nonneg r.1) (dXlt.nonneg r.2.1)) (dYgt.nonneg r.2.2)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [show ∀ r1 : π.Pub, (∑ r2 : (IdxLt j → X) × (IdxGt j → Y),
            π.pubDist.p r1 * dXlt.p r2.1 * dYgt.p r2.2) = π.pubDist.p r1 from fun r1 => by
          rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, dYgt.sum_one, mul_one]
          rw [← Finset.mul_sum, dXlt.sum_one, mul_one]]
        exact π.pubDist.sum_one }
  privADist :=
    let dTblA := genPiProbDist (fun _ : IdxGt j => Y → X) (fun _ => tableProbDist (condXGivenY μ))
    ⟨fun a => π.privADist.p a.1 * dTblA.p a.2, fun a => mul_nonneg (π.privADist.nonneg a.1) (dTblA.nonneg a.2),
      by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, dTblA.sum_one, mul_one]; exact π.privADist.sum_one⟩
  privBDist :=
    let dTblB := genPiProbDist (fun _ : IdxLt j => X → Y) (fun _ => tableProbDist (condYGivenX μ))
    ⟨fun b => π.privBDist.p b.1 * dTblB.p b.2, fun b => mul_nonneg (π.privBDist.nonneg b.1) (dTblB.nonneg b.2),
      by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, dTblB.sum_one, mul_one]; exact π.privBDist.sum_one⟩
  owner t rPub pref := π.owner t rPub.1 pref
  aliceStep t rPub pref xj rA :=
    π.aliceStep t rPub.1 pref (mergeVec j xj rPub.2.1 (fun i => rA.2 i (rPub.2.2 i))) rA.1
  bobStep t rPub pref yj rB :=
    π.bobStep t rPub.1 pref (mergeVec j yj (fun i => rB.2 i (rPub.2.1 i)) rPub.2.2) rB.1
  out rPub τ := (π.out rPub.1 τ) j

private theorem sum_genPi_tableProbDist {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] [DecidableEq A] [DecidableEq B] (ν : A → ProbDist B) (aVec : S → A) (g : (S → B) → ℝ) :
    (∑ tbls : S → A → B, (genPiProbDist (fun _ : S => A → B) (fun _ => tableProbDist ν)).p tbls *
        g (fun s => tbls s (aVec s))) = ∑ bVec : S → B, (∏ s : S, (ν (aVec s)).p (bVec s)) * g bVec := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun tbls : S → A → B => fun s : S => tbls s (aVec s)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun bVec _ => ?_
  rw [Finset.sum_filter, ← multi_tableProbDist_eval ν aVec bVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun tbls _ => ?_; by_cases h : (fun s => tbls s (aVec s)) = bVec
  · have hall : ∀ s, tbls s (aVec s) = bVec s := congrFun h; rw [h]; simp [hall]
  · simp [h, show ¬ ∀ s, tbls s (aVec s) = bVec s from fun hall => h (funext hall)]
private theorem hybridCoord_aliceFactor {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (π : TwoPartyProtocol (Fin k → X) (Fin k → Y) (Fin k → Z)) (μ : ProbDist (X × Y)) (j : Fin k)
    (xj : X) (rPub : π.Pub) (xLt : IdxLt j → X) (yGt : IdxGt j → Y) (τ : Fin π.C → Bool) :
    (hybridCoordProtocol π μ j).aliceFactor xj ((rPub, xLt, yGt), τ) =
      ((genPiProbDist _ (fun _ => margXDist μ)).p xLt * (genPiProbDist _ (fun _ => margYDist μ)).p yGt) *
      ∑ xGt : IdxGt j → X, (∏ i : IdxGt j, (condXGivenY μ (yGt i)).p (xGt i)) *
        π.aliceFactor (mergeVec j xj xLt xGt) (rPub, τ) := by
  unfold TwoPartyProtocol.aliceFactor probOf
  change (π.pubDist.p rPub * (genPiProbDist _ (fun _ => margXDist μ)).p xLt *
      (genPiProbDist _ (fun _ => margYDist μ)).p yGt) *
    (∑ rA : π.PrivA × (IdxGt j → Y → X),
      if π.aliceConsistent (mergeVec j xj xLt (fun i => rA.2 i (yGt i))) rPub τ rA.1 then
        π.privADist.p rA.1 * (genPiProbDist _ (fun _ => tableProbDist (condXGivenY μ))).p rA.2 else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [show ∀ tblA : IdxGt j → Y → X,
      (∑ rA0 : π.PrivA, if π.aliceConsistent (mergeVec j xj xLt (fun i => tblA i (yGt i))) rPub τ rA0 then
          π.privADist.p rA0 * (genPiProbDist _ (fun _ => tableProbDist (condXGivenY μ))).p tblA else 0) =
      (genPiProbDist _ (fun _ => tableProbDist (condXGivenY μ))).p tblA *
        ∑ rA0 : π.PrivA, if π.aliceConsistent (mergeVec j xj xLt (fun i => tblA i (yGt i))) rPub τ rA0
          then π.privADist.p rA0 else 0 from fun _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
  rw [sum_genPi_tableProbDist (condXGivenY μ) yGt (fun xGt =>
    ∑ rA0 : π.PrivA, if π.aliceConsistent (mergeVec j xj xLt xGt) rPub τ rA0 then π.privADist.p rA0 else 0)]
  rw [show π.pubDist.p rPub * (genPiProbDist _ (fun _ => margXDist μ)).p xLt *
      (genPiProbDist _ (fun _ => margYDist μ)).p yGt =
    ((genPiProbDist _ (fun _ => margXDist μ)).p xLt *
      (genPiProbDist _ (fun _ => margYDist μ)).p yGt) * π.pubDist.p rPub by ring, mul_assoc, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
private theorem hybridCoord_bobFactor {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (π : TwoPartyProtocol (Fin k → X) (Fin k → Y) (Fin k → Z)) (μ : ProbDist (X × Y)) (j : Fin k)
    (yj : Y) (rPub : π.Pub) (xLt : IdxLt j → X) (yGt : IdxGt j → Y) (τ : Fin π.C → Bool) :
    (hybridCoordProtocol π μ j).bobFactor yj ((rPub, xLt, yGt), τ) =
      ∑ yLt : IdxLt j → Y, (∏ i : IdxLt j, (condYGivenX μ (xLt i)).p (yLt i)) *
        π.bobFactor (mergeVec j yj yLt yGt) (rPub, τ) := by
  unfold TwoPartyProtocol.bobFactor probOf
  change (∑ rB : π.PrivB × (IdxLt j → X → Y),
      if π.bobConsistent (mergeVec j yj (fun i => rB.2 i (xLt i)) yGt) rPub τ rB.1 then
        π.privBDist.p rB.1 * (genPiProbDist _ (fun _ => tableProbDist (condYGivenX μ))).p rB.2 else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [show ∀ tblB : IdxLt j → X → Y,
      (∑ rB0 : π.PrivB, if π.bobConsistent (mergeVec j yj (fun i => tblB i (xLt i)) yGt) rPub τ rB0 then
          π.privBDist.p rB0 * (genPiProbDist _ (fun _ => tableProbDist (condYGivenX μ))).p tblB else 0) =
      (genPiProbDist _ (fun _ => tableProbDist (condYGivenX μ))).p tblB *
        ∑ rB0 : π.PrivB, if π.bobConsistent (mergeVec j yj (fun i => tblB i (xLt i)) yGt) rPub τ rB0
          then π.privBDist.p rB0 else 0 from fun _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
  exact sum_genPi_tableProbDist (condYGivenX μ) xLt (fun yLt =>
    ∑ rB0 : π.PrivB, if π.bobConsistent (mergeVec j yj yLt yGt) rPub τ rB0 then π.privBDist.p rB0 else 0)
private theorem hybridCoord_joint_law {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (π : TwoPartyProtocol (Fin k → X) (Fin k → Y) (Fin k → Z)) (μ : ProbDist (X × Y)) (j : Fin k)
    (xj : X) (yj : Y) (rPub : π.Pub) (xLt : IdxLt j → X) (yGt : IdxGt j → Y) (τ : Fin π.C → Bool) :
    μ.p (xj, yj) * ((hybridCoordProtocol π μ j).transcriptDist xj yj).p ((rPub, xLt, yGt), τ) =
      ∑ ω : ((Fin k → X) × (Fin k → Y)) × Transcript π,
        if ((ω.1.1 j, ω.1.2 j), ((ω.2.1, fun i : IdxLt j => ω.1.1 i.1, fun i : IdxGt j => ω.1.2 i.1), ω.2.2)) =
            ((xj, yj), ((rPub, xLt, yGt), τ))
        then (productDistPow μ k).p ω.1 * (π.transcriptDist ω.1.1 ω.1.2).p ω.2 else 0 := by
  let proj (ω : ((Fin k → X) × (Fin k → Y)) × Transcript π) :
      (X × Y) × ((π.Pub × (IdxLt j → X) × (IdxGt j → Y)) × (Fin π.C → Bool)) :=
    ((ω.1.1 j, ω.1.2 j), ((ω.2.1, fun i : IdxLt j => ω.1.1 i.1, fun i : IdxGt j => ω.1.2 i.1), ω.2.2))
  have hLHS : μ.p (xj, yj) * ((hybridCoordProtocol π μ j).transcriptDist xj yj).p ((rPub, xLt, yGt), τ) =
      ∑ xGt : IdxGt j → X, ∑ yLt : IdxLt j → Y,
        (productDistPow μ k).p (mergeVec j xj xLt xGt, mergeVec j yj yLt yGt) *
          (π.transcriptDist (mergeVec j xj xLt xGt) (mergeVec j yj yLt yGt)).p (rPub, τ) := by
    rw [twoParty_transcript_product, hybridCoord_aliceFactor, hybridCoord_bobFactor,
      mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xGt _ => Finset.sum_congr rfl fun yLt _ => ?_
    have hprod_μ : (productDistPow μ k).p (mergeVec j xj xLt xGt, mergeVec j yj yLt yGt) =
        μ.p (xj, yj) * ((genPiProbDist _ (fun _ => margXDist μ)).p xLt *
          (∏ i : IdxLt j, (condYGivenX μ (xLt i)).p (yLt i))) *
        ((genPiProbDist _ (fun _ => margYDist μ)).p yGt *
          (∏ i : IdxGt j, (condXGivenY μ (yGt i)).p (xGt i))) := by
      dsimp only [productDistPow, genPiProbDist, margXDist, margYDist]; rw [prod_fin_split j]
      have hlt_p : (∏ i : IdxLt j, μ.p (mergeVec j xj xLt xGt i.1, mergeVec j yj yLt yGt i.1)) =
          (∏ i : IdxLt j, margX μ (xLt i)) * ∏ i : IdxLt j, (condYGivenX μ (xLt i)).p (yLt i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by simp [mergeVec, i.2, margX_mul_condYGivenX]
      have hgt_p : (∏ i : IdxGt j, μ.p (mergeVec j xj xLt xGt i.1, mergeVec j yj yLt yGt i.1)) =
          (∏ i : IdxGt j, margY μ (yGt i)) * ∏ i : IdxGt j, (condXGivenY μ (yGt i)).p (xGt i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by simp [mergeVec, not_lt.mpr i.2.le, i.2, margY_mul_condXGivenY]
      rw [show μ.p (mergeVec j xj xLt xGt j, mergeVec j yj yLt yGt j) = μ.p (xj, yj) by simp [mergeVec],
        hlt_p, hgt_p]; ring
    rw [hprod_μ, twoParty_transcript_product]; ring
  rw [hLHS, show (∑ xGt : IdxGt j → X, ∑ yLt : IdxLt j → Y,
      (productDistPow μ k).p (mergeVec j xj xLt xGt, mergeVec j yj yLt yGt) *
        (π.transcriptDist (mergeVec j xj xLt xGt) (mergeVec j yj yLt yGt)).p (rPub, τ)) =
      ∑ p : (IdxGt j → X) × (IdxLt j → Y),
        (productDistPow μ k).p (mergeVec j xj xLt p.1, mergeVec j yj p.2 yGt) *
          (π.transcriptDist (mergeVec j xj xLt p.1) (mergeVec j yj p.2 yGt)).p (rPub, τ) by
    symm; rw [Fintype.sum_prod_type]]
  let emb (p : (IdxGt j → X) × (IdxLt j → Y)) : ((Fin k → X) × (Fin k → Y)) × Transcript π :=
    ((mergeVec j xj xLt p.1, mergeVec j yj p.2 yGt), (rPub, τ))
  have hemb_proj : ∀ p, proj (emb p) = ((xj, yj), ((rPub, xLt, yGt), τ)) := fun ⟨xGt, yLt⟩ => by
    have h1 := (splitVecEquiv X j).left_inv (xLt, xj, xGt); have h2 := (splitVecEquiv Y j).left_inv (yLt, yj, yGt)
    dsimp only [splitVecEquiv] at h1 h2
    exact Prod.ext (Prod.ext (congrArg (fun q : (IdxLt j → X) × X × (IdxGt j → X) => q.2.1) h1)
        (congrArg (fun q : (IdxLt j → Y) × Y × (IdxGt j → Y) => q.2.1) h2))
      (Prod.ext (Prod.ext rfl (Prod.ext (congrArg (fun q : (IdxLt j → X) × X × (IdxGt j → X) => q.1) h1)
        (congrArg (fun q : (IdxLt j → Y) × Y × (IdxGt j → Y) => q.2.2) h2))) rfl)
  rw [← Finset.sum_filter (p := fun ω => proj ω = ((xj, yj), ((rPub, xLt, yGt), τ)))]
  refine Finset.sum_nbij' emb (fun ω => (fun i => ω.1.1 i.1, fun i => ω.1.2 i.1))
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_proj p⟩) (fun _ _ => Finset.mem_univ _)
    (fun ⟨xGt, yLt⟩ _ => Prod.ext
      (congrArg (fun q : (IdxLt j → X) × X × (IdxGt j → X) => q.2.2) ((splitVecEquiv X j).left_inv (xLt, xj, xGt)))
      (congrArg (fun q : (IdxLt j → Y) × Y × (IdxGt j → Y) => q.1) ((splitVecEquiv Y j).left_inv (yLt, yj, yGt))))
    (fun ω hω => by
      have hp := (Finset.mem_filter.mp hω).2; dsimp only [proj] at hp
      have hx : mergeVec j xj xLt (fun i => ω.1.1 i.1) = ω.1.1 := by
        rw [show xj = ω.1.1 j from (congrArg (fun q => q.1.1) hp).symm,
          show xLt = fun i : IdxLt j => ω.1.1 i.1 from (congrArg (fun q => q.2.1.2.1) hp).symm]
        exact (splitVecEquiv X j).right_inv ω.1.1
      have hy : mergeVec j yj (fun i => ω.1.2 i.1) yGt = ω.1.2 := by
        rw [show yj = ω.1.2 j from (congrArg (fun q => q.1.2) hp).symm,
          show yGt = fun i : IdxGt j => ω.1.2 i.1 from (congrArg (fun q => q.2.1.2.2) hp).symm]
        exact (splitVecEquiv Y j).right_inv ω.1.2
      exact Prod.ext (Prod.ext hx hy)
        (Prod.ext (congrArg (fun q => q.2.1.1) hp).symm (congrArg (fun q => q.2.2) hp).symm))
    (fun _ _ => rfl)
private theorem entropyOf_prod_eq_add {α β : Type} [Fintype α] [Fintype β]
    (D : FinDist (α × β)) (D₁ : FinDist α) (D₂ : FinDist β)
    (hprod : ∀ a b, D.prob (a, b) = D₁.prob a * D₂.prob b) : entropyOf D = entropyOf D₁ + entropyOf D₂ := by
  unfold entropyOf; rw [Fintype.sum_prod_type]
  have hpt : ∀ (a : α) (b : β), negMulLog2 (D₁.prob a * D₂.prob b) =
      D₂.prob b * negMulLog2 (D₁.prob a) + D₁.prob a * negMulLog2 (D₂.prob b) := fun a b => by
    rcases (D₁.nonneg a).eq_or_lt with ha0 | hapos; · simp [← ha0]
    rcases (D₂.nonneg b).eq_or_lt with hb0 | hbpos; · simp [← hb0]
    unfold negMulLog2
    simp only [not_le.mpr (mul_pos hapos hbpos), not_le.mpr hapos, not_le.mpr hbpos, ↓reduceIte,
      log2_mul hapos.ne' hbpos.ne']; ring
  simp_rw [hprod, hpt, Finset.sum_add_distrib]
  have ht1 : (∑ a : α, ∑ b : β, D₂.prob b * negMulLog2 (D₁.prob a)) = entropyOf D₁ := by
    simp_rw [← Finset.sum_mul, D₂.sum_one, one_mul]; rfl
  have ht2 : (∑ a : α, ∑ b : β, D₁.prob a * negMulLog2 (D₂.prob b)) = entropyOf D₂ := by
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, D₁.sum_one, one_mul]; rfl
  rw [ht1, ht2]; rfl
private theorem entropyOf_pi_const {α : Type} [Fintype α] (D₀ : FinDist α) : ∀ k : ℕ,
    entropyOf ⟨fun v : Fin k → α => ∏ i : Fin k, D₀.prob (v i),
      fun v => Finset.prod_nonneg fun i _ => D₀.nonneg (v i),
      (piProbDist (fun _ : Fin k => α) (fun _ => ⟨D₀.prob, D₀.nonneg, D₀.sum_one⟩)).sum_one⟩ =
      (k : ℝ) * entropyOf D₀
  | 0 => by unfold entropyOf; simp [Finset.univ_unique]
  | k + 1 => by
      let Dk : FinDist (Fin k → α) := ⟨fun v => ∏ i : Fin k, D₀.prob (v i),
        fun v => Finset.prod_nonneg fun i _ => D₀.nonneg (v i),
        (piProbDist (fun _ : Fin k => α) (fun _ => ⟨D₀.prob, D₀.nonneg, D₀.sum_one⟩)).sum_one⟩
      let Dk1 : FinDist (Fin (k + 1) → α) := ⟨fun v => ∏ i : Fin (k + 1), D₀.prob (v i),
        fun v => Finset.prod_nonneg fun i _ => D₀.nonneg (v i),
        (piProbDist (fun _ : Fin (k + 1) => α) (fun _ => ⟨D₀.prob, D₀.nonneg, D₀.sum_one⟩)).sum_one⟩
      let e : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) :=
        ⟨fun p => Fin.snoc p.1 p.2, fun v => (fun i => v i.castSucc, v (Fin.last k)),
          fun ⟨_, _⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last],
          fun v => funext fun i => Fin.lastCases (by simp [Fin.snoc_last]) (fun _ => by simp [Fin.snoc_castSucc]) i⟩
      have heq : entropyOf Dk1 = entropyOf (Dk1.map e.symm) := by
        simpa [entropy, Function.id_comp] using (entropy_comp_equiv Dk1 id e.symm).symm
      have hprod : ∀ (v : Fin k → α) (a : α), (Dk1.map e.symm).prob (v, a) = Dk.prob v * D₀.prob a := fun v a => by
        dsimp only [FinDist.map]; rw [Finset.sum_eq_single (e (v, a))]
        · simp only [Equiv.symm_apply_apply, ↓reduceIte]; dsimp only [Dk1, Dk, e]
          rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
        · intro w _ hne; simp [show e.symm w ≠ (v, a) from
            fun h => hne (e.symm.injective (h.trans (e.symm_apply_apply (v, a)).symm))]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [heq, entropyOf_prod_eq_add _ Dk D₀ hprod, entropyOf_pi_const D₀ k]; push_cast; ring
private theorem condEntropy_pi_eq_sum_lt {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {k : ℕ} (D : FinDist Ω) (V : Ω → Fin k → α) (W : Ω → β) :
    condEntropy D V W =
      ∑ j : Fin k, condEntropy D (fun ω => V ω j) (fun ω => (fun i : IdxLt j => V ω i.1, W ω)) := by
  let prefRV (m : ℕ) (ω : Ω) : {i : Fin k // i.val < m} → α := fun i => V ω i.1
  have h0 : condEntropy D (prefRV 0) W = 0 := by
    rw [condEntropy_eq_entropy_pair_sub]
    let e0 : (({i : Fin k // i.val < 0} → α) × β) ≃ β :=
      ⟨Prod.snd, fun b => (fun i => False.elim (Nat.not_lt_zero _ i.2), b),
        fun ⟨_, _⟩ => Prod.ext (funext fun i => False.elim (Nat.not_lt_zero _ i.2)) rfl, fun _ => rfl⟩
    have he0 : entropy D (fun ω => (prefRV 0 ω, W ω)) = entropy D W :=
      (entropy_comp_equiv D (fun ω => (prefRV 0 ω, W ω)) e0).symm
    linarith only [he0]
  have hstep : ∀ (m : ℕ) (hm : m < k), condEntropy D (prefRV (m + 1)) W - condEntropy D (prefRV m) W =
      condEntropy D (fun ω => V ω ⟨m, hm⟩) (fun ω => (fun i : IdxLt ⟨m, hm⟩ => V ω i.1, W ω)) := by
    intro m hm; let j₀ : Fin k := ⟨m, hm⟩
    rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
    let eStep : (α × (({i : Fin k // i < j₀} → α) × β)) ≃ (({i : Fin k // i.val < m + 1} → α) × β) :=
      { toFun := fun ⟨a, f, b⟩ => (fun i => if hlt : i.1.val < m then f ⟨i.1, hlt⟩ else a, b)
        invFun := fun ⟨g, b⟩ => (g ⟨j₀, Nat.lt_succ_self m⟩, (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩, b))
        left_inv := fun ⟨_, _, _⟩ => Prod.ext (by simp [j₀])
          (Prod.ext (funext fun i => by simp [show i.1.val < m from i.2]) rfl)
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by
          dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hlt | heq
          · simp [hlt]
          · simp only [not_lt.mpr heq.ge, ↓reduceDIte]; congr 1; ext; exact heq.symm) rfl }
    have hfun : (fun ω => (prefRV (m + 1) ω, W ω)) =
        eStep ∘ (fun ω => (V ω j₀, (fun i : IdxLt j₀ => V ω i.1, W ω))) := funext fun ω =>
      Prod.ext (funext fun i => by
        change V ω i.1 = if hlt : i.1.val < m then V ω i.1 else V ω j₀
        split_ifs with hlt; · rfl
        · congr 1; ext; dsimp only [j₀]; have := i.2; omega) rfl
    have he1 := entropy_comp_equiv D (fun ω => (V ω j₀, (fun i : IdxLt j₀ => V ω i.1, W ω))) eStep
    have he2 : entropy D (fun ω => (prefRV m ω, W ω)) =
        entropy D (fun ω => (fun i : IdxLt j₀ => V ω i.1, W ω)) := rfl
    rw [← hfun] at he1; linarith only [he1, he2]
  have hind : ∀ m ≤ k, condEntropy D (prefRV m) W = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m),
      condEntropy D (fun ω => V ω j) (fun ω => (fun i : IdxLt j => V ω i.1, W ω)) := by
    intro m; induction m with
    | zero => intro _; simp [h0]
    | succ r ih =>
        intro hle; have hlt : r < k := hle
        rw [show Finset.univ.filter (fun j : Fin k => j.val < r + 1) =
            insert ⟨r, hlt⟩ (Finset.univ.filter (fun j : Fin k => j.val < r)) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega,
          Finset.sum_insert (by simp), ← ih (Nat.le_of_lt hlt)]
        linarith only [hstep r hlt]
  have htop : condEntropy D V W = condEntropy D (prefRV k) W := by
    rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
    let ek : ((Fin k → α) × β) ≃ (({i : Fin k // i.val < k} → α) × β) :=
      ⟨fun ⟨f, b⟩ => (fun i => f i.1, b), fun ⟨g, b⟩ => (fun i => g ⟨i, i.isLt⟩, b), fun _ => rfl, fun _ => rfl⟩
    exact congrArg (· - entropy D W) (entropy_comp_equiv D (fun ω => (V ω, W ω)) ek).symm
  rw [htop, hind k le_rfl, show Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ by ext j; simp]
private theorem condEntropy_pi_eq_sum_gt {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {k : ℕ} (D : FinDist Ω) (V : Ω → Fin k → α) (W : Ω → β) :
    condEntropy D V W =
      ∑ j : Fin k, condEntropy D (fun ω => V ω j) (fun ω => (fun i : IdxGt j => V ω i.1, W ω)) := by
  let revE : Fin k ≃ Fin k :=
    ⟨fun i => ⟨k - 1 - i.val, by have := i.isLt; omega⟩, fun i => ⟨k - 1 - i.val, by have := i.isLt; omega⟩,
      fun i => by ext; dsimp only; have := i.isLt; omega, fun i => by ext; dsimp only; have := i.isLt; omega⟩
  have hrev_idem : ∀ i : Fin k, revE (revE i) = i := fun i => by
    ext; change k - 1 - (k - 1 - i.val) = i.val; have := i.isLt; omega
  have hgt_to_lt : ∀ i j : Fin k, revE j < i → revE i < j := fun i j h => by
    change k - 1 - j.val < i.val at h; change k - 1 - i.val < j.val; have := i.isLt; have := j.isLt; omega
  have hlt_to_gt : ∀ i j : Fin k, i < j → revE j < revE i := fun i j h => by
    change i.val < j.val at h; change k - 1 - j.val < k - 1 - i.val; have := i.isLt; have := j.isLt; omega
  let V' (ω : Ω) : Fin k → α := fun i => V ω (revE i)
  have hVV' : condEntropy D V W = condEntropy D V' W := by
    rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
    let eV : ((Fin k → α) × β) ≃ ((Fin k → α) × β) :=
      ⟨fun ⟨f, b⟩ => (fun i => f (revE i), b), fun ⟨f, b⟩ => (fun i => f (revE i), b),
        fun ⟨_, _⟩ => Prod.ext (funext fun _ => by dsimp only; rw [hrev_idem]) rfl,
        fun ⟨_, _⟩ => Prod.ext (funext fun _ => by dsimp only; rw [hrev_idem]) rfl⟩
    exact congrArg (· - entropy D W) (entropy_comp_equiv D (fun ω => (V ω, W ω)) eV).symm
  rw [hVV', condEntropy_pi_eq_sum_lt D V' W]; refine Fintype.sum_equiv revE _ _ fun j => ?_
  let eSub : ((IdxLt j → α) × β) ≃ ((IdxGt (revE j) → α) × β) :=
    ⟨fun ⟨f, b⟩ => (fun i => f ⟨revE i.1, hgt_to_lt i.1 j i.2⟩, b),
      fun ⟨g, b⟩ => (fun i => g ⟨revE i.1, hlt_to_gt i.1 j i.2⟩, b),
      fun ⟨_, _⟩ => Prod.ext (funext fun i => by dsimp only; congr 1; exact Subtype.ext (hrev_idem i.1)) rfl,
      fun ⟨_, _⟩ => Prod.ext (funext fun i => by dsimp only; congr 1; exact Subtype.ext (hrev_idem i.1)) rfl⟩
  have hfun : (fun ω => (fun i : IdxGt (revE j) => V ω i.1, W ω)) =
      eSub ∘ (fun ω => (fun i : IdxLt j => V' ω i.1, W ω)) :=
    funext fun ω => Prod.ext (funext fun i => by change V ω i.1 = V ω (revE (revE i.1)); rw [hrev_idem]) rfl
  rw [show (fun ω => V' ω j) = (fun ω => V ω (revE j)) from rfl, hfun, condEntropy_comp_equiv_right]
private theorem finDist_map_map {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (D : FinDist Ω) (f : Ω → α) (g : α → β) :
    (D.map f).map g = D.map (g ∘ f) := by
  ext b; dsimp only [FinDist.map, Function.comp_apply]
  simp_rw [show ∀ a : α, (if g a = b then ∑ ω, if f ω = a then D.prob ω else 0 else 0) =
      ∑ ω, if g a = b ∧ f ω = a then D.prob ω else 0 from fun a => by
    by_cases h : g a = b
    · exact (ite_eq_left_iff.mpr fun hn => absurd h hn).trans (Finset.sum_congr rfl fun _ _ => by simp [h])
    · exact (ite_eq_right_iff.mpr fun hp => absurd hp h).trans (Finset.sum_eq_zero fun _ _ => by simp [h]).symm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω)]; · simp
  · intro a _ hne; simp [hne.symm]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **Per-Protocol Information Complexity Direct Sum (`ic_direct_sum_protocol`):**
For every `k`-fold protocol `π` on `(Fin k → X) × (Fin k → Y)`,
`∑ j : Fin k, IC_μ(hybridCoordProtocol π μ j) ≤ IC_{μ^k}(π)`, and when `μ` is supported on
`f.promise`, every `hybridCoordProtocol π μ j` has error `≤ π.errDist (partialFnPow f k) (productDistPow μ k)`. -/
theorem ic_direct_sum_protocol {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {k : ℕ}
    (π : TwoPartyProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) :
    (∑ j : Fin k, internalInfoCost (hybridCoordProtocol π μ j) μ) ≤
      internalInfoCost π (productDistPow μ k) ∧
    ((∀ xy : X × Y, 0 < μ.p xy → xy ∈ f.promise) →
      ∀ j : Fin k, (hybridCoordProtocol π μ j).errDist f μ ≤
        π.errDist (partialFnPow f k) (productDistPow μ k)) := by
  let Dk := protoJointFinDist π (productDistPow μ k)
  let πj (j : Fin k) := hybridCoordProtocol π μ j; let Dj (j : Fin k) := protoJointFinDist (πj j) μ
  let proj (j : Fin k) (ω : ((Fin k → X) × (Fin k → Y)) × Transcript π) : (X × Y) × Transcript (πj j) :=
    ((ω.1.1 j, ω.1.2 j), ((ω.2.1, fun i : IdxLt j => ω.1.1 i.1, fun i : IdxGt j => ω.1.2 i.1), ω.2.2))
  have hlaw : ∀ j, Dj j = Dk.map (proj j) := fun j => by
    ext q; revert q
    change ∀ q : (X × Y) × ((π.Pub × (IdxLt j → X) × (IdxGt j → Y)) × (Fin π.C → Bool)),
      (Dj j).prob q = (Dk.map (proj j)).prob q
    rintro ⟨⟨xj, yj⟩, ⟨⟨rPub, xLt, yGt⟩, τ⟩⟩
    let q₀ : (X × Y) × Transcript (πj j) := ((xj, yj), ((rPub, xLt, yGt), τ))
    dsimp only [Dj, Dk, protoJointFinDist, FinDist.map]
    refine (hybridCoord_joint_law π μ j xj yj rPub xLt yGt τ).trans (Finset.sum_congr rfl fun ω _ => ?_)
    have hiff : ((ω.1.1 j, ω.1.2 j),
        ((ω.2.1, fun i : IdxLt j => ω.1.1 i.1, fun i : IdxGt j => ω.1.2 i.1), ω.2.2)) =
        ((xj, yj), ((rPub, xLt, yGt), τ)) ↔ proj j ω = q₀ := Iff.rfl
    by_cases hp : proj j ω = q₀
    · rw [ite_eq_left_iff.mpr fun hn => absurd (hiff.mpr hp) hn]
      exact (ite_eq_left_iff.mpr fun hn => absurd hp hn).symm
    · rw [ite_eq_right_iff.mpr fun h => absurd (hiff.mp h) hp]
      exact (ite_eq_right_iff.mpr fun h => absurd h hp).symm
  have hmap_eq : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (j : Fin k) (F : (X × Y) × Transcript (πj j) → α) (G : (X × Y) × Transcript (πj j) → β),
      condEntropy (Dj j) F G = condEntropy Dk (fun ω => F (proj j ω)) (fun ω => G (proj j ω)) :=
    fun j F G => condEntropy_eq_of_map_eq _ _ _ _ _ _ fun p => by rw [hlaw j, finDist_map_map]; rfl
  let μFD : FinDist (X × Y) := ⟨μ.p, μ.nonneg, μ.sum_one⟩
  let mXFD : FinDist X := ⟨(margXDist μ).p, (margXDist μ).nonneg, (margXDist μ).sum_one⟩
  let mYFD : FinDist Y := ⟨(margYDist μ).p, (margYDist μ).nonneg, (margYDist μ).sum_one⟩
  have htr_k : ∀ (x : Fin k → X) (y : Fin k → Y),
      (∑ u : Transcript π, (productDistPow μ k).p (x, y) * (π.transcriptDist x y).p u) =
        (productDistPow μ k).p (x, y) := fun x y => by rw [← Finset.mul_sum, (π.transcriptDist x y).sum_one, mul_one]
  have htr_j : ∀ (j : Fin k) (x : X) (y : Y),
      (∑ u : Transcript (πj j), μ.p (x, y) * ((πj j).transcriptDist x y).p u) = μ.p (x, y) :=
    fun j x y => by rw [← Finset.mul_sum, ((πj j).transcriptDist x y).sum_one, mul_one]
  have hDk_XY : entropy Dk Prod.fst = (k : ℝ) * entropyOf μFD := by
    let e : (Fin k → X × Y) ≃ (Fin k → X) × (Fin k → Y) :=
      ⟨fun g => (fun i => (g i).1, fun i => (g i).2), fun xy i => (xy.1 i, xy.2 i), fun _ => rfl, fun _ => rfl⟩
    rw [← entropy_comp_equiv Dk Prod.fst e.symm]
    have hmap : Dk.map (e.symm ∘ Prod.fst) =
        ⟨fun v : Fin k → X × Y => ∏ i : Fin k, μFD.prob (v i),
          fun v => Finset.prod_nonneg fun i _ => μFD.nonneg (v i),
          (piProbDist (fun _ : Fin k => X × Y) (fun _ => μ)).sum_one⟩ := by
      ext g; dsimp only [FinDist.map, Function.comp_apply, Dk, protoJointFinDist, μFD]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (e g)]
      · simp only [Equiv.symm_apply_apply, ↓reduceIte]; rw [htr_k]; rfl
      · intro xy _ hne; exact Finset.sum_eq_zero fun _ _ => by
          simp [show e.symm xy ≠ g from fun h => hne (e.symm.injective (h.trans (e.symm_apply_apply g).symm))]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    unfold entropy; rw [hmap]; exact entropyOf_pi_const μFD k
  have hDk_X : entropy Dk (fun ω => ω.1.1) = (k : ℝ) * entropyOf mXFD := by
    have hmap : Dk.map (fun ω => ω.1.1) =
        ⟨fun v : Fin k → X => ∏ i : Fin k, mXFD.prob (v i), fun v => Finset.prod_nonneg fun i _ => mXFD.nonneg (v i),
          (piProbDist (fun _ : Fin k => X) (fun _ => margXDist μ)).sum_one⟩ := by
      ext xVec; dsimp only [FinDist.map, Dk, protoJointFinDist]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single xVec]
      · simp only [↓reduceIte]; simp_rw [htr_k]; exact (Fintype.prod_sum fun i y => μ.p (xVec i, y)).symm
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    unfold entropy; rw [hmap]; exact entropyOf_pi_const mXFD k
  have hDk_Y : entropy Dk (fun ω => ω.1.2) = (k : ℝ) * entropyOf mYFD := by
    have hmap : Dk.map (fun ω => ω.1.2) =
        ⟨fun v : Fin k → Y => ∏ i : Fin k, mYFD.prob (v i), fun v => Finset.prod_nonneg fun i _ => mYFD.nonneg (v i),
          (piProbDist (fun _ : Fin k => Y) (fun _ => margYDist μ)).sum_one⟩ := by
      ext yVec; dsimp only [FinDist.map, Dk, protoJointFinDist]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single yVec]
      · simp only [↓reduceIte]; simp_rw [htr_k]; exact (Fintype.prod_sum fun i x => μ.p (x, yVec i)).symm
      · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    unfold entropy; rw [hmap]; exact entropyOf_pi_const mYFD k
  have hDj_XY : ∀ j, (Dj j).map (fun q => (q.1.1, q.1.2)) = μFD := fun j => by
    ext xy; dsimp only [FinDist.map, Dj, protoJointFinDist, μFD]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single xy]
    · simp only [Prod.mk.eta, ↓reduceIte]; exact htr_j j xy.1 xy.2
    · intro xy' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hDj_X_Y : ∀ j, condEntropy (Dj j) (fun q => q.1.1) (fun q => q.1.2) = entropyOf μFD - entropyOf mYFD :=
    fun j => by
      rw [condEntropy_eq_entropy_pair_sub]
      have h2 : (Dj j).map (fun q => q.1.2) = mYFD := by
        ext y; dsimp only [FinDist.map, Dj, protoJointFinDist, mYFD, margYDist, margY]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
        · simp only [↓reduceIte]; simp_rw [htr_j j]
        · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      unfold entropy; rw [hDj_XY j, h2]
  have hDj_Y_X : ∀ j, condEntropy (Dj j) (fun q => q.1.2) (fun q => q.1.1) = entropyOf μFD - entropyOf mXFD :=
    fun j => by
      rw [condEntropy_eq_entropy_pair_sub, entropy_pair_comm]
      have h2 : (Dj j).map (fun q => q.1.1) = mXFD := by
        ext x; dsimp only [FinDist.map, Dj, protoJointFinDist, mXFD, margXDist, margX]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp only [↓reduceIte]; simp_rw [htr_j j]
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      unfold entropy; rw [hDj_XY j, h2]
  have hic_le : (∑ j : Fin k, internalInfoCost (πj j) μ) ≤ internalInfoCost π (productDistPow μ k) := by
    have hper : ∀ j : Fin k, internalInfoCost (πj j) μ ≤
        (entropyOf μFD - entropyOf mYFD -
          condEntropy Dk (fun ω => ω.1.1 j) (fun ω => (fun i : IdxLt j => ω.1.1 i.1, (ω.1.2, ω.2)))) +
        (entropyOf μFD - entropyOf mXFD -
          condEntropy Dk (fun ω => ω.1.2 j) (fun ω => (fun i : IdxGt j => ω.1.2 i.1, (ω.1.1, ω.2)))) := fun j => by
      rw [(internalInfoCost_eq_condEntropy (πj j) μ).2, hDj_X_Y j, hDj_Y_X j,
        hmap_eq j (fun q => q.1.1) (fun q => (q.1.2, q.2)), hmap_eq j (fun q => q.1.2) (fun q => (q.1.1, q.2))]
      linarith [condEntropy_le_of_det Dk (fun ω => ω.1.1 j)
          (fun ω => (fun i : IdxLt j => ω.1.1 i.1, (ω.1.2, ω.2))) (fun ω => ((proj j ω).1.2, (proj j ω).2))
          ⟨fun ⟨xLt, yVec, rPub, τ⟩ => (yVec j, ((rPub, xLt, fun i => yVec i.1), τ)), fun _ _ => rfl⟩,
        condEntropy_le_of_det Dk (fun ω => ω.1.2 j)
          (fun ω => (fun i : IdxGt j => ω.1.2 i.1, (ω.1.1, ω.2))) (fun ω => ((proj j ω).1.1, (proj j ω).2))
          ⟨fun ⟨yGt, xVec, rPub, τ⟩ => (xVec j, ((rPub, fun i => xVec i.1, yGt), τ)), fun _ _ => rfl⟩]
    refine (Finset.sum_le_sum fun j _ => hper j).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← condEntropy_pi_eq_sum_lt, ← condEntropy_pi_eq_sum_gt]
    rw [(internalInfoCost_eq_condEntropy π (productDistPow μ k)).2]
    have hXY : condEntropy Dk (fun ω => ω.1.1) (fun ω => ω.1.2) = (k : ℝ) * (entropyOf μFD - entropyOf mYFD) := by
      rw [condEntropy_eq_entropy_pair_sub]; change entropy Dk Prod.fst - _ = _; rw [hDk_XY, hDk_Y]; ring
    have hYX : condEntropy Dk (fun ω => ω.1.2) (fun ω => ω.1.1) = (k : ℝ) * (entropyOf μFD - entropyOf mXFD) := by
      rw [condEntropy_eq_entropy_pair_sub, entropy_pair_comm]; change entropy Dk Prod.fst - _ = _
      rw [hDk_XY, hDk_X]; ring
    linarith only [hXY, hYX]
  refine ⟨hic_le, fun hsupp j => ?_⟩
  let badJB (q : (X × Y) × Transcript (πj j)) : Bool := decide ((πj j).out q.2.1 q.2.2 ≠ f.val q.1.1 q.1.2)
  let badKB (ω : ((Fin k → X) × (Fin k → Y)) × Transcript π) : Bool :=
    decide ((π.out ω.2.1 ω.2.2) j ≠ f.val (ω.1.1 j) (ω.1.2 j))
  have h1 : (πj j).errDist f μ ≤ ((Dk.map (proj j)).map badJB).prob true := by
    have hL : (πj j).errDist f μ = ∑ xy ∈ f.promise, μ.p xy * ∑ u : Transcript (πj j),
        if badJB (xy, u) = true then ((πj j).transcriptDist xy.1 xy.2).p u else 0 := by
      unfold TwoPartyProtocol.errDist probOf
      exact Finset.sum_congr rfl fun xy _ => congrArg (μ.p xy * ·)
        (Finset.sum_congr rfl fun u _ => by simp [badJB])
    rw [hL]; simp_rw [Finset.mul_sum]
    refine (Finset.sum_le_univ_sum_of_nonneg fun xy => Finset.sum_nonneg fun u _ =>
      mul_nonneg (μ.nonneg xy) (by split_ifs <;>
        [exact ((πj j).transcriptDist _ _).nonneg u; exact le_rfl])).trans_eq ?_
    rw [← hlaw j]; dsimp only [FinDist.map, Dj, protoJointFinDist]; symm; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun xy _ => Finset.sum_congr rfl fun u _ => by split_ifs <;> [rfl; ring]
  have h2 : ((Dk.map (proj j)).map badJB).prob true = (Dk.map badKB).prob true := by
    rw [finDist_map_map]; rfl
  refine h1.trans (h2.trans_le ?_); dsimp only [FinDist.map]
  rw [Fintype.sum_prod_type, ← Finset.sum_sdiff (Finset.subset_univ (partialFnPow f k).promise)]
  have hoff : (∑ xy ∈ Finset.univ \ (partialFnPow f k).promise, ∑ u : Transcript π,
      if badKB (xy, u) = true then Dk.prob (xy, u) else 0) = 0 := by
    refine Finset.sum_eq_zero fun xy hxy => Finset.sum_eq_zero fun u _ => ?_
    have h0 : (productDistPow μ k).p xy = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne ((productDistPow μ k).nonneg xy) (Ne.symm hne)
      refine (Finset.mem_sdiff.mp hxy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hsupp _ ?_⟩)
      by_contra hi; exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm (not_lt.mp hi) (μ.nonneg _)))
    dsimp only [Dk, protoJointFinDist]; rw [h0, zero_mul, ite_self]
  rw [hoff, zero_add]; unfold TwoPartyProtocol.errDist probOf
  refine Finset.sum_le_sum fun xy _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
  dsimp only [Dk, protoJointFinDist, badKB]; simp only [decide_eq_true_eq]; split_ifs with h1' h2'
  · exact le_rfl
  · exfalso; exact h2' fun heq => h1' (congrFun heq j)
  · exact mul_nonneg ((productDistPow μ k).nonneg xy) ((π.transcriptDist _ _).nonneg u)
  · simp

/-- **Distributional Information Complexity Direct-Sum Theorem (`ic_direct_sum`):**
When `μ` is supported on `f.promise` (`∀ xy, 0 < μ.p xy → xy ∈ f.promise`, automatic for all
total functions `totalPartialFn F`), `k · IC_μ(f, ε) ≤ IC_{μ^k}(f^k, ε)` for every `0 ≤ ε`. -/
theorem ic_direct_sum {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (k : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsupp : ∀ xy : X × Y, 0 < μ.p xy → xy ∈ f.promise) :
    (k : ℝ) * infoComplexityDist f μ ε ≤ infoComplexityDist (partialFnPow f k) (productDistPow μ k) ε := by
  obtain ⟨p0, h0⟩ := exists_zero_error_protocol (partialFnPow f k) (productDistPow μ k)
  refine le_csInf ⟨internalInfoCost p0 (productDistPow μ k), p0, h0 ▸ hε, rfl⟩ ?_
  rintro _ ⟨π, herr, rfl⟩; obtain ⟨hic_sum, herr_j⟩ := ic_direct_sum_protocol π f μ
  have hbdd : BddBelow {v : ℝ | ∃ p1 : TwoPartyProtocol X Y Z, p1.errDist f μ ≤ ε ∧ v = internalInfoCost p1 μ} :=
    ⟨0, fun _ ⟨p1, _, hv⟩ => hv ▸ internalInfoCost_nonneg p1 μ⟩
  calc (k : ℝ) * infoComplexityDist f μ ε
      = ∑ _j : Fin k, infoComplexityDist f μ ε := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j : Fin k, internalInfoCost (hybridCoordProtocol π μ j) μ := Finset.sum_le_sum fun j _ =>
          csInf_le hbdd ⟨hybridCoordProtocol π μ j, (herr_j hsupp j).trans herr, rfl⟩
    _ ≤ internalInfoCost π (productDistPow μ k) := hic_sum

/-- **`Corollary 1.4` (`corollary1_4_direct_sum_detComm`, Direct-Sum Lower Bound via `prt̄`):**
For any partial function `f : PartialFn X Y Z`, distribution `μ` supported on `f.promise`, `k : ℕ`,
`0 ≤ ε`, `0 < δ ≤ 1`, `ε + 3 * δ < 1`, and deterministic protocol
`P : DetCommProtocol (Fin k → X) (Fin k → Y) (Fin k → Z)` computing `f^k` with `μ^k`-error `≤ ε`:
`k · IC_μ(f, ε) ≤ P.ccCost` and `k · ((δ² / 64) · (log₂(prt̄_{ε + 3δ}^μ(f)) - log₂ |Z|) - δ) ≤ P.ccCost`. -/
theorem corollary1_4_direct_sum_detComm {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (k : ℕ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε3δ : ε + 3 * δ < 1)
    (hsupp : ∀ xy : X × Y, 0 < μ.p xy → xy ∈ f.promise)
    (P : DetCommProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (herrP : (∑ xy ∈ (partialFnPow f k).promise,
      if P.eval xy.1 xy.2 ≠ (partialFnPow f k).val xy.1 xy.2 then (productDistPow μ k).p xy else 0) ≤ ε) :
    (k : ℝ) * infoComplexityDist f μ ε ≤ (P.ccCost : ℝ) ∧
    (k : ℝ) * ((δ ^ 2 / 64) * (log2 (relaxedPartDist f μ (ε + 3 * δ)) - log2 (Fintype.card Z : ℝ)) - δ) ≤
      (P.ccCost : ℝ) := by
  obtain ⟨_, herr_eq, hic_le_cc⟩ := detCommToTwoParty_correct_and_ic_le P (partialFnPow f k) (productDistPow μ k)
  have hbdd : BddBelow {v : ℝ | ∃ π : TwoPartyProtocol (Fin k → X) (Fin k → Y) (Fin k → Z),
      π.errDist (partialFnPow f k) (productDistPow μ k) ≤ ε ∧ v = internalInfoCost π (productDistPow μ k)} :=
    ⟨0, fun _ ⟨π, _, hv⟩ => hv ▸ internalInfoCost_nonneg π _⟩
  have h1 := (ic_direct_sum f μ k hε hsupp).trans
    ((csInf_le hbdd ⟨detCommToTwoParty P, herr_eq.trans_le herrP, rfl⟩).trans hic_le_cc)
  exact ⟨h1, (mul_le_mul_of_nonneg_left (theorem1_1_infoComplexity f μ hε hδ0 hδ1 hε3δ) (Nat.cast_nonneg k)).trans h1⟩

/-! ## Section 2: Zero-Black-Box Literature Instantiations (`Sherstov`, `CHHS23` `γ₂`, `BNS92` `IP_n`) -/

open PNP.SpectralSensitivityAdv1EquivCore (vecNormSq vecNorm matOpNorm frobInner)
open PNP.HadamardSchurGamma2ApproxDegCore (colMaxNorm colMaxNorm_nonneg colMaxNorm_le_of_forall
  gamma2Norm gamma2Norm_le_of_factor)
open PNP.CHHS23Gamma2AndEqOracleSeparationTheorem (abs_entry_le_matOpNorm
  abs_frobInner_le_gamma2Norm_mul_matOpNorm)
open PNP.BNS92CylinderIntersectionsAndDiscrepancyCore (boolSign IsCylinder CylinderIntersection
  discSum discSum_nonneg)
open PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore (gip)
open PNP.BNS92SharpnessAndWitnessTheorem (ip2Bit lindsey_ip2_discrepancy_recovery)

/-- Signed primal approximation matrix `A_{x,y} = ∑_{R ∋ (x,y)} (w_{R,false} - w_{R,true})`. -/
noncomputable def primalSignedMat {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (w : Rect X Y → Bool → ℝ) : Matrix X Y ℝ :=
  fun x y => ∑ R : Rect X Y, if rectMem R (x, y) then w R false - w R true else 0

private theorem abs_boolSgn_sub_primalSigned_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {F : X → Y → Bool} {μ : ProbDist (X × Y)} {ε : ℝ}
    {w : Rect X Y → Bool → ℝ} (hw : IsPrimalDistFeasible (totalPartialFn F) μ ε w) (x : X) (y : Y) :
    |boolSgn (F x y) - primalSignedMat w x y| ≤
      2 * (1 - ∑ R : Rect X Y, if rectMem R (x, y) then w R (F x y) else 0) := by
  let u := ∑ R : Rect X Y, if rectMem R (x, y) then w R false else 0
  let v := ∑ R : Rect X Y, if rectMem R (x, y) then w R true else 0
  have hu : 0 ≤ u := Finset.sum_nonneg fun R _ => by split_ifs <;> [exact hw.nonneg R false; exact le_rfl]
  have hv : 0 ≤ v := Finset.sum_nonneg fun R _ => by split_ifs <;> [exact hw.nonneg R true; exact le_rfl]
  have huv : u + v ≤ 1 := by have hp := hw.pointwise_le (x, y); rw [Fintype.sum_bool] at hp; dsimp only [u, v]; linarith
  have hmat : primalSignedMat w x y = u - v := by
    dsimp only [primalSignedMat, u, v]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hmat]; cases F x y <;> simp only [boolSgn]
  · change |1 - (u - v)| ≤ 2 * (1 - u); rw [abs_le]; constructor <;> linarith
  · change |-1 - (u - v)| ≤ 2 * (1 - v); rw [abs_le]; constructor <;> linarith
private theorem sum_mu_one_sub_primal_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {F : X → Y → Bool} {μ : ProbDist (X × Y)} {ε : ℝ}
    {w : Rect X Y → Bool → ℝ} (hw : IsPrimalDistFeasible (totalPartialFn F) μ ε w) :
    (∑ xy : X × Y, μ.p xy * (1 - ∑ R : Rect X Y, if rectMem R xy then w R (F xy.1 xy.2) else 0)) ≤ ε := by
  have hc := hw.correct; rw [show (totalPartialFn F).promise = Finset.univ from rfl,
    Finset.sdiff_self, Finset.sum_empty, add_zero] at hc
  have h1 : (∑ xy : X × Y, μ.p xy * (1 - ∑ R : Rect X Y, if rectMem R xy then w R (F xy.1 xy.2) else 0)) =
      1 - ∑ xy : X × Y, μ.p xy * ∑ R : Rect X Y, if rectMem R xy then w R (F xy.1 xy.2) else 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, μ.sum_one]
  dsimp only [totalPartialFn] at hc; linarith

/-- **Generalized Discrepancy Lower Bound on `prt̄_ε^μ(F)` (`generalized_discrepancy_le_relaxedPart`):**
`(corr - 2 M ε) / D ≤ prt̄_ε^μ(F)` whenever `∀ R, |∑_R Ψ| ≤ D`, `|Ψ| ≤ M μ`, `corr ≤ ⟨Ψ, (-1)^F⟩`. -/
theorem generalized_discrepancy_le_relaxedPart {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (F : X → Y → Bool) (μ : ProbDist (X × Y))
    (Ψ : X → Y → ℝ) {D M corr ε : ℝ} (hD_pos : 0 < D) (hM_nn : 0 ≤ M) (hε : 0 ≤ ε)
    (hD : ∀ R : Rect X Y, |∑ xy : X × Y, if rectMem R xy then Ψ xy.1 xy.2 else 0| ≤ D)
    (hM : ∀ xy : X × Y, |Ψ xy.1 xy.2| ≤ M * μ.p xy)
    (hcorr : corr ≤ ∑ xy : X × Y, Ψ xy.1 xy.2 * boolSgn (F xy.1 xy.2)) :
    (corr - 2 * M * ε) / D ≤ relaxedPartDist (totalPartialFn F) μ ε := by
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible (totalPartialFn F) hε
  refine le_csInf ⟨primalObj w₀, w₀, hw₀.toDist μ, rfl⟩ ?_; rintro _ ⟨w, hw, rfl⟩; rw [div_le_iff₀ hD_pos]
  have hA : (∑ xy : X × Y, Ψ xy.1 xy.2 * primalSignedMat w xy.1 xy.2) ≤ primalObj w * D := by
    have hswap : (∑ xy : X × Y, Ψ xy.1 xy.2 * primalSignedMat w xy.1 xy.2) =
        ∑ R : Rect X Y, (w R false - w R true) * ∑ xy : X × Y, if rectMem R xy then Ψ xy.1 xy.2 else 0 := by
      unfold primalSignedMat; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun xy _ => by split_ifs <;> ring
    rw [hswap]; unfold primalObj; refine (Finset.sum_le_sum fun R _ => ?_).trans_eq (Finset.sum_mul _ _ D).symm
    rw [Fintype.sum_bool, add_comm (w R true) (w R false)]
    have habs : |w R false - w R true| ≤ w R false + w R true := abs_le.mpr
      ⟨by linarith [hw.nonneg R false, hw.nonneg R true], by linarith [hw.nonneg R false, hw.nonneg R true]⟩
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul habs (hD R) (abs_nonneg _) (by linarith [hw.nonneg R false, hw.nonneg R true])))
  have hE : (∑ xy : X × Y, Ψ xy.1 xy.2 * (boolSgn (F xy.1 xy.2) - primalSignedMat w xy.1 xy.2)) ≤ 2 * M * ε := by
    refine (Finset.sum_le_sum fun xy _ => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (sum_mu_one_sub_primal_le hw) (by positivity)))
    calc Ψ xy.1 xy.2 * (boolSgn (F xy.1 xy.2) - primalSignedMat w xy.1 xy.2)
        ≤ |Ψ xy.1 xy.2| * |boolSgn (F xy.1 xy.2) - primalSignedMat w xy.1 xy.2| := by
            rw [← abs_mul]; exact le_abs_self _
      _ ≤ (M * μ.p xy) * (2 * (1 - ∑ R : Rect X Y, if rectMem R xy then w R (F xy.1 xy.2) else 0)) :=
            mul_le_mul (hM xy) (abs_boolSgn_sub_primalSigned_le hw xy.1 xy.2)
              (abs_nonneg _) (mul_nonneg hM_nn (μ.nonneg xy))
      _ = (2 * M) * (μ.p xy * (1 - ∑ R : Rect X Y, if rectMem R xy then w R (F xy.1 xy.2) else 0)) := by ring
  have hsplit : (∑ xy : X × Y, Ψ xy.1 xy.2 * boolSgn (F xy.1 xy.2)) =
      (∑ xy : X × Y, Ψ xy.1 xy.2 * primalSignedMat w xy.1 xy.2) +
      (∑ xy : X × Y, Ψ xy.1 xy.2 * (boolSgn (F xy.1 xy.2) - primalSignedMat w xy.1 xy.2)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- **Sherstov Generalized-Discrepancy → Information Complexity Bridge (`sherstov_gen_disc_ic_lb`):**
Upgrades `SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb` to `IC_μ(F, ε)` via `Thm 1.1`. -/
theorem sherstov_gen_disc_ic_lb {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (F : X → Y → Bool) (μ : ProbDist (X × Y)) (Ψ : X → Y → ℝ) {D M corr ε δ : ℝ}
    (hD_pos : 0 < D) (hM_nn : 0 ≤ M) (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε3δ : ε + 3 * δ < 1)
    (hD : ∀ R : Rect X Y, |∑ xy : X × Y, if rectMem R xy then Ψ xy.1 xy.2 else 0| ≤ D)
    (hM : ∀ xy : X × Y, |Ψ xy.1 xy.2| ≤ M * μ.p xy)
    (hcorr : corr ≤ ∑ xy : X × Y, Ψ xy.1 xy.2 * boolSgn (F xy.1 xy.2))
    (hnum : 0 < corr - 2 * M * (ε + 3 * δ)) :
    (δ ^ 2 / 64) * (log2 ((corr - 2 * M * (ε + 3 * δ)) / D) - 1) - δ ≤
      infoComplexityDist (totalPartialFn F) μ ε ∧
    (∀ P : PNP.GoosPitassiCBSLiftingEngine.RandProtocol X Y Bool,
      P.ErrLe (fun x y v => v = F x y) ε → corr - 2 * ε * M ≤ (2 : ℝ) ^ P.cost * D) := by
  refine ⟨?_, fun P hP => ?_⟩
  · have hprt := generalized_discrepancy_le_relaxedPart F μ Ψ hD_pos hM_nn (ε := ε + 3 * δ) (by linarith) hD hM hcorr
    have hthm := theorem1_1_infoComplexity (totalPartialFn F) μ hε hδ0 hδ1 hε3δ
    have hlog := log2_le_log2 (div_pos hnum hD_pos) hprt
    rw [show log2 (Fintype.card Bool : ℝ) = 1 by simp [log2_two]] at hthm; nlinarith [sq_nonneg δ]
  · refine PNP.SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb F Ψ D M corr ε
      (fun A B => ?_) ?_ ?_ P hε hP
    · have h0 : (∑ a ∈ A, ∑ b ∈ B, Ψ a b) = ∑ a ∈ A, ∑ b ∈ B, if rectMem (A, B) (a, b) then Ψ a b else 0 :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by simp [rectMem, ha, hb]
      have hAB : (∑ a ∈ A, ∑ b ∈ B, Ψ a b) = ∑ xy : X × Y, if rectMem (A, B) xy then Ψ xy.1 xy.2 else 0 := by
        rw [h0, Fintype.sum_prod_type, Finset.sum_subset (Finset.subset_univ A)
          (fun a _ ha => Finset.sum_eq_zero fun _ _ => by simp [rectMem, ha])]
        exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_subset (Finset.subset_univ B) fun b _ hb => by simp [rectMem, hb]
      rw [hAB]; exact hD (A, B)
    · rw [← show (∑ xy : X × Y, |Ψ xy.1 xy.2|) = ∑ x : X, ∑ y : Y, |Ψ x y| from Fintype.sum_prod_type _]
      exact (Finset.sum_le_sum fun xy _ => hM xy).trans_eq (by rw [← Finset.mul_sum, μ.sum_one, mul_one])
    · refine hcorr.trans_eq ?_; rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by cases F x y <;> rfl
private theorem primalSignedMat_gamma2_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {w : Rect X Y → Bool → ℝ} (hw : ∀ R b, 0 ≤ w R b) :
    gamma2Norm (primalSignedMat w) ≤ primalObj w := by
  let e := Fintype.equivFin (Rect X Y × Bool)
  let Xm : Matrix (Fin (Fintype.card (Rect X Y × Bool))) X ℝ := fun a x =>
    if x ∈ (e.symm a).1.1 then Real.sqrt (w (e.symm a).1 (e.symm a).2) else 0
  let Ym : Matrix (Fin (Fintype.card (Rect X Y × Bool))) Y ℝ := fun a y =>
    if y ∈ (e.symm a).1.2 then boolSgn (e.symm a).2 * Real.sqrt (w (e.symm a).1 (e.symm a).2) else 0
  have hW_nn : 0 ≤ primalObj w := Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun b _ => hw R b
  have hXY : Xmᵀ * Ym = primalSignedMat w := by
    ext x y; rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
    refine (Fintype.sum_equiv e.symm _ (fun Rb : Rect X Y × Bool =>
      (if x ∈ Rb.1.1 then Real.sqrt (w Rb.1 Rb.2) else 0) *
      (if y ∈ Rb.1.2 then boolSgn Rb.2 * Real.sqrt (w Rb.1 Rb.2) else 0)) (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type]; unfold primalSignedMat
    refine Finset.sum_congr rfl fun R _ => ?_; rw [Fintype.sum_bool]
    by_cases hx : x ∈ R.1 <;> by_cases hy : y ∈ R.2
    · have hrm : rectMem R (x, y) := ⟨hx, hy⟩; simp only [hx, hy, hrm, ↓reduceIte, boolSgn]
      calc Real.sqrt (w R true) * (-1 * Real.sqrt (w R true)) + Real.sqrt (w R false) * (1 * Real.sqrt (w R false))
          = Real.sqrt (w R false) * Real.sqrt (w R false) - Real.sqrt (w R true) * Real.sqrt (w R true) := by ring
        _ = w R false - w R true := by rw [Real.mul_self_sqrt (hw R false), Real.mul_self_sqrt (hw R true)]
    · simp [hx, hy, show ¬ rectMem R (x, y) from fun h => hy h.2]
    · simp [hx, hy, show ¬ rectMem R (x, y) from fun h => hx h.1]
    · simp [hx, hy, show ¬ rectMem R (x, y) from fun h => hx h.1]
  have hcolX : colMaxNorm Xm ≤ Real.sqrt (primalObj w) := by
    refine colMaxNorm_le_of_forall (Real.sqrt_nonneg _) fun x => Real.sqrt_le_sqrt ?_; unfold vecNormSq
    refine (Fintype.sum_equiv e.symm _ (fun Rb : Rect X Y × Bool =>
      (if x ∈ Rb.1.1 then Real.sqrt (w Rb.1 Rb.2) else 0) ^ 2) (fun _ => rfl)).trans_le ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun b _ => ?_
    by_cases hx : x ∈ R.1
    · simp only [hx, ↓reduceIte, Real.sq_sqrt (hw R b)]; exact le_rfl
    · simp only [hx, ↓reduceIte]; norm_num; exact hw R b
  have hcolY : colMaxNorm Ym ≤ Real.sqrt (primalObj w) := by
    refine colMaxNorm_le_of_forall (Real.sqrt_nonneg _) fun y => Real.sqrt_le_sqrt ?_; unfold vecNormSq
    refine (Fintype.sum_equiv e.symm _ (fun Rb : Rect X Y × Bool =>
      (if y ∈ Rb.1.2 then boolSgn Rb.2 * Real.sqrt (w Rb.1 Rb.2) else 0) ^ 2) (fun _ => rfl)).trans_le ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun b _ => ?_
    by_cases hy : y ∈ R.2
    · simp only [hy, ↓reduceIte, mul_pow, show boolSgn b ^ 2 = 1 by cases b <;> norm_num [boolSgn],
        one_mul, Real.sq_sqrt (hw R b)]; exact le_rfl
    · simp only [hy, ↓reduceIte]; norm_num; exact hw R b
  exact (gamma2Norm_le_of_factor Xm Ym hXY).trans
    ((mul_le_mul hcolX hcolY (colMaxNorm_nonneg Ym) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hW_nn))

/-- **`CHHS23` `γ₂` Operator-Norm Witness Lower Bound on `prt̄_ε^unif(F)` (`gamma2_opNorm_witness_le_relaxedPart`):**
Via `CHHS23Gamma2AndEqOracleSeparationTheorem.{abs_entry_le_matOpNorm, abs_frobInner_le_gamma2Norm_mul_matOpNorm}`,
any witness matrix `B` (`‖B‖_op > 0`) bounds `prt̄_ε^unif(F)` from below. -/
theorem gamma2_opNorm_witness_le_relaxedPart {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (F : X → Y → Bool) (B : Matrix X Y ℝ) {ε : ℝ} (hB : 0 < matOpNorm B) (hε : 0 ≤ ε) :
    (|frobInner (fun x y => boolSgn (F x y)) B| / matOpNorm B -
        2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * ε) /
      (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ)) ≤
      relaxedPartDist (totalPartialFn F) (unifProbDist (X × Y)) ε := by
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hX_pos) (Real.sqrt_pos.mpr hY_pos)
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible (totalPartialFn F) hε
  refine le_csInf ⟨primalObj w₀, w₀, hw₀.toDist _, rfl⟩ ?_; rintro _ ⟨w, hw, rfl⟩; rw [div_le_iff₀ hden_pos]
  have hA : |frobInner (primalSignedMat w) B| ≤
      (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ) * primalObj w) * matOpNorm B :=
    (abs_frobInner_le_gamma2Norm_mul_matOpNorm (primalSignedMat w) B).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (primalSignedMat_gamma2_le hw.nonneg) hden_pos.le) hB.le)
  have hsum_err : (∑ xy : X × Y, (1 - ∑ R : Rect X Y, if rectMem R xy then w R (F xy.1 xy.2) else 0)) ≤
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * ε := by
    have hN : (Fintype.card (X × Y) : ℝ) = (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    have hN_pos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := mul_pos hX_pos hY_pos
    have hmu := mul_le_mul_of_nonneg_left (sum_mu_one_sub_primal_le hw) hN_pos.le
    rw [Finset.mul_sum] at hmu; refine le_trans (le_of_eq (Finset.sum_congr rfl fun xy _ => ?_)) hmu
    simp only [unifProbDist, hN]; field_simp [hN_pos.ne']
  have hdiff : |frobInner (fun x y => boolSgn (F x y)) B - frobInner (primalSignedMat w) B| ≤
      2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * ε * matOpNorm B := by
    rw [show frobInner (fun x y => boolSgn (F x y)) B - frobInner (primalSignedMat w) B =
        ∑ xy : X × Y, (boolSgn (F xy.1 xy.2) - primalSignedMat w xy.1 xy.2) * B xy.1 xy.2 by
      unfold frobInner; simp_rw [← Finset.sum_sub_distrib, ← sub_mul, Fintype.sum_prod_type]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun xy => (2 * (1 - ∑ R : Rect X Y, if rectMem R xy then w R (F xy.1 xy.2) else 0)) * matOpNorm B)
      fun xy _ => ?_).trans ?_)
    · rw [abs_mul]; have hbd := abs_boolSgn_sub_primalSigned_le hw xy.1 xy.2
      exact mul_le_mul hbd (abs_entry_le_matOpNorm B xy.1 xy.2) (abs_nonneg _) ((abs_nonneg _).trans hbd)
    · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_err zero_le_two) hB.le]
  have htri : |frobInner (fun x y => boolSgn (F x y)) B| ≤ |frobInner (primalSignedMat w) B| +
      |frobInner (fun x y => boolSgn (F x y)) B - frobInner (primalSignedMat w) B| := by
    simpa only [add_sub_cancel] using abs_add_le (frobInner (primalSignedMat w) B)
      (frobInner (fun x y => boolSgn (F x y)) B - frobInner (primalSignedMat w) B)
  have hdiv := (div_le_iff₀ hB).mpr (show |frobInner (fun x y => boolSgn (F x y)) B| ≤
    (primalObj w * (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ)) +
      2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * ε) * matOpNorm B by linarith)
  linarith

/-- **`CHHS23` `γ₂` → Information Complexity Bridge (`chhs23_gamma2_ic_lb`):**
Combines `gamma2_opNorm_witness_le_relaxedPart` with `theorem1_1_infoComplexity` under `unifProbDist`. -/
theorem chhs23_gamma2_ic_lb {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (F : X → Y → Bool) (B : Matrix X Y ℝ) {ε δ : ℝ}
    (hB : 0 < matOpNorm B) (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε3δ : ε + 3 * δ < 1)
    (hpos : 0 < |frobInner (fun x y => boolSgn (F x y)) B| / matOpNorm B -
        2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (ε + 3 * δ)) :
    (δ ^ 2 / 64) * (log2 ((|frobInner (fun x y => boolSgn (F x y)) B| / matOpNorm B -
          2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (ε + 3 * δ)) /
        (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ))) - 1) - δ ≤
      infoComplexityDist (totalPartialFn F) (unifProbDist (X × Y)) ε := by
  have hden_pos : 0 < Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hprt := gamma2_opNorm_witness_le_relaxedPart F B hB (by linarith : 0 ≤ ε + 3 * δ)
  have hthm := theorem1_1_infoComplexity (totalPartialFn F) (unifProbDist (X × Y)) hε hδ0 hδ1 hε3δ
  have hlog := log2_le_log2 (div_pos hpos hden_pos) hprt
  rw [show log2 (Fintype.card Bool : ℝ) = 1 by simp [log2_two]] at hthm; nlinarith [sq_nonneg δ]

/-- Two-party inner product `IP_n(x, y) = ⨁_{i < n} (x_i ∧ y_i)` instantiated via `BNS92` `gip 2 n`. -/
def ip2Fn (n : ℕ) (x y : Fin n → Bool) : Bool := gip 2 n (fun j => if j.val = 0 then x else y)

/-- **Lindsey's Lemma Lower Bound on `prt̄_ε^unif(IP_n)` (`ip2_lindsey_relaxedPart_lb`):**
Instantiates `lindsey_ip2_discrepancy_recovery` into `discrepancy_le_relaxedPartDist`. -/
theorem ip2_lindsey_relaxedPart_lb (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 - 2 * ε) * Real.sqrt ((2 : ℝ) ^ n) ≤
      relaxedPartDist (totalPartialFn (ip2Fn n)) (unifProbDist ((Fin n → Bool) × (Fin n → Bool))) ε := by
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  rw [show (1 - 2 * ε) * Real.sqrt ((2 : ℝ) ^ n) = (1 - 2 * ε) / (1 / Real.sqrt ((2 : ℝ) ^ n)) by
    field_simp [hsqrt_pos.ne']]
  refine discrepancy_le_relaxedPartDist (ip2Fn n) _ (div_pos zero_lt_one hsqrt_pos) hε fun R => ?_
  let e2 : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin 2 → Fin n → Bool) :=
    ⟨fun xy j => if j.val = 0 then xy.1 else xy.2, fun X => (X 0, X 1), fun ⟨_, _⟩ => rfl,
      fun X => funext fun ⟨j, _⟩ => by match j with | 0 => rfl | 1 => rfl⟩
  let C : CylinderIntersection 2 (Fin n → Bool) :=
    ⟨fun j X => if j.val = 0 then decide (X 1 ∈ R.2) else decide (X 0 ∈ R.1),
      fun ⟨j, _⟩ X Y hXY => by
        match j with
        | 0 => simp only [↓reduceIte]; rw [hXY 1 (fun h => by simpa using congrArg Fin.val h)]
        | 1 => simp only [Nat.one_ne_zero, ↓reduceIte]; rw [hXY 0 (fun h => by simpa using congrArg Fin.val h)]⟩
  have hcard : (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    simp [Fintype.card_prod, Fintype.card_pi, two_mul, pow_add]
  have hsum_eq : (∑ xy : (Fin n → Bool) × (Fin n → Bool),
      if rectMem R xy then (unifProbDist ((Fin n → Bool) × (Fin n → Bool))).p xy *
        boolSgn (ip2Fn n xy.1 xy.2) else 0) =
      ((∑ X : Fin 2 → Fin n → Bool, if C.mem X then boolSign (gip 2 n X) else 0 : ℤ) : ℝ) / (2 : ℝ) ^ (2 * n) := by
    simp only [unifProbDist, hcard]; rw [div_eq_inv_mul, show (∑ xy : (Fin n → Bool) × (Fin n → Bool),
        if rectMem R xy then ((2 : ℝ) ^ (2 * n))⁻¹ * boolSgn (ip2Fn n xy.1 xy.2) else 0) =
        ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ xy : (Fin n → Bool) × (Fin n → Bool),
          if rectMem R xy then boolSgn (ip2Fn n xy.1 xy.2) else 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
    congr 1; push_cast; refine Fintype.sum_equiv e2 _ _ fun xy => ?_
    have hmem : rectMem R xy ↔ C.mem (e2 xy) = true := by
      simp only [CylinderIntersection.mem, decide_eq_true_eq, rectMem]
      exact ⟨fun ⟨h1, h2⟩ ⟨j, _⟩ => by match j with | 0 => simp [C, e2, h2] | 1 => simp [C, e2, h1],
        fun hall => ⟨of_decide_eq_true (by simpa [C, e2] using hall 1),
          of_decide_eq_true (by simpa [C, e2] using hall 0)⟩⟩
    have hsgn : boolSgn (ip2Fn n xy.1 xy.2) = (boolSign (gip 2 n (e2 xy)) : ℝ) := by
      unfold ip2Fn; dsimp only [e2]; cases gip 2 n (fun j => if j.val = 0 then xy.1 else xy.2) <;>
        norm_num [boolSgn, boolSign]
    by_cases hr : rectMem R xy
    · simp only [hr, hmem.mp hr, ↓reduceIte, hsgn]
    · simp [hr, show ¬ C.mem (e2 xy) = true from fun hc => hr (hmem.mpr hc)]
  rw [hsum_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n)), ← Int.cast_abs]
  change (discSum (gip 2 n) C.mem : ℝ) / (2 : ℝ) ^ (2 * n) ≤ 1 / Real.sqrt ((2 : ℝ) ^ n)
  have hlind : (discSum (gip 2 n) C.mem : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * n) := by
    exact_mod_cast (lindsey_ip2_discrepancy_recovery n).2 C.mem ⟨C, fun _ => rfl⟩
  refine (div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le hlind) (by positivity)).trans_eq ?_
  rw [div_eq_div_iff (by positivity : (2 : ℝ) ^ (2 * n) ≠ 0) hsqrt_pos.ne', one_mul, ← Real.sqrt_mul (by positivity),
    show (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ n = ((2 : ℝ) ^ (2 * n)) ^ 2 by rw [← pow_add, ← pow_mul]; congr 1; omega,
    Real.sqrt_sq (by positivity)]

/-- **`Ω(n)` Distributional Information Complexity of `IP_n` (`ip2_infoComplexity_omega_n`):**
Proves `n / 32768 - 513 / 8192 ≤ IC_unif(IP_n, 1/16)` (`Ω(n)` bits, `0` black-boxes). -/
theorem ip2_infoComplexity_omega_n (n : ℕ) :
    (n : ℝ) / 32768 - 513 / 8192 ≤
      infoComplexityDist (totalPartialFn (ip2Fn n)) (unifProbDist ((Fin n → Bool) × (Fin n → Bool))) (1 / 16) := by
  have hthm := theorem1_1_infoComplexity (totalPartialFn (ip2Fn n))
    (unifProbDist ((Fin n → Bool) × (Fin n → Bool)))
    (ε := 1 / 16) (δ := 1 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 16 : ℝ) + 3 * (1 / 16) = 1 / 4 by norm_num,
    show log2 (Fintype.card Bool : ℝ) = 1 by simp [log2_two]] at hthm
  have hv_pos : 0 < (1 - 2 * (1 / 4 : ℝ)) * Real.sqrt ((2 : ℝ) ^ n) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hlog_le := log2_le_log2 hv_pos (ip2_lindsey_relaxedPart_lb n (ε := 1 / 4) (by norm_num))
  have hv_sq : ((1 - 2 * (1 / 4 : ℝ)) * Real.sqrt ((2 : ℝ) ^ n)) *
      ((1 - 2 * (1 / 4 : ℝ)) * Real.sqrt ((2 : ℝ) ^ n)) = (2 : ℝ) ^ n / (2 : ℝ) ^ 2 := by
    nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
  have hm := log2_mul hv_pos.ne' hv_pos.ne'
  rw [hv_sq, log2_div (by positivity) (by positivity), log2_pow 2 n, log2_pow 2 2, log2_two] at hm; linarith

/-- **`Ω(k · n)` Direct-Sum Communication Lower Bound on `(IP_n)^k` (`ip2_direct_sum_comm_omega_kn`):**
Every deterministic protocol `P` computing `(ip2Fn n)^k` with uniform error `≤ 1/16` requires
`P.ccCost ≥ k · (n / 32768 - 513 / 8192)`. -/
theorem ip2_direct_sum_comm_omega_kn (n k : ℕ)
    (P : DetCommProtocol (Fin k → Fin n → Bool) (Fin k → Fin n → Bool) (Fin k → Bool))
    (herrP : (∑ xy ∈ (partialFnPow (totalPartialFn (ip2Fn n)) k).promise,
      if P.eval xy.1 xy.2 ≠ (partialFnPow (totalPartialFn (ip2Fn n)) k).val xy.1 xy.2 then
        (productDistPow (unifProbDist ((Fin n → Bool) × (Fin n → Bool))) k).p xy else 0) ≤ 1 / 16) :
    (k : ℝ) * ((n : ℝ) / 32768 - 513 / 8192) ≤ (P.ccCost : ℝ) :=
  (mul_le_mul_of_nonneg_left (ip2_infoComplexity_omega_n n) (Nat.cast_nonneg k)).trans
    (corollary1_4_direct_sum_detComm (totalPartialFn (ip2Fn n)) (unifProbDist ((Fin n → Bool) × (Fin n → Bool))) k
      (ε := 1 / 16) (δ := 1 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun xy _ => Finset.mem_univ xy) P herrP).1

/-! ## Section 3: Concrete `decide` & Clocked `Type 0` `BMPolyTimeFn` Witnesses, Atlas & Four-Barriers -/
private def mkBool2 (b0 b1 : Bool) : Fin 2 → Bool | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1
/-- Concrete kernel `decide` witnesses verifying `ip2Fn 2 = ip2Bit` and `DetZeroCommProtocol.eval`. -/
theorem concrete_kllrx12_witnesses :
    (∀ x y : Fin 4, ip2Fn 2 (mkBool2 (x.val % 2 == 1) ((x.val / 2) % 2 == 1))
        (mkBool2 (y.val % 2 == 1) ((y.val / 2) % 2 == 1)) = ip2Bit x y) ∧
    (∀ a b : Option Bool, (DetZeroCommProtocol.mk (fun _ : Unit => a) (fun _ : Unit => b)).eval () () =
        some true ↔ a = some true ∧ b = some true) := by decide
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail
private theorem core_wordBitWindow : ∀ k : Nat, PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k)
  | 0 => PNP.HeytingFPBinaryBridge.core_headBit
  | k + 1 => (PNP.HeytingFPBinaryBridge.core_comp (core_wordBitWindow k)
      PNP.HeytingFPBinaryBridge.core_tailW).of_eq fun _ => rfl
private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool := wordBitWindow k w == [true]
private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k) (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq
    fun _ => rfl
private theorem core_boolNot {p : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [!p w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp (PNP.HeytingFPBinaryBridge.core_const [false])
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun w => by cases p w <;> rfl
private theorem core_boolAnd {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w && q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp hq (PNP.HeytingFPBinaryBridge.core_const [false])).of_eq
    fun w => by cases p w <;> rfl
private theorem core_boolXor {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [xor (p w) (q w)]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp (core_boolNot hq) hq).of_eq fun w => by cases p w <;> cases q w <;> rfl
/-- Constructive `Type 0` Boolean decider evaluating `ip2Fn 2` on 4-bit words `[x 0, x 1, y 0, y 1]`. -/
def ip2N2Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  xor (wordBitBool 0 w && wordBitBool 2 w) (wordBitBool 1 w && wordBitBool 3 w)
/-- Constructive `Type 0` Boolean decider evaluating non-abort agreement (`eval = some z`) on 4-bit words. -/
def zeroCommAgreeWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  (wordBitBool 0 w && wordBitBool 2 w) && !xor (wordBitBool 1 w) (wordBitBool 3 w)
private theorem ip2N2Word_eq_bits (x0 x1 y0 y1 : Bool) :
    ip2N2Word [x0, x1, y0, y1] = ip2Fn 2 (mkBool2 x0 x1) (mkBool2 y0 y1) := by revert x0 x1 y0 y1; decide
/-- Exact semantic agreement between `ip2N2Word` and `ip2Fn 2` across all `(x, y) ∈ ({0,1}²)²`. -/
theorem ip2N2Word_eq_ip2Fn2 (x y : Fin 2 → Bool) : ip2N2Word [x 0, x 1, y 0, y 1] = ip2Fn 2 x y := by
  have hx : x = mkBool2 (x 0) (x 1) := funext fun ⟨i, _⟩ => by match i with | 0 => rfl | 1 => rfl
  have hy : y = mkBool2 (y 0) (y 1) := funext fun ⟨i, _⟩ => by match i with | 0 => rfl | 1 => rfl
  rw [ip2N2Word_eq_bits, ← hx, ← hy]

/-- Exact semantic agreement between `zeroCommAgreeWord` and `DetZeroCommProtocol.eval` non-abort. -/
theorem zeroCommAgreeWord_eq_eval : ∀ aSome aVal bSome bVal : Bool,
    zeroCommAgreeWord [aSome, aVal, bSome, bVal] =
      ((DetZeroCommProtocol.mk (fun _ : Unit => if aSome then some aVal else none)
        (fun _ : Unit => if bSome then some bVal else none)).eval () ()).isSome := by decide

/-- Both `ip2N2Word` and `zeroCommAgreeWord` are clocked `Type 0` polynomial-time computable in
`CorePolyTimeFn`, `BMPolyTimeFn` (`HeytingFPBinaryBridge`), and `PolyTimeFn` (`0` `OracleRAM`). -/
theorem kllrx12_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ip2N2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ip2N2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ip2N2Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [zeroCommAgreeWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [zeroCommAgreeWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [zeroCommAgreeWord w])) := by
  have h1 := core_boolXor (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 2))
    (core_boolAnd (core_wordBitBool 1) (core_wordBitBool 3))
  have h2 := core_boolAnd (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 2))
    (core_boolNot (core_boolXor (core_wordBitBool 1) (core_wordBitBool 3)))
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Master `KLLRX12` Information Complexity & Relaxed Partition Bound Atlas Package:**
Bundles core theorems, `[KLLRX12-E1..E6]` repairs/counterexamples, and `Sherstov`/`CHHS23`/`IP_n` bridges. -/
structure KLLRX12InfoComplexityAtlasPackage : Prop where
  claimA2_to_primal : type_of% @claimA2_def32_to_primalDist
  claimA2_to_def32 : type_of% @claimA2_primalDist_to_def32
  lemma3_3_srec : type_of% @lemma3_3_srec_le_relaxedPart_le_part
  theorem5_4_srec_disc : type_of% @theorem5_4_generalized_corruption
  e6_delta_two_refutation : type_of% @e6_thm5_4_delta_two_refutation
  e4_marg_pos : type_of% @margDist_pos_of_pos
  e5_exp_log2_gt : type_of% @exp_one_mul_log_two_gt_448_div_243
  lemma4_3_subgaussian : type_of% @lemma4_3_bad_set_prob_le
  e3_claim4_2_rejection : type_of% @claim4_2_both_accept_and_tv
  e2_ceiling_violation : type_of% @e2_unpadded_64_ceiling_violation
  e2_param_bounds : type_of% @e2_protocol44_param_bounds
  claim4_6_protocol44 : type_of% @claim4_6_protocol44_bounds
  e1_tilt_counterexample : type_of% @e1_bayesian_tilt_counterexample_exact
  e1_repair_a : type_of% @lemma3_4_repair_a_unconditioned
  e1_repair_b : type_of% @lemma3_4_repair_b_standalone
  theorem1_1_main : type_of% @theorem1_1_infoComplexity
  corollary3_5_hierarchy : type_of% @corollary3_5_hierarchy
  ic_condEntropy_equiv : type_of% @internalInfoCost_eq_condEntropy
  ic_le_comm_cost : type_of% @internalInfoCost_le_cost
  ic_direct_sum_thm : type_of% @ic_direct_sum
  corollary1_4_direct_sum : type_of% @corollary1_4_direct_sum_detComm
  sherstov_ic_bridge : type_of% @sherstov_gen_disc_ic_lb
  chhs23_gamma2_ic_bridge : type_of% @chhs23_gamma2_ic_lb
  ip2_lindsey_omega_n : type_of% @ip2_infoComplexity_omega_n
  ip2_direct_sum_omega_kn : type_of% @ip2_direct_sum_comm_omega_kn

/-- **Grand `KLLRX12` Atlas (`kllrx12_info_complexity_atlas`):** Every theorem in
`KLLRX12InfoComplexityAtlasPackage` holds unconditionally from `{propext, Classical.choice, Quot.sound}`. -/
theorem kllrx12_info_complexity_atlas : KLLRX12InfoComplexityAtlasPackage :=
  ⟨@claimA2_def32_to_primalDist, @claimA2_primalDist_to_def32, @lemma3_3_srec_le_relaxedPart_le_part,
   @theorem5_4_generalized_corruption, @e6_thm5_4_delta_two_refutation, @margDist_pos_of_pos,
   @exp_one_mul_log_two_gt_448_div_243, @lemma4_3_bad_set_prob_le, @claim4_2_both_accept_and_tv,
   @e2_unpadded_64_ceiling_violation, @e2_protocol44_param_bounds, @claim4_6_protocol44_bounds,
   @e1_bayesian_tilt_counterexample_exact, @lemma3_4_repair_a_unconditioned, @lemma3_4_repair_b_standalone,
   @theorem1_1_infoComplexity, @corollary3_5_hierarchy, @internalInfoCost_eq_condEntropy, @internalInfoCost_le_cost,
   @ic_direct_sum, @corollary1_4_direct_sum_detComm, @sherstov_gen_disc_ic_lb, @chhs23_gamma2_ic_lb,
   @ip2_infoComplexity_omega_n, @ip2_direct_sum_comm_omega_kn⟩

/-- **Peano-Free `KLLRX12` + `Type 0` Clocked `BMPolyTimeFn` + Four-Barrier Synthesis.** -/
theorem kllrx12_type0_and_peano_free_barriers_bridge :
    KLLRX12InfoComplexityAtlasPackage ∧ type_of% @concrete_kllrx12_witnesses ∧
    type_of% @kllrx12_words_clocked_polytime ∧
    (∀ x y : Fin 2 → Bool, ip2N2Word [x 0, x 1, y 0, y 1] = ip2Fn 2 x y) ∧ type_of% @zeroCommAgreeWord_eq_eval ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨kllrx12_info_complexity_atlas, @concrete_kllrx12_witnesses, @kllrx12_words_clocked_polytime,
   ip2N2Word_eq_ip2Fn2, @zeroCommAgreeWord_eq_eval,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩
/-! ## Section 4: Isolated Single Peano-Consistent Grand Barrier Synthesis Capstone -/
/-- **Isolated Peano-Consistent Capstone (`kllrx12_grand_barrier_and_escape_capstone`):**
The sole declaration in the `KLLRX12` formalization assuming Peano consistency. -/
theorem kllrx12_grand_barrier_and_escape_capstone [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    KLLRX12InfoComplexityAtlasPackage ∧ type_of% @kllrx12_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨kllrx12_info_complexity_atlas, @kllrx12_type0_and_peano_free_barriers_bridge,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.KLLRX12InfoComplexityAtlas
