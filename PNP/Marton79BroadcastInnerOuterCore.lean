/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GelfandPinsker80NonCausalStateCore
/-!
# Marton Broadcast Channel Inner/Outer Bounds and Blackwell Separation Core
Formalizes the 2-receiver discrete memoryless broadcast channel (`DMBC`), Cover's (1972) same-marginal
error invariance and 4-tier degradation hierarchy, multi-letter Fano converses for degraded (`Cover '72`,
`Bergmans '73/'74`), degraded-message-set (`Körner–Marton '77`), more-capable / less-noisy (`El Gamal '79`),
and general UVW outer bounds (`Nair–El Gamal '07`), Marton's (1979) correlated-auxiliary inner bound and
Fourier–Motzkin bin-splitting elimination, and the exact algebraic separation on the **Blackwell broadcast
channel** proving that correlated auxiliaries achieve sum-rate `log₂ 3` whereas **every** finite independent
auxiliary pair `U₁ ⊥ U₂` is strictly bounded below `log₂ 3`.
## Prior Art Attribution
- `https://github.com/google-deepmind/formal-papers` formalizes computational broadcast complexity
  (`ComputationBroadcast`), and `https://github.com/cslib-community/cslib-frontier` formalizes Marton's
  concentration-of-measure transportation inequality (`MartonTransportation.lean`); neither formalizes
  Shannon-theoretic broadcast channel capacity regions, Marton's random-binning inner bound, the
  Nair–El Gamal UVW outer bound, or the Blackwell correlated-auxiliary separation.
## References
- T. M. Cover (1972), *Broadcast channels*, *IEEE Trans. Inform. Theory* 18:2–14,
  `doi:10.1109/TIT.1972.1054727`.
- P. Bergmans (1973), *Random coding theorem for broadcast channels with degraded components*,
  *IEEE Trans. Inform. Theory* 19:197–207, `doi:10.1109/TIT.1973.1054980`.
- P. Bergmans (1974), *A simple converse for broadcast channels with additive white Gaussian noise*,
  *IEEE Trans. Inform. Theory* 20:279–280, `doi:10.1109/TIT.1974.1055184`.
- J. Körner and K. Marton (1977), *General broadcast channels with degraded message sets*,
  *IEEE Trans. Inform. Theory* 23:60–64, `doi:10.1109/TIT.1977.1055655`.
- A. El Gamal (1979), *The capacity of a class of broadcast channels*,
  *IEEE Trans. Inform. Theory* 25:166–169, `doi:10.1109/TIT.1979.1056029`.
- K. Marton (1979), *A coding theorem for the discrete memoryless broadcast channel*,
  *IEEE Trans. Inform. Theory* 25:306–311, `doi:10.1109/TIT.1979.1056046`.
- C. Nair and A. El Gamal (2007), *An Outer Bound to the Capacity Region of the Broadcast Channel*,
  *IEEE Trans. Inform. Theory* 53:350–355, `doi:10.1109/TIT.2006.887492`.
- A. El Gamal and Y.-H. Kim (2011), *Network Information Theory*, Cambridge Univ. Press,
  `doi:10.1017/CBO9781139030687`.
-/
set_option autoImplicit false
namespace PNP.Marton79BroadcastInnerOuterCore
open Finset
open scoped BigOperators
open PNP.HypergraphEntropy
open PNP.GelfandPinsker80NonCausalStateCore
/-! ## Section 1: 2-Receiver DM-BC, Marginal Invariance, and 4-Tier Degradation Hierarchy -/
section BroadcastHierarchy
/-- Pushforward invariance of `rvEntropy`: if `finDistMap P₁ f₁ = finDistMap P₂ f₂`, then any observable factoring
through `f₁` vs. `f₂` has identical Shannon entropy. -/
theorem rvEntropy_eq_of_finDistMap_eq {Ω₁ Ω₂ A B : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P₁ : FinDist Ω₁) (P₂ : FinDist Ω₂) (f₁ : Ω₁ → A) (f₂ : Ω₂ → A)
    (hmap : finDistMap P₁ f₁ = finDistMap P₂ f₂) (g : A → B) :
    rvEntropy P₁ (g ∘ f₁) = rvEntropy P₂ (g ∘ f₂) := by
  unfold rvEntropy; rw [← finDistMap_comp, ← finDistMap_comp, hmap]
/-- Pushforward invariance of `rvMutualInfo` for observables factoring through equal pushforwards. -/
theorem rvMutualInfo_eq_of_finDistMap_eq {Ω₁ Ω₂ A B C : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P₁ : FinDist Ω₁) (P₂ : FinDist Ω₂) (f₁ : Ω₁ → A) (f₂ : Ω₂ → A)
    (hmap : finDistMap P₁ f₁ = finDistMap P₂ f₂) (g₁ : A → B) (g₂ : A → C) :
    rvMutualInfo P₁ (g₁ ∘ f₁) (g₂ ∘ f₁) = rvMutualInfo P₂ (g₁ ∘ f₂) (g₂ ∘ f₂) := by
  unfold rvMutualInfo
  rw [rvEntropy_eq_of_finDistMap_eq P₁ P₂ f₁ f₂ hmap g₁, rvEntropy_eq_of_finDistMap_eq P₁ P₂ f₁ f₂ hmap g₂]
  have hpair : rvEntropy P₁ ((fun a => (g₁ a, g₂ a)) ∘ f₁) = rvEntropy P₂ ((fun a => (g₁ a, g₂ a)) ∘ f₂) :=
    rvEntropy_eq_of_finDistMap_eq P₁ P₂ f₁ f₂ hmap (fun a => (g₁ a, g₂ a))
  exact congrArg ((rvEntropy P₂ (g₁ ∘ f₂) + rvEntropy P₂ (g₂ ∘ f₂)) - ·) hpair
/-- Pushforward invariance of `rvCondMutualInfo` for observables factoring through equal pushforwards. -/
theorem rvCondMutualInfo_eq_of_finDistMap_eq {Ω₁ Ω₂ A B C D : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (P₁ : FinDist Ω₁) (P₂ : FinDist Ω₂) (f₁ : Ω₁ → A) (f₂ : Ω₂ → A)
    (hmap : finDistMap P₁ f₁ = finDistMap P₂ f₂) (g₁ : A → B) (g₂ : A → C) (g₃ : A → D) :
    rvCondMutualInfo P₁ (g₁ ∘ f₁) (g₂ ∘ f₁) (g₃ ∘ f₁) = rvCondMutualInfo P₂ (g₁ ∘ f₂) (g₂ ∘ f₂) (g₃ ∘ f₂) := by
  unfold rvCondMutualInfo
  have e1 := rvEntropy_eq_of_finDistMap_eq P₁ P₂ f₁ f₂ hmap (fun a => (g₁ a, g₃ a))
  have e2 := rvEntropy_eq_of_finDistMap_eq P₁ P₂ f₁ f₂ hmap (fun a => (g₂ a, g₃ a))
  have e3 := rvEntropy_eq_of_finDistMap_eq P₁ P₂ f₁ f₂ hmap g₃
  have e4 := rvEntropy_eq_of_finDistMap_eq P₁ P₂ f₁ f₂ hmap (fun a => (g₁ a, g₂ a, g₃ a))
  change rvEntropy P₁ ((fun a => (g₁ a, g₃ a)) ∘ f₁) + rvEntropy P₁ ((fun a => (g₂ a, g₃ a)) ∘ f₁) -
      rvEntropy P₁ (g₃ ∘ f₁) - rvEntropy P₁ ((fun a => (g₁ a, g₂ a, g₃ a)) ∘ f₁) = _
  rw [e1, e2, e3, e4]; rfl
/-- A 2-receiver discrete memoryless broadcast channel `W(y₁, y₂ | x)`. -/
structure DMBC (X Y₁ Y₂ : Type*) [Fintype Y₁] [Fintype Y₂] where
  channel : X → FinDist (Y₁ × Y₂)
/-- Receiver 1 marginal transition kernel `W₁(y₁ | x) = ∑_{y₂} W(y₁, y₂ | x)`. -/
def dmbcMarg1 {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁] (ch : DMBC X Y₁ Y₂) (x : X) : FinDist Y₁ :=
  finDistMap (ch.channel x) Prod.fst
/-- Receiver 2 marginal transition kernel `W₂(y₂ | x) = ∑_{y₁} W(y₁, y₂ | x)`. -/
def dmbcMarg2 {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₂] (ch : DMBC X Y₁ Y₂) (x : X) : FinDist Y₂ :=
  finDistMap (ch.channel x) Prod.snd
/-- Exact probability formula for `dmbcMarg1`. -/
lemma dmbcMarg1_prob {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁]
    (ch : DMBC X Y₁ Y₂) (x : X) (y₁ : Y₁) :
    (dmbcMarg1 ch x).prob y₁ = ∑ y₂ : Y₂, (ch.channel x).prob (y₁, y₂) := by
  simp only [dmbcMarg1, finDistMap_prob, Fintype.sum_prod_type]; rw [Finset.sum_eq_single y₁]
  · simp
  · intro y₁' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Exact probability formula for `dmbcMarg2`. -/
lemma dmbcMarg2_prob {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (ch : DMBC X Y₁ Y₂) (x : X) (y₂ : Y₂) :
    (dmbcMarg2 ch x).prob y₂ = ∑ y₁ : Y₁, (ch.channel x).prob (y₁, y₂) := by
  simp only [dmbcMarg2, finDistMap_prob, Fintype.sum_prod_type]; rw [Finset.sum_comm, Finset.sum_eq_single y₂]
  · simp
  · intro y₂' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Two broadcast channels have the same marginals if `W₁ = W₁'` and `W₂ = W₂'`. -/
def SameMarginals {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁] [DecidableEq Y₂]
    (ch₁ ch₂ : DMBC X Y₁ Y₂) : Prop :=
  dmbcMarg1 ch₁ = dmbcMarg1 ch₂ ∧ dmbcMarg2 ch₁ = dmbcMarg2 ch₂
/-- Joint distribution on `(A × X) × (Y₁ × Y₂)` induced by an auxiliary-input law `P_AX` and `ch`. -/
def auxBcJoint {A X Y₁ Y₂ : Type*} [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (ch : DMBC X Y₁ Y₂) (P_AX : FinDist (A × X)) : FinDist ((A × X) × (Y₁ × Y₂)) :=
  finDistBind P_AX (fun ax => ch.channel ax.2)
/-- Under `auxBcJoint ch P_AX`, `A - X - (Y₁, Y₂)` forms a Markov chain. -/
theorem auxBcJoint_markov {A X Y₁ Y₂ : Type*} [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq A] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    (ch : DMBC X Y₁ Y₂) (P_AX : FinDist (A × X)) :
    IsCondIndep (auxBcJoint ch P_AX) (fun ω => ω.1.1) (fun ω => ω.2) (fun ω => ω.1.2) := by
  intro a y x
  have h1 : (finDistMap (auxBcJoint ch P_AX) (fun ω => (ω.1.1, ω.2, ω.1.2))).prob (a, y, x) =
      P_AX.prob (a, x) * (ch.channel x).prob y := by
    rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y.1]
        · rw [Finset.sum_eq_single y.2]
          · simp [auxBcJoint]
          · intro y₂' _ hne
            have hc : ¬((a, (y.1, y₂'), x) = (a, y, x)) :=
              fun h => hne (congrArg Prod.snd (Prod.mk.inj (Prod.mk.inj h).2).1)
            simp [hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y₁' _ hne
          refine Finset.sum_eq_zero fun y₂' _ => ?_
          have hc : ¬((a, (y₁', y₂'), x) = (a, y, x)) :=
            fun h => hne (congrArg Prod.fst (Prod.mk.inj (Prod.mk.inj h).2).1)
          simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x' _ hne
        refine Finset.sum_eq_zero fun y₁' _ => Finset.sum_eq_zero fun y₂' _ => ?_
        have hc : ¬((a, (y₁', y₂'), x') = (a, y, x)) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a' _ hne
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y₁' _ => Finset.sum_eq_zero fun y₂' _ => ?_
      have hc : ¬((a', (y₁', y₂'), x') = (a, y, x)) := fun h => hne (Prod.mk.inj h).1; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : (finDistMap (auxBcJoint ch P_AX) (fun ω => (ω.1.1, ω.1.2))).prob (a, x) = P_AX.prob (a, x) := by
    rw [finDistMap_prob, Fintype.sum_prod_type]; rw [Finset.sum_eq_single (a, x)]
    · simp only [↓reduceIte, auxBcJoint, finDistBind_prob, ← Finset.mul_sum, (ch.channel x).sum_one, mul_one]
    · intro ax' _ hne
      refine Finset.sum_eq_zero fun y' _ => ?_
      rw [Prod.mk.eta]; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h3 : (finDistMap (auxBcJoint ch P_AX) (fun ω => (ω.2, ω.1.2))).prob (y, x) =
      (finDistMap P_AX Prod.snd).prob x * (ch.channel x).prob y := by
    rw [finDistMap_prob, finDistMap_prob, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ax _ => ?_
    by_cases hx : ax.2 = x
    · rw [Finset.sum_eq_single y]
      · simp [hx, auxBcJoint]
      · intro y' _ hne
        have hc : ¬((y', ax.2) = (y, x)) := fun h => hne (Prod.mk.inj h).1; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hx]
  have h4 : (finDistMap (auxBcJoint ch P_AX) (fun ω => ω.1.2)).prob x = (finDistMap P_AX Prod.snd).prob x := by
    rw [finDistMap_prob, finDistMap_prob, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ax _ => ?_
    by_cases hx : ax.2 = x
    · simp only [hx, ↓reduceIte, auxBcJoint, finDistBind_prob, ← Finset.mul_sum, (ch.channel x).sum_one, mul_one]
    · simp [hx]
  rw [h1, h2, h3, h4]; ring
/-- Receiver 1 marginal of `auxBcJoint ch P_AX` equals `finDistBind P_AX (dmbcMarg1 ch ∘ Prod.snd)`. -/
theorem auxBcJoint_marg1 {A X Y₁ Y₂ : Type*} [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq A] [DecidableEq X] [DecidableEq Y₁]
    (ch : DMBC X Y₁ Y₂) (P_AX : FinDist (A × X)) :
    finDistMap (auxBcJoint ch P_AX) (fun ω => (ω.1, ω.2.1)) = finDistBind P_AX (fun ax => dmbcMarg1 ch ax.2) := by
  apply finDist_eq_of_prob_eq; funext ⟨ax, y₁⟩; rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single ax]
  · simp only [Fintype.sum_prod_type, auxBcJoint, finDistBind_prob, dmbcMarg1_prob]; rw [Finset.sum_eq_single y₁]
    · simp [← Finset.mul_sum]
    · intro y₁' _ hne
      refine Finset.sum_eq_zero fun y₂ _ => ?_
      have hc : ¬((ax, y₁') = (ax, y₁)) := fun h => hne (Prod.mk.inj h).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro ax' _ hne
    refine Finset.sum_eq_zero fun y _ => ?_
    have hc : ¬((ax', y.1) = (ax, y₁)) := fun h => hne (Prod.mk.inj h).1; simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Receiver 2 marginal of `auxBcJoint ch P_AX` equals `finDistBind P_AX (dmbcMarg2 ch ∘ Prod.snd)`. -/
theorem auxBcJoint_marg2 {A X Y₁ Y₂ : Type*} [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq A] [DecidableEq X] [DecidableEq Y₂]
    (ch : DMBC X Y₁ Y₂) (P_AX : FinDist (A × X)) :
    finDistMap (auxBcJoint ch P_AX) (fun ω => (ω.1, ω.2.2)) = finDistBind P_AX (fun ax => dmbcMarg2 ch ax.2) := by
  apply finDist_eq_of_prob_eq; funext ⟨ax, y₂⟩; rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single ax]
  · simp only [Fintype.sum_prod_type, auxBcJoint, finDistBind_prob, dmbcMarg2_prob]
    rw [Finset.sum_comm, Finset.sum_eq_single y₂]
    · simp [← Finset.mul_sum]
    · intro y₂' _ hne
      refine Finset.sum_eq_zero fun y₁ _ => ?_
      have hc : ¬((ax, y₂') = (ax, y₂)) := fun h => hne (Prod.mk.inj h).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro ax' _ hne
    refine Finset.sum_eq_zero fun y _ => ?_
    have hc : ¬((ax', y.2) = (ax, y₂)) := fun h => hne (Prod.mk.inj h).1; simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Equivalence `(Fin n → Y₁ × Y₂) ≃ (Fin n → Y₁) × (Fin n → Y₂)`. -/
private def piProdEquiv (n : ℕ) (Y₁ Y₂ : Type*) : (Fin n → Y₁ × Y₂) ≃ (Fin n → Y₁) × (Fin n → Y₂) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv f := by funext i; simp
  right_inv p := by cases p; rfl
@[simp] private lemma piProdEquiv_symm_apply (n : ℕ) (Y₁ Y₂ : Type*) (p : (Fin n → Y₁) × (Fin n → Y₂)) (i : Fin n) :
    (piProdEquiv n Y₁ Y₂).symm p i = (p.1 i, p.2 i) := rfl
/-- General 3-message (`(M₀, M₁, M₂)`) blocklength-`n` broadcast code with common message `M₀` and private messages
`M₁, M₂`. -/
structure BC3BlockCode (X Y₁ Y₂ : Type*) (M₀ M₁ M₂ n : ℕ) where
  enc : Fin M₀ → Fin M₁ → Fin M₂ → Fin n → X
  dec1 : (Fin n → Y₁) → Fin M₀ × Fin M₁
  dec2 : (Fin n → Y₂) → Fin M₀ × Fin M₂
/-- Joint block distribution on `(Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)` under uniform independent messages
`(M₀, M₁, M₂)`. -/
noncomputable def bc3BlockJoint {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) :
    FinDist ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :=
  haveI : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  finDistBind (finDistProd (FinDist.uniform (Fin M₀))
      (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂))))
    (fun m => finDistPi (fun i => ch.channel (code.enc m.1 m.2.1 m.2.2 i)))
/-- Receiver 1 decoding error probability `P(dec₁(Y₁^n) ≠ (M₀, M₁))`. -/
noncomputable def bc3Err1 {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) : ℝ :=
  errorProb (bc3BlockJoint hM₀ hM₁ hM₂ ch code) (fun ω => (ω.1.1, ω.1.2.1)) (fun ω => code.dec1 (fun i => (ω.2 i).1))
/-- Receiver 2 decoding error probability `P(dec₂(Y₂^n) ≠ (M₀, M₂))`. -/
noncomputable def bc3Err2 {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) : ℝ :=
  errorProb (bc3BlockJoint hM₀ hM₁ hM₂ ch code) (fun ω => (ω.1.1, ω.1.2.2)) (fun ω => code.dec2 (fun i => (ω.2 i).2))
/-- Common-message error at Receiver 1 (`P((dec₁(Y₁^n)).1 ≠ M₀) ≤ bc3Err1`). -/
noncomputable def bc3Err01 {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) : ℝ :=
  errorProb (bc3BlockJoint hM₀ hM₁ hM₂ ch code) (fun ω => ω.1.1) (fun ω => (code.dec1 (fun i => (ω.2 i).1)).1)
/-- Common-message error at Receiver 2 (`P((dec₂(Y₂^n)).1 ≠ M₀) ≤ bc3Err2`). -/
noncomputable def bc3Err02 {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) : ℝ :=
  errorProb (bc3BlockJoint hM₀ hM₁ hM₂ ch code) (fun ω => ω.1.1) (fun ω => (code.dec2 (fun i => (ω.2 i).2)).1)
/-- Common-message error never exceeds full `(M₀, M_k)` decoding error at either receiver. -/
theorem bc3Err0_le {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) :
    bc3Err01 hM₀ hM₁ hM₂ ch code ≤ bc3Err1 hM₀ hM₁ hM₂ ch code ∧
    bc3Err02 hM₀ hM₁ hM₂ ch code ≤ bc3Err2 hM₀ hM₁ hM₂ ch code := by
  let P := bc3BlockJoint hM₀ hM₁ hM₂ ch code
  refine ⟨Finset.sum_le_sum fun ω _ => ?_, Finset.sum_le_sum fun ω _ => ?_⟩
  · by_cases h0 : ω.1.1 ≠ (code.dec1 (fun i => (ω.2 i).1)).1
    · have hpair : (ω.1.1, ω.1.2.1) ≠ code.dec1 (fun i => (ω.2 i).1) := fun heq => h0 (congrArg Prod.fst heq)
      simp [h0, hpair]
    · simp only [h0, ↓reduceIte]
      split_ifs; exact P.nonneg ω; exact le_rfl
  · by_cases h0 : ω.1.1 ≠ (code.dec2 (fun i => (ω.2 i).2)).1
    · have hpair : (ω.1.1, ω.1.2.2) ≠ code.dec2 (fun i => (ω.2 i).2) := fun heq => h0 (congrArg Prod.fst heq)
      simp [h0, hpair]
    · simp only [h0, ↓reduceIte]
      split_ifs; exact P.nonneg ω; exact le_rfl
/-- **Cover (1972) Same-Marginal Invariance (`bc3Error_eq_of_sameMarginals`):**
Receiver 1's `(M, Y₁^n)` block marginal and error probability depend ONLY on `dmbcMarg1 ch`, and Receiver 2's `(M,
Y₂^n)` block marginal and error probability depend ONLY on `dmbcMarg2 ch`. -/
theorem bc3Error_eq_of_sameMarginals {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {ch₁ ch₂ : DMBC X Y₁ Y₂} (hsm : SameMarginals ch₁ ch₂)
    (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) :
    bc3Err1 hM₀ hM₁ hM₂ ch₁ code = bc3Err1 hM₀ hM₁ hM₂ ch₂ code ∧
    bc3Err2 hM₀ hM₁ hM₂ ch₁ code = bc3Err2 hM₀ hM₁ hM₂ ch₂ code := by
  have : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  let PM := finDistProd (FinDist.uniform (Fin M₀)) (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂)))
  have herr1 : ∀ ch : DMBC X Y₁ Y₂, bc3Err1 hM₀ hM₁ hM₂ ch code = ∑ m : Fin M₀ × Fin M₁ × Fin M₂, PM.prob m *
        ∑ y₁ : Fin n → Y₁, if (m.1, m.2.1) ≠ code.dec1 y₁ then
          ∏ i : Fin n, (dmbcMarg1 ch (code.enc m.1 m.2.1 m.2.2 i)).prob (y₁ i) else 0 := by
    intro ch; simp only [bc3Err1, errorProb, bc3BlockJoint]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← (piProdEquiv n Y₁ Y₂).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    by_cases hdec : (m.1, m.2.1) ≠ code.dec1 y₁
    · trans (∑ y₂ : Fin n → Y₂, PM.prob m * ∏ i : Fin n, (ch.channel (code.enc m.1 m.2.1 m.2.2 i)).prob (y₁ i, y₂ i))
      · refine Finset.sum_congr rfl fun y₂ _ => ?_
        change (if (m.1, m.2.1) ≠ code.dec1 y₁ then
            PM.prob m * ∏ i : Fin n, (ch.channel (code.enc m.1 m.2.1 m.2.2 i)).prob (y₁ i, y₂ i) else 0) = _
        simp [hdec]
      · have hrhs : (if (m.1, m.2.1) ≠ code.dec1 y₁ then
            ∏ i : Fin n, (dmbcMarg1 ch (code.enc m.1 m.2.1 m.2.2 i)).prob (y₁ i) else 0) =
            ∏ i : Fin n, (dmbcMarg1 ch (code.enc m.1 m.2.1 m.2.2 i)).prob (y₁ i) := by simp [hdec]
        rw [hrhs, ← Finset.mul_sum]; congr 1; rw [← Fintype.prod_sum (fun (i : Fin n) (yj : Y₂) =>
          (ch.channel (code.enc m.1 m.2.1 m.2.2 i)).prob (y₁ i, yj))]
        exact Finset.prod_congr rfl fun i _ => (dmbcMarg1_prob ch (code.enc m.1 m.2.1 m.2.2 i) (y₁ i)).symm
    · simp only [hdec, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun y₂ _ => ?_
      change (if (m.1, m.2.1) ≠ code.dec1 y₁ then _ else 0) = 0; simp [hdec]
  have herr2 : ∀ ch : DMBC X Y₁ Y₂, bc3Err2 hM₀ hM₁ hM₂ ch code = ∑ m : Fin M₀ × Fin M₁ × Fin M₂, PM.prob m *
        ∑ y₂ : Fin n → Y₂, if (m.1, m.2.2) ≠ code.dec2 y₂ then
          ∏ i : Fin n, (dmbcMarg2 ch (code.enc m.1 m.2.1 m.2.2 i)).prob (y₂ i) else 0 := by
    intro ch; simp only [bc3Err2, errorProb, bc3BlockJoint]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← (piProdEquiv n Y₁ Y₂).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    by_cases hdec : (m.1, m.2.2) ≠ code.dec2 y₂
    · trans (∑ y₁ : Fin n → Y₁, PM.prob m * ∏ i : Fin n, (ch.channel (code.enc m.1 m.2.1 m.2.2 i)).prob (y₁ i, y₂ i))
      · refine Finset.sum_congr rfl fun y₁ _ => ?_
        change (if (m.1, m.2.2) ≠ code.dec2 y₂ then
            PM.prob m * ∏ i : Fin n, (ch.channel (code.enc m.1 m.2.1 m.2.2 i)).prob (y₁ i, y₂ i) else 0) = _
        simp [hdec]
      · have hrhs : (if (m.1, m.2.2) ≠ code.dec2 y₂ then
            ∏ i : Fin n, (dmbcMarg2 ch (code.enc m.1 m.2.1 m.2.2 i)).prob (y₂ i) else 0) =
            ∏ i : Fin n, (dmbcMarg2 ch (code.enc m.1 m.2.1 m.2.2 i)).prob (y₂ i) := by simp [hdec]
        rw [hrhs, ← Finset.mul_sum]; congr 1; rw [← Fintype.prod_sum (fun (i : Fin n) (yj : Y₁) =>
          (ch.channel (code.enc m.1 m.2.1 m.2.2 i)).prob (yj, y₂ i))]
        exact Finset.prod_congr rfl fun i _ => (dmbcMarg2_prob ch (code.enc m.1 m.2.1 m.2.2 i) (y₂ i)).symm
    · simp only [hdec, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun y₁ _ => ?_
      change (if (m.1, m.2.2) ≠ code.dec2 y₂ then _ else 0) = 0; simp [hdec]
  rw [herr1 ch₁, herr1 ch₂, herr2 ch₁, herr2 ch₂, hsm.1, hsm.2]; exact ⟨rfl, rfl⟩
/-- Private-message 2-receiver broadcast block code (`(M₁, M₂)` with no common message). -/
structure BCBlockCode (X Y₁ Y₂ : Type*) (M₁ M₂ n : ℕ) where
  enc : Fin M₁ → Fin M₂ → Fin n → X
  dec1 : (Fin n → Y₁) → Fin M₁
  dec2 : (Fin n → Y₂) → Fin M₂
/-- Canonical embedding of a private-message `BCBlockCode` into `BC3BlockCode` with `M₀ = 1`. -/
def BCBlockCode.toBC3 {X Y₁ Y₂ : Type*} {M₁ M₂ n : ℕ}
    (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) : BC3BlockCode X Y₁ Y₂ 1 M₁ M₂ n where
  enc _ m₁ m₂ i := code.enc m₁ m₂ i
  dec1 y₁ := (⟨0, Nat.zero_lt_one⟩, code.dec1 y₁)
  dec2 y₂ := (⟨0, Nat.zero_lt_one⟩, code.dec2 y₂)
/-- Receiver 1 decoding error probability for a private-message `BCBlockCode`. -/
noncomputable def bcErr1 {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) : ℝ :=
  bc3Err1 le_rfl hM₁ hM₂ ch code.toBC3
/-- Receiver 2 decoding error probability for a private-message `BCBlockCode`. -/
noncomputable def bcErr2 {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) : ℝ :=
  bc3Err2 le_rfl hM₁ hM₂ ch code.toBC3
/-- Same-marginal error invariance for private-message `BCBlockCode`s. -/
theorem bcError_eq_of_sameMarginals {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {ch₁ ch₂ : DMBC X Y₁ Y₂} (hsm : SameMarginals ch₁ ch₂)
    (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) :
    bcErr1 hM₁ hM₂ ch₁ code = bcErr1 hM₁ hM₂ ch₂ code ∧
    bcErr2 hM₁ hM₂ ch₁ code = bcErr2 hM₁ hM₂ ch₂ code :=
  bc3Error_eq_of_sameMarginals le_rfl hM₁ hM₂ hsm code.toBC3
/-- **Tier 1 — Physically Degraded DM-BC (`IsPhysDegraded`):**
`X - Y₁ - Y₂`, i.e., `W(y₁, y₂ | x) = W₁(y₁ | x) · D(y₂ | y₁)` for some transition kernel `D`. -/
def IsPhysDegraded {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁] (ch : DMBC X Y₁ Y₂) : Prop :=
  ∃ D : Y₁ → FinDist Y₂, ∀ (x : X) (y₁ : Y₁) (y₂ : Y₂),
    (ch.channel x).prob (y₁, y₂) = (dmbcMarg1 ch x).prob y₁ * (D y₁).prob y₂
/-- **Tier 2 — Stochastically Degraded DM-BC (`IsStochDegraded`, Cover 1972):**
`W₂(y₂ | x) = ∑_{y₁} W₁(y₁ | x) · D(y₂ | y₁)` for some transition kernel `D`. -/
def IsStochDegraded {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁] [DecidableEq Y₂]
    (ch : DMBC X Y₁ Y₂) : Prop :=
  ∃ D : Y₁ → FinDist Y₂, ∀ (x : X) (y₂ : Y₂),
    (dmbcMarg2 ch x).prob y₂ = ∑ y₁ : Y₁, (dmbcMarg1 ch x).prob y₁ * (D y₁).prob y₂
/-- **Tier 3 — Less-Noisy DM-BC (`IsLessNoisy`, Körner–Marton 1977):**
`I(U; Y₂) ≤ I(U; Y₁)` for every finite auxiliary alphabet `Fin K` and joint input `P_UX`. -/
def IsLessNoisy {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] (ch : DMBC X Y₁ Y₂) : Prop :=
  ∀ (K : ℕ) (P_UX : FinDist (Fin K × X)), rvMutualInfo (auxBcJoint ch P_UX) (fun ω => ω.1.1) (fun ω => ω.2.2) ≤
      rvMutualInfo (auxBcJoint ch P_UX) (fun ω => ω.1.1) (fun ω => ω.2.1)
/-- Lift `IsLessNoisy` from `Fin K` to any finite auxiliary type `U`. -/
theorem IsLessNoisy.apply_fintype {U X Y₁ Y₂ : Type*} [Fintype U] [DecidableEq U]
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {ch : DMBC X Y₁ Y₂} (hln : IsLessNoisy ch) (P_UX : FinDist (U × X)) :
    rvMutualInfo (auxBcJoint ch P_UX) (fun ω => ω.1.1) (fun ω => ω.2.2) ≤
      rvMutualInfo (auxBcJoint ch P_UX) (fun ω => ω.1.1) (fun ω => ω.2.1) := by
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let P_KX : FinDist (Fin (Fintype.card U) × X) := finDistMap P_UX (fun ux => (e ux.1, ux.2))
  have hprob : ∀ (k : Fin (Fintype.card U)) (x : X), P_KX.prob (k, x) = P_UX.prob (e.symm k, x) := by
    intro k x; rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single (e.symm k)]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u _ hne
      refine Finset.sum_eq_zero fun x' _ => ?_
      have hc : ¬((e u, x') = (k, x)) := fun h => hne (e.symm_apply_eq.mpr (Prod.mk.inj h).1.symm).symm; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmap : finDistMap (auxBcJoint ch P_UX) (fun ω => ((e ω.1.1, ω.1.2), ω.2)) = auxBcJoint ch P_KX := by
    apply finDist_eq_of_prob_eq; funext ⟨⟨k, x⟩, y⟩; rw [finDistMap_prob, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single (e.symm k)]
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y.1]
        · rw [Finset.sum_eq_single y.2]
          · simp [auxBcJoint, hprob]
          · intro y₂' _ hne
            have hc : ¬((y.1, y₂') = y) := fun h => hne (congrArg Prod.snd h); simp [hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y₁' _ hne
          refine Finset.sum_eq_zero fun y₂' _ => ?_
          have hc : ¬((y₁', y₂') = y) := fun h => hne (congrArg Prod.fst h); simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x' _ hne
        refine Finset.sum_eq_zero fun y₁' _ => Finset.sum_eq_zero fun y₂' _ => ?_
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u _ hne
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y₁' _ => Finset.sum_eq_zero fun y₂' _ => ?_
      have hc : ¬(e u = k) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h1 := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_UX) (auxBcJoint ch P_KX)
    (fun ω => ((e ω.1.1, ω.1.2), ω.2)) id (by simpa [finDistMap_id] using hmap)
    (fun t => t.1.1) (fun t => t.2.1)
  have h2 := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_UX) (auxBcJoint ch P_KX)
    (fun ω => ((e ω.1.1, ω.1.2), ω.2)) id (by simpa [finDistMap_id] using hmap)
    (fun t => t.1.1) (fun t => t.2.2)
  have he1 : rvMutualInfo (auxBcJoint ch P_UX) (fun ω => ω.1.1) (fun ω => ω.2.1) =
      rvMutualInfo (auxBcJoint ch P_UX) (fun ω => e ω.1.1) (fun ω => ω.2.1) := by
    unfold rvMutualInfo
    have ha := rvEntropy_eq_of_same_fibers (auxBcJoint ch P_UX)
      (fun ω => ω.1.1) (fun ω => e ω.1.1) (fun _ _ => e.injective.eq_iff.symm)
    have hb := rvEntropy_eq_of_same_fibers (auxBcJoint ch P_UX) (fun ω => (ω.1.1, ω.2.1)) (fun ω => (e ω.1.1, ω.2.1))
      (fun _ _ => by simp [e.injective.eq_iff])
    linarith
  have he2 : rvMutualInfo (auxBcJoint ch P_UX) (fun ω => ω.1.1) (fun ω => ω.2.2) =
      rvMutualInfo (auxBcJoint ch P_UX) (fun ω => e ω.1.1) (fun ω => ω.2.2) := by
    unfold rvMutualInfo
    have ha := rvEntropy_eq_of_same_fibers (auxBcJoint ch P_UX)
      (fun ω => ω.1.1) (fun ω => e ω.1.1) (fun _ _ => e.injective.eq_iff.symm)
    have hb := rvEntropy_eq_of_same_fibers (auxBcJoint ch P_UX) (fun ω => (ω.1.1, ω.2.2)) (fun ω => (e ω.1.1, ω.2.2))
      (fun _ _ => by simp [e.injective.eq_iff])
    linarith
  rw [he2, he1]
  change rvMutualInfo (auxBcJoint ch P_UX) ((fun t : (Fin (Fintype.card U) × X) × (Y₁ × Y₂) => t.1.1) ∘
        (fun ω => ((e ω.1.1, ω.1.2), ω.2)))
      ((fun t : (Fin (Fintype.card U) × X) × (Y₁ × Y₂) => t.2.2) ∘ (fun ω => ((e ω.1.1, ω.1.2), ω.2))) ≤
    rvMutualInfo (auxBcJoint ch P_UX) ((fun t : (Fin (Fintype.card U) × X) × (Y₁ × Y₂) => t.1.1) ∘
        (fun ω => ((e ω.1.1, ω.1.2), ω.2)))
      ((fun t : (Fin (Fintype.card U) × X) × (Y₁ × Y₂) => t.2.1) ∘ (fun ω => ((e ω.1.1, ω.1.2), ω.2)))
  rw [h2, h1]; exact hln (Fintype.card U) P_KX
/-- **Tier 4 — More-Capable DM-BC (`IsMoreCapable`, Körner–Marton 1977 / El Gamal 1979):**
`I(X; Y₂) ≤ I(X; Y₁)` for every input distribution `P_X : FinDist X`. -/
def IsMoreCapable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] (ch : DMBC X Y₁ Y₂) : Prop :=
  ∀ P_X : FinDist X, rvMutualInfo (finDistBind P_X ch.channel) Prod.fst (fun ω => ω.2.2) ≤
      rvMutualInfo (finDistBind P_X ch.channel) Prod.fst (fun ω => ω.2.1)
/-- Stochastic degradation is equivalent to having the same marginals as a physically degraded DM-BC. -/
theorem isStochDegraded_iff_exists_physDegraded {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    [DecidableEq Y₁] [DecidableEq Y₂] (ch : DMBC X Y₁ Y₂) :
    IsStochDegraded ch ↔ ∃ ch' : DMBC X Y₁ Y₂, SameMarginals ch ch' ∧ IsPhysDegraded ch' := by
  constructor
  · rintro ⟨D, hD⟩
    let ch' : DMBC X Y₁ Y₂ := ⟨fun x => finDistBind (dmbcMarg1 ch x) D⟩
    have hm1 : dmbcMarg1 ch = dmbcMarg1 ch' := by
      funext x; apply finDist_eq_of_prob_eq; funext y₁; rw [dmbcMarg1_prob ch' x y₁]
      simp [ch', ← Finset.mul_sum, (D y₁).sum_one]
    have hm2 : dmbcMarg2 ch = dmbcMarg2 ch' := by
      funext x; apply finDist_eq_of_prob_eq; funext y₂; rw [dmbcMarg2_prob ch' x y₂, hD x y₂]; rfl
    refine ⟨ch', ⟨hm1, hm2⟩, D, fun x y₁ y₂ => ?_⟩
    rw [← hm1]; rfl
  · rintro ⟨ch', ⟨hm1, hm2⟩, D, hD⟩
    refine ⟨D, fun x y₂ => ?_⟩
    rw [congrFun hm2 x, congrFun hm1 x, dmbcMarg2_prob ch' x y₂]; exact Finset.sum_congr rfl fun y₁ _ => hD x y₁ y₂
private theorem physDegraded_fn_markov {A B X Y₁ Y₂ : Type*} [Fintype A] [Fintype B] [Fintype X]
    [Fintype Y₁] [Fintype Y₂] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {ch : DMBC X Y₁ Y₂} (hpd : IsPhysDegraded ch) (P_AX : FinDist (A × X)) (f : A × X → B) :
    IsCondIndep (auxBcJoint ch P_AX) (fun ω => f ω.1) (fun ω => ω.2.2) (fun ω => ω.2.1) := by
  rcases hpd with ⟨D, hD⟩
  intro b y₂ y₁
  let Q := auxBcJoint ch P_AX
  have h_ay2y1 : (finDistMap Q (fun ω => (f ω.1, ω.2.2, ω.2.1))).prob (b, y₂, y₁) =
      (finDistMap Q (fun ω => (f ω.1, ω.2.1))).prob (b, y₁) * (D y₁).prob y₂ := by
    rw [finDistMap_prob, finDistMap_prob, Fintype.sum_prod_type (α₁ := A × X) (α₂ := Y₁ × Y₂),
      Fintype.sum_prod_type (α₁ := A × X) (α₂ := Y₁ × Y₂), Finset.sum_mul]
    refine Finset.sum_congr rfl fun ax _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Y₁) (α₂ := Y₂), Fintype.sum_prod_type (α₁ := Y₁) (α₂ := Y₂)]
    by_cases ha : f ax = b
    · rw [Finset.sum_eq_single y₁, Finset.sum_eq_single y₁]
      · rw [Finset.sum_eq_single y₂]
        · simp only [ha, ↓reduceIte, Q, auxBcJoint, finDistBind_prob]
          rw [← Finset.mul_sum, ← dmbcMarg1_prob, hD ax.2 y₁ y₂, mul_assoc]
        · intro y₂' _ hne
          have hc : ¬((f ax, y₂', y₁) = (b, y₂, y₁)) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1; simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro y₁' _ hne; exact Finset.sum_eq_zero fun y₂' _ => by
          have hc : ¬((f ax, y₁') = (b, y₁)) := fun h => hne (Prod.mk.inj h).2; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro y₁' _ hne; exact Finset.sum_eq_zero fun y₂' _ => by
          have hc : ¬((f ax, y₂', y₁') = (b, y₂, y₁)) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [ha]
  have h_y2y1 : (finDistMap Q (fun ω => (ω.2.2, ω.2.1))).prob (y₂, y₁) =
      (finDistMap Q (fun ω => ω.2.1)).prob y₁ * (D y₁).prob y₂ := by
    rw [finDistMap_prob, finDistMap_prob, Fintype.sum_prod_type (α₁ := A × X) (α₂ := Y₁ × Y₂),
      Fintype.sum_prod_type (α₁ := A × X) (α₂ := Y₁ × Y₂), Finset.sum_mul]
    refine Finset.sum_congr rfl fun ax _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Y₁) (α₂ := Y₂), Fintype.sum_prod_type (α₁ := Y₁) (α₂ := Y₂),
      Finset.sum_eq_single y₁, Finset.sum_eq_single y₁]
    · rw [Finset.sum_eq_single y₂]
      · simp only [↓reduceIte, Q, auxBcJoint, finDistBind_prob]
        rw [← Finset.mul_sum, ← dmbcMarg1_prob, hD ax.2 y₁ y₂, mul_assoc]
      · intro y₂' _ hne; have hc : ¬((y₂', y₁) = (y₂, y₁)) := fun h => hne (Prod.mk.inj h).1; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y₁' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y₁' _ hne; exact Finset.sum_eq_zero fun y₂' _ => by
        have hc : ¬((y₂', y₁') = (y₂, y₁)) := fun h => hne (Prod.mk.inj h).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h_ay2y1, h_y2y1]; ring
/-- On a physically degraded DM-BC, `(U, X) - Y₁ - Y₂` and `U - Y₁ - Y₂` are Markov chains. -/
theorem physDegraded_aux_markov {A X Y₁ Y₂ : Type*} [Fintype A] [Fintype X]
    [Fintype Y₁] [Fintype Y₂] [DecidableEq A] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {ch : DMBC X Y₁ Y₂} (hpd : IsPhysDegraded ch) (P_AX : FinDist (A × X)) :
    IsCondIndep (auxBcJoint ch P_AX) (fun ω => ω.1.1) (fun ω => ω.2.2) (fun ω => ω.2.1) :=
  physDegraded_fn_markov hpd P_AX Prod.fst
/-- **Cover (1972) / Körner–Marton (1977) / El Gamal (1979) 4-Tier Broadcast Degradation Hierarchy
(`dmbc_degradation_hierarchy`):** `IsPhysDegraded ch → IsStochDegraded ch → IsLessNoisy ch → IsMoreCapable ch`. -/
theorem dmbc_degradation_hierarchy {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] (ch : DMBC X Y₁ Y₂) :
    (IsPhysDegraded ch → IsStochDegraded ch) ∧
    (IsStochDegraded ch → IsLessNoisy ch) ∧
    (IsLessNoisy ch → IsMoreCapable ch) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hpd; exact (isStochDegraded_iff_exists_physDegraded ch).mpr ⟨ch, ⟨rfl, rfl⟩, hpd⟩
  · intro hsd K P_UX
    obtain ⟨ch', ⟨hm1, hm2⟩, hpd'⟩ := (isStochDegraded_iff_exists_physDegraded ch).mp hsd
    have hdpi := data_processing_ineq (auxBcJoint ch' P_UX)
      (fun ω => ω.1.1) (fun ω => ω.2.1) (fun ω => ω.2.2) (physDegraded_aux_markov hpd' P_UX)
    have hmap1 : finDistMap (auxBcJoint ch P_UX) (fun ω => (ω.1, ω.2.1)) =
        finDistMap (auxBcJoint ch' P_UX) (fun ω => (ω.1, ω.2.1)) := by
      rw [auxBcJoint_marg1, auxBcJoint_marg1, hm1]
    have hmap2 : finDistMap (auxBcJoint ch P_UX) (fun ω => (ω.1, ω.2.2)) =
        finDistMap (auxBcJoint ch' P_UX) (fun ω => (ω.1, ω.2.2)) := by
      rw [auxBcJoint_marg2, auxBcJoint_marg2, hm2]
    have heq1 := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_UX) (auxBcJoint ch' P_UX)
      (fun ω => (ω.1, ω.2.1)) (fun ω => (ω.1, ω.2.1)) hmap1 (fun t => t.1.1) (fun t => t.2)
    have heq2 := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_UX) (auxBcJoint ch' P_UX)
      (fun ω => (ω.1, ω.2.2)) (fun ω => (ω.1, ω.2.2)) hmap2 (fun t => t.1.1) (fun t => t.2)
    exact (heq2.trans_le hdpi).trans_eq heq1.symm
  · intro hln P_X
    let P_XX : FinDist (X × X) := finDistMap P_X (fun x => (x, x))
    have hln_xx := hln.apply_fintype P_XX
    have hmap : finDistMap (auxBcJoint ch P_XX) (fun ω => (ω.1.1, ω.2)) = finDistBind P_X ch.channel := by
      apply finDist_eq_of_prob_eq; funext ⟨x, y⟩; rw [finDistMap_prob, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single x]
      · have hdiag : ∀ x' : X, P_XX.prob (x, x') = if x' = x then P_X.prob x else 0 := by
          intro x'; rw [finDistMap_prob]
          by_cases hxx : x = x'
          · subst hxx
            rw [Finset.sum_eq_single x]
            · simp
            · intro z _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · have hxx' : x' ≠ x := Ne.symm hxx
            refine (Finset.sum_eq_zero fun z _ => ?_).trans (by simp [hxx'])
            have hc : ¬((z, z) = (x, x')) := fun h => hxx ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2); simp [hc]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y.1]
          · rw [Finset.sum_eq_single y.2]
            · simp [auxBcJoint, hdiag]
            · intro y₂' _ hne
              have hc : ¬((y.1, y₂') = y) := fun h => hne (congrArg Prod.snd h); simp [hc]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y₁' _ hne
            refine Finset.sum_eq_zero fun y₂' _ => ?_
            have hc : ¬((y₁', y₂') = y) := fun h => hne (congrArg Prod.fst h); simp [hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x' _ hne
          refine Finset.sum_eq_zero fun y₁' _ => Finset.sum_eq_zero fun y₂' _ => ?_
          simp [auxBcJoint, hdiag x', hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x₀ _ hne
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y₁' _ => Finset.sum_eq_zero fun y₂' _ => ?_
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have heq1 := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_XX) (finDistBind P_X ch.channel)
      (fun ω => (ω.1.1, ω.2)) id (by simpa [finDistMap_id] using hmap)
      Prod.fst (fun t => t.2.1)
    have heq2 := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_XX) (finDistBind P_X ch.channel)
      (fun ω => (ω.1.1, ω.2)) id (by simpa [finDistMap_id] using hmap)
      Prod.fst (fun t => t.2.2)
    exact (heq2.symm.trans_le hln_xx).trans_eq heq1
end BroadcastHierarchy
/-! ## Section 2: Multi-Letter Broadcast Converses (Degraded, Körner–Marton, El Gamal, & Nair–El Gamal UVW) -/
section MultiLetterConverses
/-- Fano error allowance `fanoAllowance M pe = h₂(pe) + pe * log₂(M - 1)`. -/
noncomputable def fanoAllowance (M : ℕ) (pe : ℝ) : ℝ := binaryEntropy pe + pe * Real.logb 2 ((M : ℝ) - 1)
/-- First-coordinate marginal of `finDistProd`. -/
theorem finDistMap_prod_fst {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] (PA : FinDist A) (PB : FinDist B) :
    finDistMap (finDistProd PA PB) Prod.fst = PA := by
  apply finDist_eq_of_prob_eq; funext a; rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [← Finset.mul_sum, PB.sum_one]
  · intro a' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Second-coordinate marginal of `finDistProd`. -/
theorem finDistMap_prod_snd {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (PA : FinDist A) (PB : FinDist B) :
    finDistMap (finDistProd PA PB) Prod.snd = PB := by
  apply finDist_eq_of_prob_eq; funext b
  rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
  · simp [← Finset.sum_mul, PA.sum_one]
  · intro b' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Input marginal of `finDistBind`. -/
theorem finDistMap_bind_fst {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (P : FinDist A) (W : A → FinDist B) :
    finDistMap (finDistBind P W) Prod.fst = P := by
  apply finDist_eq_of_prob_eq; funext a; rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [← Finset.mul_sum, (W a).sum_one]
  · intro a' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Additivity of Shannon entropy on product distributions: `H(PA × PB) = H(PA) + H(PB)`. -/
theorem shannonEntropy_prod {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (PA : FinDist A) (PB : FinDist B) :
    shannonEntropy (finDistProd PA PB) = shannonEntropy PA + shannonEntropy PB := by
  have hind : IsIndep (finDistProd PA PB) Prod.fst Prod.snd := by
    intro a b
    rw [show (fun ω : A × B => (ω.1, ω.2)) = id from rfl, finDistMap_id, finDistMap_prod_fst, finDistMap_prod_snd]
    rfl
  have h0 : rvMutualInfo (finDistProd PA PB) Prod.fst Prod.snd = 0 := (rvMutualInfo_eq_zero_iff _ _ _).mpr hind
  unfold rvMutualInfo rvEntropy at h0
  rw [show (fun ω : A × B => (ω.1, ω.2)) = id from rfl, finDistMap_id, finDistMap_prod_fst, finDistMap_prod_snd] at h0
  linarith
/-- Fano decoder bound valid for all positive alphabet cardinalities `1 ≤ |A|` (handling `|A| = 1` without requiring
`2 ≤ |A|`). -/
theorem fano_bound_of_pos_card {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (hcard : 1 ≤ Fintype.card A)
    (P : FinDist Ω) (M : Ω → A) (Y : Ω → B) (dec : B → A) :
    rvCondEntropy P M Y ≤ fanoAllowance (Fintype.card A) (errorProb P M (dec ∘ Y)) := by
  by_cases h2 : 2 ≤ Fintype.card A
  · exact fano_inequality_of_decoder h2 P M Y dec
  · have h1 : Fintype.card A = 1 := by omega
    have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have herr : errorProb P M (dec ∘ Y) = 0 := by
      unfold errorProb
      refine Finset.sum_eq_zero fun ω _ => ?_
      have heq : M ω = (dec ∘ Y) ω := Subsingleton.elim _ _; simp [heq]
    have hH : rvCondEntropy P M Y ≤ 0 := by
      calc rvCondEntropy P M Y ≤ rvEntropy P M := rvCondEntropy_le_entropy P M Y
        _ ≤ Real.logb 2 (Fintype.card A) := rvEntropy_le_logb_card P M
        _ = 0 := by rw [h1]; simp
    have hfa : fanoAllowance (Fintype.card A) (errorProb P M (dec ∘ Y)) = 0 := by
      rw [herr, h1]; simp [fanoAllowance, binaryEntropy]
    linarith
/-- Uniform-time-sharing conditional mutual information identity with an extra per-coordinate conditioning variable
`C_i`: `I(A_Q; B_Q | Q, C_Q) = (1/n) ∑_i I(A_i; B_i | C_i)`. -/
theorem rvCondMutualInfo_uniform_index_cond {n : ℕ} [Nonempty (Fin n)] {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinDist Ω) (A : Fin n → Ω → α) (B : Fin n → Ω → β) (C : Fin n → Ω → γ) :
    rvCondMutualInfo (finDistProd (FinDist.uniform (Fin n)) P)
      (fun qω => A qω.1 qω.2) (fun qω => B qω.1 qω.2) (fun qω => (qω.1, C qω.1 qω.2)) =
    ((n : ℝ)⁻¹) * ∑ i : Fin n, rvCondMutualInfo P (A i) (B i) (C i) := by
  let Pt := finDistProd (FinDist.uniform (Fin n)) P
  have eAC : rvEntropy Pt (fun qω => (A qω.1 qω.2, (qω.1, C qω.1 qω.2))) =
      rvEntropy Pt (fun qω => ((A qω.1 qω.2, C qω.1 qω.2), qω.1)) :=
    rvEntropy_eq_of_same_fibers Pt _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have eBC : rvEntropy Pt (fun qω => (B qω.1 qω.2, (qω.1, C qω.1 qω.2))) =
      rvEntropy Pt (fun qω => ((B qω.1 qω.2, C qω.1 qω.2), qω.1)) :=
    rvEntropy_eq_of_same_fibers Pt _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have eC : rvEntropy Pt (fun qω => (qω.1, C qω.1 qω.2)) = rvEntropy Pt (fun qω => (C qω.1 qω.2, qω.1)) :=
    rvEntropy_eq_of_same_fibers Pt _ _ fun _ _ => by simp [and_comm]
  have eABC : rvEntropy Pt (fun qω => (A qω.1 qω.2, B qω.1 qω.2, (qω.1, C qω.1 qω.2))) =
      rvEntropy Pt (fun qω => ((A qω.1 qω.2, B qω.1 qω.2, C qω.1 qω.2), qω.1)) :=
    rvEntropy_eq_of_same_fibers Pt _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have h1 := rvCondEntropy_uniform_index P (fun i ω => (A i ω, C i ω))
  have h2 := rvCondEntropy_uniform_index P (fun i ω => (B i ω, C i ω))
  have h3 := rvCondEntropy_uniform_index P C
  have h4 := rvCondEntropy_uniform_index P (fun i ω => (A i ω, B i ω, C i ω)); unfold rvCondEntropy at h1 h2 h3 h4
  change _ - _ = _ at h1 h2 h3 h4; unfold rvCondMutualInfo; rw [eAC, eBC, eC, eABC]
  have hrhs : (∑ i : Fin n, (rvEntropy P (fun ω => (A i ω, C i ω)) +
      rvEntropy P (fun ω => (B i ω, C i ω)) - rvEntropy P (C i) -
      rvEntropy P (fun ω => (A i ω, B i ω, C i ω)))) =
      (∑ i : Fin n, rvEntropy P (fun ω => (A i ω, C i ω))) +
      (∑ i : Fin n, rvEntropy P (fun ω => (B i ω, C i ω))) -
      (∑ i : Fin n, rvEntropy P (C i)) -
      (∑ i : Fin n, rvEntropy P (fun ω => (A i ω, B i ω, C i ω))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hrhs]; linarith
/-- Coordinate split equivalence `Fin n → α ≃ α × ({j : Fin n // j ≠ i} → α)`. -/
private def splitCoordBC {n : ℕ} (i : Fin n) (α : Type*) : (Fin n → α) ≃ α × ({j : Fin n // j ≠ i} → α) where
  toFun f := (f i, fun j => f j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv := by
    rintro ⟨a, g⟩; apply Prod.ext
    · simp
    · funext j; simp [j.2]
/-- Single-coordinate factorization for `bc3BlockJoint`: any observable `Ai` of `(M, Y_{≠ i})` forms `auxBcJoint ch`
together with `X_i` and `(Y_{1,i}, Y_{2,i})`. -/
theorem bc3_coord_eq_auxBcJoint {A X Y₁ Y₂ : Type*} [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq A] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) (i : Fin n)
    (Ai : ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → A)
    (hindep : ∀ (m : Fin M₀ × Fin M₁ × Fin M₂) (y y' : Fin n → Y₁ × Y₂),
      (∀ j : Fin n, j ≠ i → y j = y' j) → Ai (m, y) = Ai (m, y')) :
    let P := bc3BlockJoint hM₀ hM₁ hM₂ ch code
    let Xi : ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → X := fun ω => code.enc ω.1.1 ω.1.2.1 ω.1.2.2 i
    finDistMap P (fun ω => ((Ai ω, Xi ω), ω.2 i)) = auxBcJoint ch (finDistMap P (fun ω => (Ai ω, Xi ω))) := by
  intro P Xi
  have : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  have hYne : Nonempty (Y₁ × Y₂) := by
    have h1 : (Finset.univ : Finset (Y₁ × Y₂)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsum := (ch.channel (code.enc ⟨0, hM₀⟩ ⟨0, hM₁⟩ ⟨0, hM₂⟩ i)).sum_one
      rw [hemp, Finset.sum_empty] at hsum; norm_num at hsum
    exact ⟨h1.choose⟩
  let y₀ : Y₁ × Y₂ := Classical.choice hYne
  let Arest : (Fin M₀ × Fin M₁ × Fin M₂) → ({j : Fin n // j ≠ i} → Y₁ × Y₂) → A :=
    fun m g => Ai (m, (splitCoordBC i (Y₁ × Y₂)).symm (y₀, g))
  have hAi_eq : ∀ (m : Fin M₀ × Fin M₁ × Fin M₂) (yi : Y₁ × Y₂) (g : {j : Fin n // j ≠ i} → Y₁ × Y₂),
      Ai (m, (splitCoordBC i (Y₁ × Y₂)).symm (yi, g)) = Arest m g := by
    intro m yi g; apply hindep; intro j hj; simp [splitCoordBC, hj]
  have hprod_split : ∀ (m : Fin M₀ × Fin M₁ × Fin M₂) (yi : Y₁ × Y₂) (g : {j : Fin n // j ≠ i} → Y₁ × Y₂),
      (∏ j : Fin n, (ch.channel (code.enc m.1 m.2.1 m.2.2 j)).prob ((splitCoordBC i (Y₁ × Y₂)).symm (yi, g) j)) =
      (ch.channel (code.enc m.1 m.2.1 m.2.2 i)).prob yi *
        ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m.1 m.2.1 m.2.2 j.1)).prob (g j) := by
    intro m yi g; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (splitCoordBC i (Y₁ × Y₂)).symm (yi, g) i = yi := by simp [splitCoordBC]
    rw [hi]; congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
      (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) ?_
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1; simp [splitCoordBC, hne]
  let PM := finDistProd (FinDist.uniform (Fin M₀)) (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂)))
  apply finDist_eq_of_prob_eq; funext ⟨⟨a₀, x₀⟩, yi₀⟩; simp only [auxBcJoint, finDistBind_prob, finDistMap_prob]
  rw [Fintype.sum_prod_type (α₁ := Fin M₀ × Fin M₁ × Fin M₂) (α₂ := Fin n → Y₁ × Y₂),
    Fintype.sum_prod_type (α₁ := Fin M₀ × Fin M₁ × Fin M₂) (α₂ := Fin n → Y₁ × Y₂), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← (splitCoordBC i (Y₁ × Y₂)).symm.sum_comp, ← (splitCoordBC i (Y₁ × Y₂)).symm.sum_comp,
    Fintype.sum_prod_type (α₁ := Y₁ × Y₂), Fintype.sum_prod_type (α₁ := Y₁ × Y₂)]
  have hyi_at : ∀ (yi : Y₁ × Y₂) (g : {j : Fin n // j ≠ i} → Y₁ × Y₂),
      (splitCoordBC i (Y₁ × Y₂)).symm (yi, g) i = yi := fun _ _ => by simp [splitCoordBC]
  dsimp only [Xi]; simp_rw [hAi_eq, hyi_at]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hax : (Arest m g, code.enc m.1 m.2.1 m.2.2 i) = (a₀, x₀)
  · have hx_eq : code.enc m.1 m.2.1 m.2.2 i = x₀ := (Prod.mk.inj hax).2
    rw [Finset.sum_eq_single yi₀]
    · simp only [hax, ↓reduceIte, P, bc3BlockJoint, finDistBind_prob, finDistPi_prob]; simp_rw [hprod_split, hx_eq]
      have hsum_y : (∑ yi : Y₁ × Y₂, PM.prob m * ((ch.channel x₀).prob yi *
            ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m.1 m.2.1 m.2.2 j.1)).prob (g j))) =
          PM.prob m *
          ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m.1 m.2.1 m.2.2 j.1)).prob (g j) := by
        calc _ = (PM.prob m * ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m.1 m.2.1 m.2.2 j.1)).prob (g j)) *
            ∑ yi : Y₁ × Y₂, (ch.channel x₀).prob yi := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun yi _ => by ring
          _ = _ := by rw [(ch.channel x₀).sum_one, mul_one]
      change PM.prob m * ((ch.channel x₀).prob yi₀ *
          ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m.1 m.2.1 m.2.2 j.1)).prob (g j)) = _
      rw [hsum_y]; ring
    · intro yi _ hne; simp [hax, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [hax]
/-- Uniform time-sharing of per-coordinate auxiliaries `Ai i` (where coordinate `Q` is exposed via `projQ (Ai i ω) =
i`) produces `auxBcJoint ch`. -/
theorem bc3_timeshare_eq_auxBcJoint {A X Y₁ Y₂ : Type*} [Fintype A] [Fintype X]
    [Fintype Y₁] [Fintype Y₂] [DecidableEq A] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₀ M₁ M₂ n : ℕ} (hn : 1 ≤ n) (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n)
    (Ai : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → A)
    (projQ : A → Fin n) (hproj : ∀ i ω, projQ (Ai i ω) = i)
    (hindep : ∀ (i : Fin n) (m : Fin M₀ × Fin M₁ × Fin M₂) (y y' : Fin n → Y₁ × Y₂),
      (∀ j : Fin n, j ≠ i → y j = y' j) → Ai i (m, y) = Ai i (m, y')) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let P := bc3BlockJoint hM₀ hM₁ hM₂ ch code
    let Pt := finDistProd (FinDist.uniform (Fin n)) P
    finDistMap Pt (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) =
      auxBcJoint ch (finDistMap Pt (fun qω => (Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P := bc3BlockJoint hM₀ hM₁ hM₂ ch code
  let Pt := finDistProd (FinDist.uniform (Fin n)) P; apply finDist_eq_of_prob_eq; funext ⟨⟨a₀, x₀⟩, yi₀⟩
  let i₀ : Fin n := projQ a₀
  have h1 : (finDistMap Pt (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1))).prob
      ((a₀, x₀), yi₀) =
      (n : ℝ)⁻¹ * (finDistMap P (fun ω => ((Ai i₀ ω, code.enc ω.1.1 ω.1.2.1 ω.1.2.2 i₀), ω.2 i₀))).prob
        ((a₀, x₀), yi₀) := by
    rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single i₀]
    · simp only [Pt, finDistProd_prob, FinDist.uniform_prob, Fintype.card_fin, finDistMap_prob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    · intro i _ hne
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hc : ¬(((Ai i ω, code.enc ω.1.1 ω.1.2.1 ω.1.2.2 i), ω.2 i) = ((a₀, x₀), yi₀)) := by
        intro h
        have ha : Ai i ω = a₀ := (Prod.mk.inj (Prod.mk.inj h).1).1
        have := congrArg projQ ha; rw [hproj i ω] at this; exact hne this
      simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : (finDistMap Pt (fun qω => (Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1))).prob (a₀, x₀) =
      (n : ℝ)⁻¹ * (finDistMap P (fun ω => (Ai i₀ ω, code.enc ω.1.1 ω.1.2.1 ω.1.2.2 i₀))).prob (a₀, x₀) := by
    rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single i₀]
    · simp only [Pt, finDistProd_prob, FinDist.uniform_prob, Fintype.card_fin, finDistMap_prob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    · intro i _ hne
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hc : ¬((Ai i ω, code.enc ω.1.1 ω.1.2.1 ω.1.2.2 i) = (a₀, x₀)) := by
        intro h
        have ha : Ai i ω = a₀ := (Prod.mk.inj h).1
        have := congrArg projQ ha; rw [hproj i ω] at this; exact hne this
      simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcoord := congrFun (congrArg FinDist.prob
    (bc3_coord_eq_auxBcJoint hM₀ hM₁ hM₂ ch code i₀ (Ai i₀) (hindep i₀))) ((a₀, x₀), yi₀)
  simp only [auxBcJoint, finDistBind_prob] at hcoord ⊢; rw [h1, hcoord, h2, mul_assoc]
/-- Conditional memorylessness of `bc3BlockJoint` given the message triple `M = (M₀, M₁, M₂)`: any function of `{Y_j
| j ≠ i}` is conditionally independent of `g (Y_i)` given `(M, B(Y_{≠ i}))`. -/
theorem bc3_cond_memoryless_given_msg {A B C X Y₁ Y₂ : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype Y₁] [Fintype Y₂] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) (i : Fin n)
    (fa : (Fin n → Y₁ × Y₂) → A) (g : Y₁ × Y₂ → C) (fb : (Fin n → Y₁ × Y₂) → B)
    (ha : ∀ y y' : Fin n → Y₁ × Y₂, (∀ j : Fin n, j ≠ i → y j = y' j) → fa y = fa y')
    (hb : ∀ y y' : Fin n → Y₁ × Y₂, (∀ j : Fin n, j ≠ i → y j = y' j) → fb y = fb y') :
    let P := bc3BlockJoint hM₀ hM₁ hM₂ ch code
    rvCondMutualInfo P (fun ω => fa ω.2) (fun ω => g (ω.2 i)) (fun ω => (ω.1, fb ω.2)) = 0 := by
  intro P
  have : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩; rw [rvCondMutualInfo_eq_zero_iff]; intro a₀ c₀ ⟨m₀, b₀⟩
  have hYne : Nonempty (Y₁ × Y₂) := by
    have h1 : (Finset.univ : Finset (Y₁ × Y₂)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsum := (ch.channel (code.enc ⟨0, hM₀⟩ ⟨0, hM₁⟩ ⟨0, hM₂⟩ i)).sum_one
      rw [hemp, Finset.sum_empty] at hsum; norm_num at hsum
    exact ⟨h1.choose⟩
  let y₀ : Y₁ × Y₂ := Classical.choice hYne
  let faRest : ({j : Fin n // j ≠ i} → Y₁ × Y₂) → A := fun r => fa ((splitCoordBC i (Y₁ × Y₂)).symm (y₀, r))
  let fbRest : ({j : Fin n // j ≠ i} → Y₁ × Y₂) → B := fun r => fb ((splitCoordBC i (Y₁ × Y₂)).symm (y₀, r))
  have hfa_eq : ∀ yi r, fa ((splitCoordBC i (Y₁ × Y₂)).symm (yi, r)) = faRest r :=
    fun _ _ => ha _ _ fun j hj => by simp [splitCoordBC, hj]
  have hfb_eq : ∀ yi r, fb ((splitCoordBC i (Y₁ × Y₂)).symm (yi, r)) = fbRest r :=
    fun _ _ => hb _ _ fun j hj => by simp [splitCoordBC, hj]
  have hprod_split : ∀ (m : Fin M₀ × Fin M₁ × Fin M₂) (yi : Y₁ × Y₂) (r : {j : Fin n // j ≠ i} → Y₁ × Y₂),
      (∏ j : Fin n, (ch.channel (code.enc m.1 m.2.1 m.2.2 j)).prob ((splitCoordBC i (Y₁ × Y₂)).symm (yi, r) j)) =
      (ch.channel (code.enc m.1 m.2.1 m.2.2 i)).prob yi *
        ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m.1 m.2.1 m.2.2 j.1)).prob (r j) := by
    intro m yi r; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (splitCoordBC i (Y₁ × Y₂)).symm (yi, r) i = yi := by simp [splitCoordBC]
    rw [hi]; congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
      (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) ?_
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1; simp [splitCoordBC, hne]
  let PM := finDistProd (FinDist.uniform (Fin M₀)) (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂)))
  let wRest : ({j : Fin n // j ≠ i} → Y₁ × Y₂) → ℝ :=
    fun r => ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 j.1)).prob (r j)
  let qC : ℝ := (finDistMap (ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)) g).prob c₀
  have hyi_at : ∀ (yi : Y₁ × Y₂) (r : {j : Fin n // j ≠ i} → Y₁ × Y₂),
      (splitCoordBC i (Y₁ × Y₂)).symm (yi, r) i = yi := fun _ _ => by simp [splitCoordBC]
  dsimp only
  have e2 : (finDistMap P (fun ω => (fa ω.2, (ω.1, fb ω.2)))).prob (a₀, (m₀, b₀)) =
      PM.prob m₀ * ∑ r, if faRest r = a₀ ∧ fbRest r = b₀ then wRest r else 0 := by
    rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single m₀]
    · rw [← (splitCoordBC i (Y₁ × Y₂)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      simp_rw [hfa_eq, hfb_eq]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hab : faRest r = a₀ ∧ fbRest r = b₀
      · simp only [hab.1, hab.2, and_self, ↓reduceIte, P, bc3BlockJoint, finDistBind_prob, finDistPi_prob]
        simp_rw [hprod_split]
        calc (∑ yi : Y₁ × Y₂, PM.prob m₀ * ((ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)).prob yi * wRest r))
            = (PM.prob m₀ * wRest r) * ∑ yi : Y₁ × Y₂, (ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)).prob yi := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = PM.prob m₀ * wRest r := by rw [(ch.channel _).sum_one, mul_one]
      · simp only [hab, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun yi _ => ?_
        simp [Prod.mk.injEq]; intro h1 h2; exact (hab ⟨h1, h2⟩).elim
    · intro m _ hne
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Prod.mk.injEq, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have e3 : (finDistMap P (fun ω => (g (ω.2 i), (ω.1, fb ω.2)))).prob (c₀, (m₀, b₀)) =
      PM.prob m₀ * qC * ∑ r, if fbRest r = b₀ then wRest r else 0 := by
    rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single m₀]
    · rw [← (splitCoordBC i (Y₁ × Y₂)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      simp_rw [hfb_eq, hyi_at]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hb0 : fbRest r = b₀
      · simp only [Prod.mk.injEq, hb0, and_true, P, bc3BlockJoint, finDistBind_prob, finDistPi_prob]
        simp_rw [hprod_split]
        calc (∑ yi : Y₁ × Y₂, if g yi = c₀ then
              PM.prob m₀ * ((ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)).prob yi * wRest r) else 0)
            = (PM.prob m₀ * wRest r) *
              ∑ yi : Y₁ × Y₂, if g yi = c₀ then (ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)).prob yi else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun yi _ => ?_
              split_ifs <;> ring
          _ = PM.prob m₀ * qC * wRest r := by change (PM.prob m₀ * wRest r) * qC = _; ring
      · simp only [hb0, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun yi _ => ?_
        simp [Prod.mk.injEq, hb0]
    · intro m _ hne
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Prod.mk.injEq, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have e4 : (finDistMap P (fun ω => (ω.1, fb ω.2))).prob (m₀, b₀) =
      PM.prob m₀ * ∑ r, if fbRest r = b₀ then wRest r else 0 := by
    rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single m₀]
    · rw [← (splitCoordBC i (Y₁ × Y₂)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      simp_rw [hfb_eq]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hb0 : fbRest r = b₀
      · simp only [hb0, ↓reduceIte, P, bc3BlockJoint, finDistBind_prob, finDistPi_prob]; simp_rw [hprod_split]
        calc (∑ yi : Y₁ × Y₂, PM.prob m₀ * ((ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)).prob yi * wRest r))
            = (PM.prob m₀ * wRest r) * ∑ yi : Y₁ × Y₂, (ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)).prob yi := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = PM.prob m₀ * wRest r := by rw [(ch.channel _).sum_one, mul_one]
      · simp [hb0]
    · intro m _ hne
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [e2, e3, e4]
  have e1 : (finDistMap P (fun ω => (fa ω.2, g (ω.2 i), (ω.1, fb ω.2)))).prob (a₀, c₀, (m₀, b₀)) =
      PM.prob m₀ * qC * ∑ r, if faRest r = a₀ ∧ fbRest r = b₀ then wRest r else 0 := by
    rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single m₀]
    · rw [← (splitCoordBC i (Y₁ × Y₂)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      simp_rw [hfa_eq, hfb_eq, hyi_at]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hab : faRest r = a₀ ∧ fbRest r = b₀
      · simp only [Prod.mk.injEq, hab.1, hab.2, and_self, true_and, and_true, P, bc3BlockJoint,
          finDistBind_prob, finDistPi_prob]
        simp_rw [hprod_split]
        calc (∑ yi : Y₁ × Y₂, if g yi = c₀ then
              PM.prob m₀ * ((ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)).prob yi * wRest r) else 0)
            = (PM.prob m₀ * wRest r) *
              ∑ yi : Y₁ × Y₂, if g yi = c₀ then (ch.channel (code.enc m₀.1 m₀.2.1 m₀.2.2 i)).prob yi else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun yi _ => ?_
              split_ifs <;> ring
          _ = PM.prob m₀ * qC * wRest r := by change (PM.prob m₀ * wRest r) * qC = _; ring
      · simp only [hab, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun yi _ => ?_
        simp [Prod.mk.injEq]; intro h1 _ h2; exact (hab ⟨h1, h2⟩).elim
    · intro m _ hne
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Prod.mk.injEq, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [e1]; ring
/-- Deterministic projection reduces mutual information on the left: `I(f ∘ X; Y) ≤ I(X; Y)`. -/
theorem rvMutualInfo_comp_left_le {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (f : A → C) :
    rvMutualInfo P (f ∘ X) Y ≤ rvMutualInfo P X Y := by
  rw [rvMutualInfo_symm P (f ∘ X) Y, rvMutualInfo_symm P X Y]; exact rvMutualInfo_comp_right_le P Y X f
/-- Elementary chain-rule inequality `I(M; Y | Z₀) ≤ I((M, Z₀); Y) ≤ I(Z; Y)` whenever `(M, Z₀)` is a projection of
`Z`. -/
theorem rvCondMutualInfo_le_of_proj {Ω A B C D : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (P : FinDist Ω) (M : Ω → A) (Y : Ω → B) (Z₀ : Ω → C) (Z : Ω → D)
    (proj : D → A × C) (hproj : ∀ ω, proj (Z ω) = (M ω, Z₀ ω)) :
    rvCondMutualInfo P M Y Z₀ ≤ rvMutualInfo P Z Y := by
  have h1 : rvCondMutualInfo P M Y Z₀ ≤ rvMutualInfo P (fun ω => (M ω, Z₀ ω)) Y := by
    have hnn := rvMutualInfo_nonneg P Z₀ Y; unfold rvCondMutualInfo rvMutualInfo at hnn ⊢
    have e1 : rvEntropy P (fun ω => ((M ω, Z₀ ω), Y ω)) = rvEntropy P (fun ω => (M ω, Y ω, Z₀ ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have e2 : rvEntropy P (fun ω => (Y ω, Z₀ ω)) = rvEntropy P (fun ω => (Z₀ ω, Y ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
    linarith
  have h2 : rvMutualInfo P (fun ω => (M ω, Z₀ ω)) Y ≤ rvMutualInfo P Z Y := by
    have heq : (fun ω => (M ω, Z₀ ω)) = proj ∘ Z := funext fun ω => (hproj ω).symm
    rw [heq]; exact rvMutualInfo_comp_left_le P Z Y proj
  exact h1.trans h2
/-- Congruence of `rvCondMutualInfo` under fiber-equivalent observables. -/
theorem rvCondMutualInfo_congr_equiv {Ω A A' B B' C C' : Type*} [Fintype Ω]
    [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] [Fintype C] [Fintype C']
    [DecidableEq A] [DecidableEq A'] [DecidableEq B] [DecidableEq B'] [DecidableEq C] [DecidableEq C']
    (P : FinDist Ω) (X : Ω → A) (X' : Ω → A') (Y : Ω → B) (Y' : Ω → B') (Z : Ω → C) (Z' : Ω → C')
    (hX : ∀ a b, X a = X b ↔ X' a = X' b)
    (hY : ∀ a b, Y a = Y b ↔ Y' a = Y' b)
    (hZ : ∀ a b, Z a = Z b ↔ Z' a = Z' b) :
    rvCondMutualInfo P X Y Z = rvCondMutualInfo P X' Y' Z' := by
  unfold rvCondMutualInfo
  have e1 := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, Z ω)) (fun ω => (X' ω, Z' ω))
    (fun a b => by simp only [Prod.mk.injEq, hX a b, hZ a b])
  have e2 := rvEntropy_eq_of_same_fibers P (fun ω => (Y ω, Z ω)) (fun ω => (Y' ω, Z' ω))
    (fun a b => by simp only [Prod.mk.injEq, hY a b, hZ a b])
  have e3 := rvEntropy_eq_of_same_fibers P Z Z' hZ
  have e4 := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, Y ω, Z ω)) (fun ω => (X' ω, Y' ω, Z' ω))
    (fun a b => by simp only [Prod.mk.injEq, hX a b, hY a b, hZ a b])
  linarith
/-- Per-coordinate UVW telescoping step for the Nair–El Gamal (2007) sum-rate outer bound, using flattened
`Fin`-valued auxiliaries `(W, U, V)` to avoid deep product instance synthesis. -/
theorem uvw_coord_step {Ω α₀ α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*} [Fintype Ω]
    [Fintype α₀] [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype γ₁] [Fintype γ₂]
    [DecidableEq α₀] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    [DecidableEq γ₁] [DecidableEq γ₂]
    {Kw Ku Kv : ℕ}
    (P : FinDist Ω) (M₀ : Ω → α₀) (M₁ : Ω → α₁) (M₂ : Ω → α₂)
    (A : Ω → β₁) (B : Ω → β₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂)
    (W : Ω → Fin Kw) (U : Ω → Fin Ku) (V : Ω → Fin Kv)
    (hW : ∀ a b : Ω, W a = W b ↔ (M₀ a, A a, B a) = (M₀ b, A b, B b))
    (hU : ∀ a b : Ω, U a = U b ↔ (M₁ a, W a) = (M₁ b, W b))
    (hV : ∀ a b : Ω, V a = V b ↔ (M₂ a, W a) = (M₂ b, W b))
    (hm₂ : rvCondMutualInfo P A Y₂ (fun ω => ((M₀ ω, M₁ ω, M₂ ω), B ω)) = 0) :
    rvCondMutualInfo P M₀ Y₂ (fun ω => (B ω, ())) + rvCondMutualInfo P M₁ Y₁ (fun ω => (A ω, M₀ ω)) +
      rvCondMutualInfo P M₂ Y₂ (fun ω => (B ω, (M₀ ω, M₁ ω))) +
      (rvCondMutualInfo P A Y₂ (fun ω => (B ω, M₀ ω)) - rvCondMutualInfo P B Y₁ (fun ω => (A ω, M₀ ω))) +
      (rvCondMutualInfo P B Y₁ (fun ω => (A ω, (M₀ ω, M₁ ω))) -
        rvCondMutualInfo P A Y₂ (fun ω => (B ω, (M₀ ω, M₁ ω)))) ≤
    rvMutualInfo P W Y₂ + rvCondMutualInfo P U Y₁ W + rvCondMutualInfo P V Y₂ U := by
  have hB_nn := rvMutualInfo_nonneg P B Y₂
  unfold rvMutualInfo at hB_nn; unfold rvCondMutualInfo at hm₂; unfold rvMutualInfo rvCondMutualInfo
  have e1 : rvEntropy P (fun ω => (M₀ ω, (B ω, ()))) = rvEntropy P (fun ω => (B ω, M₀ ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
  have e2 : rvEntropy P (fun ω => (Y₂ ω, (B ω, ()))) = rvEntropy P (fun ω => (B ω, Y₂ ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
  have e3 : rvEntropy P (fun ω => (B ω, ())) = rvEntropy P B := rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
  have e4 : rvEntropy P (fun ω => (M₀ ω, Y₂ ω, (B ω, ()))) = rvEntropy P (fun ω => (Y₂ ω, (B ω, M₀ ω))) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have e5 : rvEntropy P (fun ω => (A ω, (B ω, M₀ ω))) = rvEntropy P W :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by simp only [hW a b, Prod.mk.injEq]; tauto
  have e6 : rvEntropy P (fun ω => (A ω, Y₂ ω, (B ω, M₀ ω))) = rvEntropy P (fun ω => (W ω, Y₂ ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by simp only [Prod.mk.injEq, hW a b]; tauto
  have e7 : rvEntropy P (fun ω => (M₁ ω, (A ω, M₀ ω))) = rvEntropy P (fun ω => (A ω, (M₀ ω, M₁ ω))) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have e8 : rvEntropy P (fun ω => (M₁ ω, Y₁ ω, (A ω, M₀ ω))) = rvEntropy P (fun ω => (Y₁ ω, (A ω, (M₀ ω, M₁ ω)))) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have e9 : rvEntropy P (fun ω => (B ω, (A ω, M₀ ω))) = rvEntropy P W :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by simp only [hW a b, Prod.mk.injEq]; tauto
  have e10 : rvEntropy P (fun ω => (B ω, Y₁ ω, (A ω, M₀ ω))) = rvEntropy P (fun ω => (Y₁ ω, W ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by simp only [Prod.mk.injEq, hW a b]; tauto
  have e11 : rvEntropy P (fun ω => (B ω, (A ω, (M₀ ω, M₁ ω)))) = rvEntropy P U :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by
      simp only [hU a b, Prod.mk.injEq, hW a b]; tauto
  have e12 : rvEntropy P (fun ω => (B ω, Y₁ ω, (A ω, (M₀ ω, M₁ ω)))) = rvEntropy P (fun ω => (U ω, Y₁ ω, W ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by
      simp only [Prod.mk.injEq, hU a b, hW a b]; tauto
  have e13 : rvEntropy P (fun ω => (U ω, W ω)) = rvEntropy P U :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by simp only [Prod.mk.injEq, hU a b]; tauto
  have e14 : rvEntropy P (fun ω => (M₂ ω, (B ω, (M₀ ω, M₁ ω)))) = rvEntropy P (fun ω => ((M₀ ω, M₁ ω, M₂ ω), B ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have e15 : rvEntropy P (fun ω => (M₂ ω, Y₂ ω, (B ω, (M₀ ω, M₁ ω)))) =
      rvEntropy P (fun ω => (Y₂ ω, ((M₀ ω, M₁ ω, M₂ ω), B ω))) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have e16 : rvEntropy P (fun ω => (A ω, (B ω, (M₀ ω, M₁ ω)))) = rvEntropy P U :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by
      simp only [hU a b, Prod.mk.injEq, hW a b]; tauto
  have e17 : rvEntropy P (fun ω => (A ω, Y₂ ω, (B ω, (M₀ ω, M₁ ω)))) = rvEntropy P (fun ω => (Y₂ ω, U ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by
      simp only [Prod.mk.injEq, hU a b, hW a b]; tauto
  have e18 : rvEntropy P (fun ω => (A ω, ((M₀ ω, M₁ ω, M₂ ω), B ω))) = rvEntropy P (fun ω => (V ω, U ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by
      simp only [Prod.mk.injEq, hV a b, hU a b, hW a b]; tauto
  have e19 : rvEntropy P (fun ω => (A ω, Y₂ ω, ((M₀ ω, M₁ ω, M₂ ω), B ω))) =
      rvEntropy P (fun ω => (V ω, Y₂ ω, U ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun a b => by
      simp only [Prod.mk.injEq, hV a b, hU a b, hW a b]; tauto
  linarith
/-- Time-sharing lift `(1/n) ∑_i I(Zi i; projY(Y_i)) ≤ I_Q(projZ; projY(Y))` when `Zi` embeds `Q`. -/
private theorem bc3_ts_mi {A X Y₁ Y₂ Y Ωmsg : Type*}
    [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y] [Fintype Ωmsg]
    [DecidableEq A] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] [DecidableEq Y]
    {n Kz : ℕ} [Nonempty (Fin n)] (ch : DMBC X Y₁ Y₂)
    (P : FinDist (Ωmsg × (Fin n → Y₁ × Y₂)))
    (Ai : Fin n → (Ωmsg × (Fin n → Y₁ × Y₂)) → A)
    (enc : Ωmsg → Fin n → X) (P_AX : FinDist (A × X))
    (hQ_eq : finDistMap (finDistProd (FinDist.uniform (Fin n)) P)
      (fun qω => ((Ai qω.1 qω.2, enc qω.2.1 qω.1), qω.2.2 qω.1)) = auxBcJoint ch P_AX)
    (Zi : Fin n → (Ωmsg × (Fin n → Y₁ × Y₂)) → Fin Kz) (projZ : A → Fin Kz) (hZi : ∀ i ω, Zi i ω = projZ (Ai i ω))
    (fQ : Fin Kz → Fin n) (hfQ : ∀ j ω', fQ (Zi j ω') = j) (projY : Y₁ × Y₂ → Y) :
    ((n : ℝ)⁻¹) * (∑ i : Fin n, rvMutualInfo P (Zi i) (fun ω => projY (ω.2 i))) ≤
      rvMutualInfo (auxBcJoint ch P_AX) (fun ω => projZ ω.1.1) (fun ω => projY ω.2) := by
  let Pt := finDistProd (FinDist.uniform (Fin n)) P
  rw [← rvCondMutualInfo_uniform_index P Zi (fun i ω => projY (ω.2 i))]
  have hnn := rvMutualInfo_nonneg Pt (fun qω => projY (qω.2.2 qω.1)) Prod.fst
  have hch := rvMutualInfo_chain_right Pt (fun qω => projY (qω.2.2 qω.1)) (fun qω => Zi qω.1 qω.2) Prod.fst
  have hpair : rvMutualInfo Pt (fun qω => projY (qω.2.2 qω.1)) (fun qω => (Zi qω.1 qω.2, qω.1)) =
      rvMutualInfo Pt (fun qω => Zi qω.1 qω.2) (fun qω => projY (qω.2.2 qω.1)) := by
    unfold rvMutualInfo
    have hf_eq : ∀ a b : Fin n × (Ωmsg × (Fin n → Y₁ × Y₂)),
        (Zi a.1 a.2, a.1) = (Zi b.1 b.2, b.1) ↔ Zi a.1 a.2 = Zi b.1 b.2 :=
      fun a b => ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h (by have := congrArg fQ h; rwa [hfQ, hfQ] at this)⟩
    have p1 := rvEntropy_eq_of_same_fibers Pt (fun qω => (Zi qω.1 qω.2, qω.1)) (fun qω => Zi qω.1 qω.2) hf_eq
    have p2 := rvEntropy_eq_of_same_fibers Pt (fun qω => (projY (qω.2.2 qω.1), (Zi qω.1 qω.2, qω.1)))
      (fun qω => (Zi qω.1 qω.2, projY (qω.2.2 qω.1))) (fun a b => by simp only [Prod.mk.injEq, hf_eq a b]; tauto)
    linarith [p1, p2]
  have hmap_mi := rvMutualInfo_eq_of_finDistMap_eq Pt (auxBcJoint ch P_AX)
    (fun qω => ((Ai qω.1 qω.2, enc qω.2.1 qω.1), qω.2.2 qω.1)) id
    (by rw [finDistMap_id]; exact hQ_eq) (fun t => projZ t.1.1) (fun t => projY t.2)
  have hzi_eq : rvMutualInfo Pt (fun qω => Zi qω.1 qω.2) (fun qω => projY (qω.2.2 qω.1)) =
      rvMutualInfo (auxBcJoint ch P_AX) (fun ω => projZ ω.1.1) (fun ω => projY ω.2) := by
    have hfun : (fun qω : Fin n × (Ωmsg × (Fin n → Y₁ × Y₂)) => Zi qω.1 qω.2) =
        (fun t : (A × X) × (Y₁ × Y₂) => projZ t.1.1) ∘
        (fun qω => ((Ai qω.1 qω.2, enc qω.2.1 qω.1), qω.2.2 qω.1)) := funext fun qω => hZi qω.1 qω.2
    rw [hfun]; exact hmap_mi
  linarith [hnn, hch, hpair, hzi_eq, rvCondMutualInfo_symm Pt (fun qω => Zi qω.1 qω.2)
    (fun qω => projY (qω.2.2 qω.1)) Prod.fst]
/-- **Cover (1972) / Bergmans (1973/1974) Physically Degraded Broadcast Fano Converse
(`degraded_bc_fano_converse`):** For every physically degraded `ch : DMBC X Y₁ Y₂`, message counts `M₁, M₂ ≥ 1`,
block length `n ≥ 1`, and private-message block code `code`, there exists a finite auxiliary size `K ≥ 1` and joint
input distribution `P_UX : FinDist (Fin K × X)` such that under `Q := auxBcJoint ch P_UX`:
- `(log₂ M₂) / n ≤ I(U; Y₂) + fanoAllowance M₂ P_{e,2} / n`
- `(log₂ M₁) / n ≤ I(X; Y₁ | U) + fanoAllowance M₁ P_{e,1} / n`. -/
theorem degraded_bc_fano_converse {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    {ch : DMBC X Y₁ Y₂} (hpd : IsPhysDegraded ch) (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) :
    ∃ (K : ℕ) (P_UX : FinDist (Fin K × X)), 1 ≤ K ∧
      let Q := auxBcJoint ch P_UX
      Real.logb 2 (M₂ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) / (n : ℝ) ∧
      Real.logb 2 (M₁ : ℝ) / (n : ℝ) ≤ rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) +
          fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩; have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let P := bc3BlockJoint le_rfl hM₁ hM₂ ch code.toBC3
  let Uraw := Fin n × Fin M₂ × (Fin n → Option Y₂)
  let K := Fintype.card Uraw
  let eU : Uraw ≃ Fin K := Fintype.equivFin Uraw
  have hK1 : 1 ≤ K := by have : Nonempty Uraw := ⟨(⟨0, hn⟩, ⟨0, hM₂⟩, fun _ => none)⟩; exact Fintype.card_pos
  have hPM : finDistMap P Prod.fst = finDistProd (FinDist.uniform (Fin 1))
        (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂))) := finDistMap_bind_fst _ _
  have hPM12 : finDistMap P (fun ω => (ω.1.2.1, ω.1.2.2)) =
      finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂)) := by
    rw [show (fun ω : (Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) => (ω.1.2.1, ω.1.2.2)) =
        Prod.snd ∘ Prod.fst from rfl, ← finDistMap_comp, hPM, finDistMap_prod_snd]
  have hHM12 : rvEntropy P (fun ω => (ω.1.2.1, ω.1.2.2)) = Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ) := by
    unfold rvEntropy; rw [hPM12, shannonEntropy_prod, shannonEntropy_uniform, shannonEntropy_uniform,
      Fintype.card_fin, Fintype.card_fin]
  have hHM2 : rvEntropy P (fun ω => ω.1.2.2) = Real.logb 2 (M₂ : ℝ) := by
    unfold rvEntropy; rw [show (fun ω : (Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) => ω.1.2.2) =
        Prod.snd ∘ (fun ω => (ω.1.2.1, ω.1.2.2)) from rfl, ← finDistMap_comp, hPM12,
      finDistMap_prod_snd, shannonEntropy_uniform, Fintype.card_fin]
  have hf2 : Real.logb 2 (M₂ : ℝ) ≤ rvMutualInfo P (fun ω => ω.1.2.2) (fun ω => fun j => (ω.2 j).2) +
        fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) := by
    have hf := fano_bound_of_pos_card (by simpa using hM₂ : 1 ≤ Fintype.card (Fin M₂))
      P (fun ω => ω.1.2.2) (fun ω => fun j => (ω.2 j).2) code.dec2
    simp only [Fintype.card_fin] at hf
    have herr_eq : errorProb P (fun ω => ω.1.2.2) (code.dec2 ∘ fun ω => fun j => (ω.2 j).2) =
        bcErr2 hM₁ hM₂ ch code := Finset.sum_congr rfl fun ω _ => by
      have h0 : ω.1.1 = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      change (if ω.1.2.2 ≠ code.dec2 (fun j => (ω.2 j).2) then P.prob ω else 0) =
        if (ω.1.1, ω.1.2.2) ≠ (⟨0, Nat.zero_lt_one⟩, code.dec2 (fun j => (ω.2 j).2)) then P.prob ω else 0
      rw [h0]; simp [Prod.mk.injEq]
    rw [herr_eq] at hf; unfold rvMutualInfo; unfold rvCondEntropy at hf
    have hsym := rvEntropy_eq_of_same_fibers P
      (fun ω => (ω.1.2.2, fun j => (ω.2 j).2)) (fun ω => (fun j => (ω.2 j).2, ω.1.2.2)) (fun _ _ => by simp [and_comm])
    linarith
  have hf1 : Real.logb 2 (M₁ : ℝ) ≤ rvCondMutualInfo P (fun ω => ω.1.2.1) (fun ω => ω.2) (fun ω => ω.1.2.2) +
        fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) := by
    have hf := fano_bound_of_pos_card (by simpa using hM₁ : 1 ≤ Fintype.card (Fin M₁))
      P (fun ω => ω.1.2.1) (fun ω => fun j => (ω.2 j).1) code.dec1
    simp only [Fintype.card_fin] at hf
    have herr_eq : errorProb P (fun ω => ω.1.2.1) (code.dec1 ∘ fun ω => fun j => (ω.2 j).1) =
        bcErr1 hM₁ hM₂ ch code := Finset.sum_congr rfl fun ω _ => by
      have h0 : ω.1.1 = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      change (if ω.1.2.1 ≠ code.dec1 (fun j => (ω.2 j).1) then P.prob ω else 0) =
        if (ω.1.1, ω.1.2.1) ≠ (⟨0, Nat.zero_lt_one⟩, code.dec1 (fun j => (ω.2 j).1)) then P.prob ω else 0
      rw [h0]; simp [Prod.mk.injEq]
    rw [herr_eq] at hf
    have hce1 := rvCondEntropy_pair_le P (fun ω => ω.1.2.1) (fun ω => ω.1.2.2) (fun ω => fun j => (ω.2 j).1)
    have hce2 : rvCondEntropy P (fun ω => ω.1.2.1) (fun ω => (ω.2, ω.1.2.2)) ≤
        rvCondEntropy P (fun ω => ω.1.2.1) (fun ω => (ω.1.2.2, fun j => (ω.2 j).1)) := by
      have hnn := rvCondMutualInfo_nonneg P (fun ω => ω.1.2.1) (fun ω => fun j => (ω.2 j).2)
        (fun ω => (ω.1.2.2, fun j => (ω.2 j).1))
      unfold rvCondMutualInfo at hnn; unfold rvCondEntropy
      have e1 : rvEntropy P (fun ω => ((fun j => (ω.2 j).2), (ω.1.2.2, fun j => (ω.2 j).1))) =
          rvEntropy P (fun ω => (ω.2, ω.1.2.2)) :=
        rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by
          simp only [Prod.mk.injEq, funext_iff]; exact ⟨fun h => ⟨fun j => Prod.ext (h.2.2 j) (h.1 j), h.2.1⟩,
            fun h => ⟨fun j => congrArg Prod.snd (h.1 j), h.2, fun j => congrArg Prod.fst (h.1 j)⟩⟩
      have e2 : rvEntropy P (fun ω => (ω.1.2.1, (fun j => (ω.2 j).2), (ω.1.2.2, fun j => (ω.2 j).1))) =
          rvEntropy P (fun ω => (ω.1.2.1, (ω.2, ω.1.2.2))) :=
        rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by
          simp only [Prod.mk.injEq, funext_iff]
          exact ⟨fun h => ⟨h.1, fun j => Prod.ext (h.2.2.2 j) (h.2.1 j), h.2.2.1⟩,
            fun h => ⟨h.1, fun j => congrArg Prod.snd (h.2.1 j), h.2.2, fun j => congrArg Prod.fst (h.2.1 j)⟩⟩
      linarith
    unfold rvCondMutualInfo; unfold rvCondEntropy at hf hce1 hce2
    have e3 : rvEntropy P (fun ω => (ω.1.2.1, (ω.2, ω.1.2.2))) = rvEntropy P (fun ω => (ω.1.2.1, ω.2, ω.1.2.2)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
    have e4 : rvEntropy P (fun ω => (ω.1.2.1, (ω.1.2.2, fun j => (ω.2 j).1))) =
        rvEntropy P (fun ω => (ω.1.2.1, ω.1.2.2, fun j => (ω.2 j).1)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
    have e5 : rvEntropy P (fun ω => (ω.1.2.2, fun j => (ω.2 j).1)) =
        rvEntropy P (fun ω => (fun j => (ω.2 j).1, ω.1.2.2)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
    have e6 : rvEntropy P (fun ω => (ω.1.2.1, ω.1.2.2, fun j => (ω.2 j).1)) =
        rvEntropy P (fun ω => (ω.1.2.1, (fun j => (ω.2 j).1), ω.1.2.2)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  let Ui : Fin n → ((Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin K :=
    fun i ω => eU (i, ω.1.2.2, prefMask (fun j => (ω.2 j).2) i.1)
  have hUi_proj : ∀ i ω, (eU.symm (Ui i ω)).1 = i := fun i ω => by simp [Ui]
  have hUi_indep : ∀ (i : Fin n) (m : Fin 1 × Fin M₁ × Fin M₂) (y y' : Fin n → Y₁ × Y₂),
      (∀ j : Fin n, j ≠ i → y j = y' j) → Ui i (m, y) = Ui i (m, y') := by
    intro i m y y' hj; dsimp only [Ui]; congr 1; refine Prod.ext rfl (Prod.ext rfl ?_); funext j; simp only [prefMask]
    split_ifs with hlt
    · exact congrArg (some ∘ Prod.snd) (hj j (fun heq => by subst heq; omega))
    · rfl
  let Pt := finDistProd (FinDist.uniform (Fin n)) P
  let P_UX : FinDist (Fin K × X) := finDistMap Pt (fun qω => (Ui qω.1 qω.2, code.enc qω.2.1.2.1 qω.2.1.2.2 qω.1))
  have hQ_eq : finDistMap Pt (fun qω => ((Ui qω.1 qω.2, code.enc qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) =
      auxBcJoint ch P_UX :=
    bc3_timeshare_eq_auxBcJoint hn le_rfl hM₁ hM₂ ch code.toBC3 Ui (fun k => (eU.symm k).1) hUi_proj hUi_indep
  have hsum2 : rvMutualInfo P (fun ω => ω.1.2.2) (fun ω => fun j => (ω.2 j).2) ≤
      ∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => (ω.2 i).2) := by
    rw [rvMutualInfo_eq_condMutualInfo_unit P (fun ω => ω.1.2.2) _,
      rvCondMutualInfo_seq_chain P (fun ω => ω.1.2.2) (fun ω => fun j => (ω.2 j).2) (fun _ => ())]
    exact Finset.sum_le_sum fun i _ => rvCondMutualInfo_le_of_proj P (fun ω => ω.1.2.2) (fun ω => (ω.2 i).2)
      (fun ω => (prefMask (fun j => (ω.2 j).2) i.1, ())) (Ui i)
      (fun k => ((eU.symm k).2.1, ((eU.symm k).2.2, ()))) (fun ω => by simp [Ui])
  have hts2 := bc3_ts_mi ch P Ui (fun m i => code.enc m.2.1 m.2.2 i) P_UX hQ_eq Ui id (fun _ _ => rfl)
    (fun k => (eU.symm k).1) hUi_proj Prod.snd
  have hsum1 : rvCondMutualInfo P (fun ω => ω.1.2.1) (fun ω => ω.2) (fun ω => ω.1.2.2) ≤
      ∑ i : Fin n, rvCondMutualInfo P (fun ω => code.enc ω.1.2.1 ω.1.2.2 i) (fun ω => (ω.2 i).1) (Ui i) := by
    rw [rvCondMutualInfo_seq_chain P (fun ω => ω.1.2.1) (fun ω => ω.2) (fun ω => ω.1.2.2)]
    let ePref := Fintype.equivFin (Fin n → Option (Y₁ × Y₂))
    let ePref2 := Fintype.equivFin (Fin n → Option Y₂)
    let eY := Fintype.equivFin (Y₁ × Y₂)
    refine Finset.sum_le_sum fun i _ => ?_
    have hmem0 := bc3_cond_memoryless_given_msg le_rfl hM₁ hM₂ ch code.toBC3 i
      (fun y => ePref (prefMask y i.1)) eY (fun _ => ())
      (fun y y' hj => congrArg ePref (by
        funext j; simp only [prefMask]; split_ifs with hlt
        · exact congrArg some (hj j (fun heq => by subst heq; omega))
        · rfl)) (fun _ _ _ => rfl)
    have hle_joint : rvCondMutualInfo P (fun ω => ω.1.2.1) (fun ω => ω.2 i) (fun ω => (prefMask ω.2 i.1, ω.1.2.2)) ≤
        rvCondMutualInfo P (fun ω => code.enc ω.1.2.1 ω.1.2.2 i) (fun ω => ω.2 i) (Ui i) := by
      have hcond_drop : rvCondEntropy P (fun ω => ω.2 i) (fun ω => (prefMask ω.2 i.1, ω.1.2.2)) ≤
          rvCondEntropy P (fun ω => ω.2 i) (Ui i) := by
        have h1 := rvCondEntropy_pair_le P (fun ω => eY (ω.2 i)) (fun ω => (ePref (prefMask ω.2 i.1), ω.1.2.2)) (Ui i)
        have hsame : ∀ a b : (Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂),
            ((ePref (prefMask a.2 i.1), a.1.2.2), Ui i a) = ((ePref (prefMask b.2 i.1), b.1.2.2), Ui i b) ↔
            (prefMask a.2 i.1, a.1.2.2) = (prefMask b.2 i.1, b.1.2.2) := by
          intro a b
          refine ⟨fun h => Prod.ext (ePref.injective (Prod.mk.inj (Prod.mk.inj h).1).1)
              (Prod.mk.inj (Prod.mk.inj h).1).2,
            fun h => Prod.ext (Prod.ext (congrArg ePref (Prod.mk.inj h).1) (Prod.mk.inj h).2) ?_⟩
          dsimp only [Ui]; congr 1; refine Prod.ext rfl (Prod.ext (Prod.mk.inj h).2 ?_)
          funext j; simp only [prefMask]; split_ifs with hlt
          · have hj := congrFun (Prod.mk.inj h).1 j
            simp only [prefMask, hlt, ↓reduceIte] at hj; exact congrArg (Option.map Prod.snd) hj
          · rfl
        unfold rvCondEntropy at h1 ⊢
        have hs1 := rvEntropy_eq_of_same_fibers P
          (fun ω => (eY (ω.2 i), ((ePref (prefMask ω.2 i.1), ω.1.2.2), Ui i ω)))
          (fun ω => (ω.2 i, (prefMask ω.2 i.1, ω.1.2.2)))
          (fun a b => by simp only [Prod.mk.injEq, eY.injective.eq_iff, hsame a b])
        have hs2 := rvEntropy_eq_of_same_fibers P (fun ω => ((ePref (prefMask ω.2 i.1), ω.1.2.2), Ui i ω))
          (fun ω => (prefMask ω.2 i.1, ω.1.2.2)) hsame
        have hs3 := rvEntropy_eq_of_same_fibers P (fun ω => (eY (ω.2 i), Ui i ω)) (fun ω => (ω.2 i, Ui i ω))
          (fun _ _ => by simp only [Prod.mk.injEq, eY.injective.eq_iff])
        linarith
      let eM := Fintype.equivFin (Fin 1 × Fin M₁ × Fin M₂)
      let eMUi := Fintype.equivFin ((Fin 1 × Fin M₁ × Fin M₂) × Fin K)
      have hmarkov_MX : rvCondMutualInfo P (fun ω => eM ω.1) (fun ω => eY (ω.2 i))
          (fun ω => (code.enc ω.1.2.1 ω.1.2.2 i, Ui i ω)) = 0 := by
        let Ai := fun ω : (Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) => eMUi (ω.1, Ui i ω)
        have hAi : finDistMap P (fun ω => ((Ai ω, code.enc ω.1.2.1 ω.1.2.2 i), ω.2 i)) =
            auxBcJoint ch (finDistMap P (fun ω => (Ai ω, code.enc ω.1.2.1 ω.1.2.2 i))) :=
          bc3_coord_eq_auxBcJoint le_rfl hM₁ hM₂ ch code.toBC3 i Ai
            (fun m y y' hj => congrArg eMUi (Prod.ext rfl (hUi_indep i m y y' hj)))
        let Q0 := auxBcJoint ch (finDistMap P (fun ω => (Ai ω, code.enc ω.1.2.1 ω.1.2.2 i)))
        have hzero : rvCondMutualInfo Q0 (fun t => eM (eMUi.symm t.1.1).1)
            (fun t => eY t.2) (fun t => (t.1.2, (eMUi.symm t.1.1).2)) = 0 := by
          have h0 := (rvCondMutualInfo_eq_zero_iff _ _ _ _).mpr
            (auxBcJoint_markov ch (finDistMap P (fun ω => (Ai ω, code.enc ω.1.2.1 ω.1.2.2 i))))
          have hnn1 := rvCondMutualInfo_nonneg Q0 (fun t => eM (eMUi.symm t.1.1).1)
            (fun t => eY t.2) (fun t => (t.1.2, (eMUi.symm t.1.1).2))
          have hnn2 := rvCondMutualInfo_nonneg Q0 (fun t => (eMUi.symm t.1.1).2) (fun t => eY t.2) (fun t => t.1.2)
          unfold rvCondMutualInfo at h0 hnn1 hnn2 ⊢
          have hpair_iff : ∀ u v : Fin (Fintype.card ((Fin 1 × Fin M₁ × Fin M₂) × Fin K)),
              u = v ↔ eM (eMUi.symm u).1 = eM (eMUi.symm v).1 ∧ (eMUi.symm u).2 = (eMUi.symm v).2 := by
            intro u v; rw [eM.injective.eq_iff, ← Prod.ext_iff, eMUi.symm.injective.eq_iff]
          have fA : rvEntropy Q0 (fun t => (t.1.1, t.1.2)) =
              rvEntropy Q0 (fun t => (eM (eMUi.symm t.1.1).1, (t.1.2, (eMUi.symm t.1.1).2))) :=
            rvEntropy_eq_of_same_fibers Q0 _ _ fun a b => by simp only [Prod.mk.injEq, hpair_iff a.1.1 b.1.1]; tauto
          have fB : rvEntropy Q0 (fun t => (t.1.1, t.2, t.1.2)) =
              rvEntropy Q0 (fun t => (eM (eMUi.symm t.1.1).1, eY t.2, (t.1.2, (eMUi.symm t.1.1).2))) :=
            rvEntropy_eq_of_same_fibers Q0 _ _ fun a b => by
              simp only [Prod.mk.injEq, eY.injective.eq_iff, hpair_iff a.1.1 b.1.1]; tauto
          have fC : rvEntropy Q0 (fun t => ((eMUi.symm t.1.1).2, t.1.2)) =
              rvEntropy Q0 (fun t => (t.1.2, (eMUi.symm t.1.1).2)) :=
            rvEntropy_eq_of_same_fibers Q0 _ _ fun _ _ => by simp [and_comm]
          have fD : rvEntropy Q0 (fun t => ((eMUi.symm t.1.1).2, eY t.2, t.1.2)) =
              rvEntropy Q0 (fun t => (eY t.2, (t.1.2, (eMUi.symm t.1.1).2))) :=
            rvEntropy_eq_of_same_fibers Q0 _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
          have fE : rvEntropy Q0 (fun t => (t.2, t.1.2)) = rvEntropy Q0 (fun t => (eY t.2, t.1.2)) :=
            rvEntropy_eq_of_same_fibers Q0 _ _ fun _ _ => by simp only [Prod.mk.injEq, eY.injective.eq_iff]
          linarith
        have hpull := rvCondMutualInfo_eq_of_finDistMap_eq P Q0
          (fun ω => ((Ai ω, code.enc ω.1.2.1 ω.1.2.2 i), ω.2 i)) id (by rw [finDistMap_id]; exact hAi)
          (fun t => eM (eMUi.symm t.1.1).1) (fun t => eY t.2) (fun t => (t.1.2, (eMUi.symm t.1.1).2))
        dsimp only [Function.comp_def, id, Ai] at hpull; simp only [Equiv.symm_apply_apply] at hpull
        exact hpull.trans hzero
      have hmem_ui := bc3_cond_memoryless_given_msg le_rfl hM₁ hM₂ ch code.toBC3 i
        (fun y => ePref2 (prefMask (fun j => (y j).2) i.1)) eY (fun _ => ())
        (fun y y' hj => congrArg ePref2 (by
          funext j; simp only [prefMask]; split_ifs with hlt
          · exact congrArg (some ∘ Prod.snd) (hj j (fun heq => by subst heq; omega))
          · rfl)) (fun _ _ _ => rfl)
      have hlhs_flat := rvCondMutualInfo_congr_equiv P (fun ω => ω.1.2.1) (fun ω => ω.1.2.1)
        (fun ω => ω.2 i) (fun ω => eY (ω.2 i)) (fun ω => (prefMask ω.2 i.1, ω.1.2.2))
        (fun ω => (ePref (prefMask ω.2 i.1), ω.1.2.2)) (fun _ _ => Iff.rfl)
        (fun _ _ => eY.injective.eq_iff.symm) (fun _ _ => by simp only [Prod.mk.injEq, ePref.injective.eq_iff])
      rw [hlhs_flat]; unfold rvCondMutualInfo at hmem0 hmem_ui hmarkov_MX ⊢; unfold rvCondEntropy at hcond_drop
      have h0eq : ∀ ω : (Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂),
          ω.1.1 = ⟨0, Nat.zero_lt_one⟩ := fun _ => Subsingleton.elim _ _
      have g0a : rvEntropy P (fun ω => (eY (ω.2 i), (ePref (prefMask ω.2 i.1), ω.1.2.2))) =
          rvEntropy P (fun ω => (ω.2 i, (prefMask ω.2 i.1, ω.1.2.2))) :=
        rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by
          simp only [Prod.mk.injEq, eY.injective.eq_iff, ePref.injective.eq_iff]
      have g0b : rvEntropy P (fun ω => (ePref (prefMask ω.2 i.1), ω.1.2.2)) =
          rvEntropy P (fun ω => (prefMask ω.2 i.1, ω.1.2.2)) :=
        rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq, ePref.injective.eq_iff]
      have g1 : rvEntropy P (fun ω => (ω.1.2.1, (ePref (prefMask ω.2 i.1), ω.1.2.2))) =
          rvEntropy P (fun ω => (ePref (prefMask ω.2 i.1), (ω.1, ()))) :=
        rvEntropy_eq_of_same_fibers P _ _ fun a b => by simp only [Prod.ext_iff, h0eq a, h0eq b]; tauto
      have g2 : rvEntropy P (fun ω => (ω.1.2.1, eY (ω.2 i), (ePref (prefMask ω.2 i.1), ω.1.2.2))) =
          rvEntropy P (fun ω => (ePref (prefMask ω.2 i.1), eY (ω.2 i), (ω.1, ()))) :=
        rvEntropy_eq_of_same_fibers P _ _ fun a b => by simp only [Prod.ext_iff, h0eq a, h0eq b]; tauto
      have hUfib : ∀ a b : (Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂),
          (eM a.1, (code.enc a.1.2.1 a.1.2.2 i, Ui i a)) = (eM b.1, (code.enc b.1.2.1 b.1.2.2 i, Ui i b)) ↔
          (ePref2 (prefMask (fun j => (a.2 j).2) i.1), (a.1, ())) =
            (ePref2 (prefMask (fun j => (b.2 j).2) i.1), (b.1, ())) := fun a b => by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hm : a.1 = b.1 := eM.injective (Prod.mk.inj h).1
          have hp : prefMask (fun j => (a.2 j).2) i.1 = prefMask (fun j => (b.2 j).2) i.1 :=
            (Prod.mk.inj (Prod.mk.inj (eU.injective (Prod.mk.inj (Prod.mk.inj h).2).2)).2).2
          exact Prod.ext (congrArg ePref2 hp) (Prod.ext hm rfl)
        · have hm : a.1 = b.1 := (Prod.mk.inj (Prod.mk.inj h).2).1
          have hp : prefMask (fun j => (a.2 j).2) i.1 = prefMask (fun j => (b.2 j).2) i.1 :=
            ePref2.injective (Prod.mk.inj h).1
          refine Prod.ext (congrArg eM hm) (Prod.ext (by rw [hm]) ?_); dsimp only [Ui]; rw [hm, hp]
      have g3 : rvEntropy P (fun ω => (eM ω.1, (code.enc ω.1.2.1 ω.1.2.2 i, Ui i ω))) =
          rvEntropy P (fun ω => (ePref2 (prefMask (fun j => (ω.2 j).2) i.1), (ω.1, ()))) :=
        rvEntropy_eq_of_same_fibers P _ _ hUfib
      have g4 : rvEntropy P (fun ω => (eM ω.1, eY (ω.2 i), (code.enc ω.1.2.1 ω.1.2.2 i, Ui i ω))) =
          rvEntropy P (fun ω => (ePref2 (prefMask (fun j => (ω.2 j).2) i.1), eY (ω.2 i), (ω.1, ()))) :=
        rvEntropy_eq_of_same_fibers P _ _ fun a b =>
          ⟨fun h => let h' := (hUfib a b).mp (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
            Prod.ext (Prod.mk.inj h').1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h').2),
           fun h => let h' := (hUfib a b).mpr (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
            Prod.ext (Prod.mk.inj h').1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h').2)⟩
      have g7 : rvEntropy P (fun ω => (eY (ω.2 i), (code.enc ω.1.2.1 ω.1.2.2 i, Ui i ω))) =
          rvEntropy P (fun ω => (code.enc ω.1.2.1 ω.1.2.2 i, ω.2 i, Ui i ω)) :=
        rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq, eY.injective.eq_iff]; tauto
      linarith
    have hpd_i : rvCondMutualInfo P (fun ω => code.enc ω.1.2.1 ω.1.2.2 i) (fun ω => ω.2 i) (Ui i) =
        rvCondMutualInfo P (fun ω => code.enc ω.1.2.1 ω.1.2.2 i) (fun ω => (ω.2 i).1) (Ui i) := by
      let P_UXi := finDistMap P (fun ω => (Ui i ω, code.enc ω.1.2.1 ω.1.2.2 i))
      have hci : finDistMap P (fun ω => ((Ui i ω, code.enc ω.1.2.1 ω.1.2.2 i), ω.2 i)) = auxBcJoint ch P_UXi :=
        bc3_coord_eq_auxBcJoint le_rfl hM₁ hM₂ ch code.toBC3 i (Ui i) (hUi_indep i)
      let Q1 := auxBcJoint ch P_UXi
      have h0_ux : rvCondMutualInfo Q1 (fun t => t.1) (fun t => t.2.2) (fun t => t.2.1) = 0 :=
        (rvCondMutualInfo_eq_zero_iff _ _ _ _).mpr (physDegraded_fn_markov hpd P_UXi id)
      have h0_x : rvCondMutualInfo Q1 (fun t => t.1.2) (fun t => t.2.2) (fun t => (t.2.1, t.1.1)) = 0 := by
        have hnn1 := rvCondMutualInfo_nonneg Q1 (fun t => t.1.2) (fun t => t.2.2) (fun t => (t.2.1, t.1.1))
        have hnn2 := rvCondMutualInfo_nonneg Q1 (fun t => t.1.1) (fun t => t.2.2) (fun t => t.2.1)
        unfold rvCondMutualInfo at h0_ux hnn1 hnn2 ⊢
        have r1 : rvEntropy Q1 (fun t => (t.1, t.2.1)) = rvEntropy Q1 (fun t => (t.1.2, (t.2.1, t.1.1))) :=
          rvEntropy_eq_of_same_fibers Q1 _ _ fun _ _ => by simp only [Prod.ext_iff]; tauto
        have r2 : rvEntropy Q1 (fun t => (t.1, t.2.2, t.2.1)) =
            rvEntropy Q1 (fun t => (t.1.2, t.2.2, (t.2.1, t.1.1))) :=
          rvEntropy_eq_of_same_fibers Q1 _ _ fun _ _ => by simp only [Prod.ext_iff]; tauto
        have r3 : rvEntropy Q1 (fun t => (t.1.1, t.2.1)) = rvEntropy Q1 (fun t => (t.2.1, t.1.1)) :=
          rvEntropy_eq_of_same_fibers Q1 _ _ fun _ _ => by simp [and_comm]
        have r4 : rvEntropy Q1 (fun t => (t.1.1, t.2.2, t.2.1)) = rvEntropy Q1 (fun t => (t.2.2, (t.2.1, t.1.1))) :=
          rvEntropy_eq_of_same_fibers Q1 _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
        linarith
      have hchain_q := rvCondMutualInfo_chain_right Q1 (fun t => t.1.2)
        (fun t => t.2.2) (fun t => t.2.1) (fun t => t.1.1)
      have hpair_q : rvCondMutualInfo Q1 (fun t => t.1.2) (fun t => t.2) (fun t => t.1.1) =
          rvCondMutualInfo Q1 (fun t => t.1.2) (fun t => t.2.1) (fun t => t.1.1) := by
        unfold rvCondMutualInfo at hchain_q h0_x ⊢
        have s1 : rvEntropy Q1 (fun t => ((t.2.2, t.2.1), t.1.1)) = rvEntropy Q1 (fun t => (t.2, t.1.1)) :=
          rvEntropy_eq_of_same_fibers _ _ _ fun a b =>
            ⟨fun h => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj (Prod.mk.inj h).1).1)
                (Prod.mk.inj h).2,
             fun h => Prod.ext (Prod.ext (congrArg Prod.snd (Prod.mk.inj h).1) (congrArg Prod.fst (Prod.mk.inj h).1))
                (Prod.mk.inj h).2⟩
        have s2 : rvEntropy Q1 (fun t => (t.1.2, (t.2.2, t.2.1), t.1.1)) =
            rvEntropy Q1 (fun t => (t.1.2, t.2, t.1.1)) :=
          rvEntropy_eq_of_same_fibers _ _ _ fun a b =>
            ⟨fun h => Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.ext
                (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1)
                (Prod.mk.inj (Prod.mk.inj h).2).2),
             fun h => Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.ext
                (congrArg Prod.snd (Prod.mk.inj (Prod.mk.inj h).2).1)
                (congrArg Prod.fst (Prod.mk.inj (Prod.mk.inj h).2).1)) (Prod.mk.inj (Prod.mk.inj h).2).2)⟩
        linarith
      have hp1 := rvCondMutualInfo_eq_of_finDistMap_eq P Q1 (fun ω => ((Ui i ω, code.enc ω.1.2.1 ω.1.2.2 i), ω.2 i))
        id (by rw [finDistMap_id]; exact hci) (fun t => t.1.2) (fun t => t.2) (fun t => t.1.1)
      have hp2 := rvCondMutualInfo_eq_of_finDistMap_eq P Q1 (fun ω => ((Ui i ω, code.enc ω.1.2.1 ω.1.2.2 i), ω.2 i))
        id (by rw [finDistMap_id]; exact hci) (fun t => t.1.2) (fun t => t.2.1) (fun t => t.1.1)
      exact (hp1.trans hpair_q).trans hp2.symm
    exact hle_joint.trans_eq hpd_i
  have hts1 : ((n : ℝ)⁻¹) * (∑ i : Fin n, rvCondMutualInfo P
        (fun ω => code.enc ω.1.2.1 ω.1.2.2 i) (fun ω => (ω.2 i).1) (Ui i)) =
      rvCondMutualInfo (auxBcJoint ch P_UX) (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) := by
    rw [← rvCondMutualInfo_uniform_index_cond P (fun i ω => code.enc ω.1.2.1 ω.1.2.2 i) (fun i ω => (ω.2 i).1) Ui]
    have hcond_same := rvCondMutualInfo_congr_equiv Pt (fun qω => code.enc qω.2.1.2.1 qω.2.1.2.2 qω.1)
      (fun qω => code.enc qω.2.1.2.1 qω.2.1.2.2 qω.1) (fun qω => (qω.2.2 qω.1).1) (fun qω => (qω.2.2 qω.1).1)
      (fun qω => (qω.1, Ui qω.1 qω.2)) (fun qω => Ui qω.1 qω.2) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun a b => ⟨fun h => (Prod.mk.inj h).2,
        fun h => Prod.ext (by have := congrArg (fun k => (eU.symm k).1) h; simpa [Ui] using this) h⟩)
    exact hcond_same.trans (rvCondMutualInfo_eq_of_finDistMap_eq Pt (auxBcJoint ch P_UX)
      (fun qω => ((Ui qω.1 qω.2, code.enc qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) id
      (by rw [finDistMap_id]; exact hQ_eq) (fun t => t.1.2) (fun t => t.2.1) (fun t => t.1.1))
  dsimp only [id] at hts2
  have hdiv : ∀ {a b c : ℝ}, a ≤ b + c → a / (n : ℝ) ≤ (n : ℝ)⁻¹ * b + c / (n : ℝ) := fun hab => by
    rw [div_eq_inv_mul, div_eq_inv_mul _, ← mul_add]; exact mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hn_pos.le)
  have h2_sum : Real.logb 2 (M₂ : ℝ) ≤ (∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => (ω.2 i).2)) +
      fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) := by linarith [hf2, hsum2]
  have h1_sum : Real.logb 2 (M₁ : ℝ) ≤ (∑ i : Fin n, rvCondMutualInfo P
      (fun ω => code.enc ω.1.2.1 ω.1.2.2 i) (fun ω => (ω.2 i).1) (Ui i)) +
      fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) := by linarith [hf1, hsum1]
  exact ⟨K, P_UX, hK1, (hdiv h2_sum).trans (by linarith [hts2]), (hdiv h1_sum).trans (by linarith [hts1])⟩
/-- **Cover (1972) / Bergmans (1973/1974) Stochastically Degraded Broadcast Fano Converse
(`stochDegraded_bc_fano_converse`):** Lifts `degraded_bc_fano_converse` from physically degraded to all
**stochastically degraded** broadcast channels via `isStochDegraded_iff_exists_physDegraded` and
`bcError_eq_of_sameMarginals`. -/
theorem stochDegraded_bc_fano_converse {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    {ch : DMBC X Y₁ Y₂} (hsd : IsStochDegraded ch) (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) :
    ∃ (K : ℕ) (P_UX : FinDist (Fin K × X)), 1 ≤ K ∧
      let Q := auxBcJoint ch P_UX
      Real.logb 2 (M₂ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) / (n : ℝ) ∧
      Real.logb 2 (M₁ : ℝ) / (n : ℝ) ≤ rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) +
          fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) / (n : ℝ) := by
  obtain ⟨ch', hsm, hpd'⟩ := (isStochDegraded_iff_exists_physDegraded ch).mp hsd
  obtain ⟨K, P_UX, hK1, hb2, hb1⟩ := degraded_bc_fano_converse hM₁ hM₂ hn hpd' code
  have herr := bcError_eq_of_sameMarginals hM₁ hM₂ hsm code
  have hm1 : finDistMap (auxBcJoint ch P_UX) (fun ω => (ω.1, ω.2.1)) =
      finDistMap (auxBcJoint ch' P_UX) (fun ω => (ω.1, ω.2.1)) := by
    rw [auxBcJoint_marg1, auxBcJoint_marg1, hsm.1]
  have hm2 : finDistMap (auxBcJoint ch P_UX) (fun ω => (ω.1, ω.2.2)) =
      finDistMap (auxBcJoint ch' P_UX) (fun ω => (ω.1, ω.2.2)) := by
    rw [auxBcJoint_marg2, auxBcJoint_marg2, hsm.2]
  have heq2 := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_UX) (auxBcJoint ch' P_UX)
    (fun ω => (ω.1, ω.2.2)) (fun ω => (ω.1, ω.2.2)) hm2 (fun t => t.1.1) (fun t => t.2)
  have heq1 := rvCondMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_UX) (auxBcJoint ch' P_UX)
    (fun ω => (ω.1, ω.2.1)) (fun ω => (ω.1, ω.2.1)) hm1
    (fun t => t.1.2) (fun t => t.2) (fun t => t.1.1)
  refine ⟨K, P_UX, hK1, ?_, ?_⟩
  · change Real.logb 2 (M₂ : ℝ) / (n : ℝ) ≤
      rvMutualInfo (auxBcJoint ch P_UX) ((fun t => t.1.1) ∘ fun ω => (ω.1, ω.2.2))
        ((fun t => t.2) ∘ fun ω => (ω.1, ω.2.2)) + _
    rw [heq2, herr.2]; exact hb2
  · change Real.logb 2 (M₁ : ℝ) / (n : ℝ) ≤
      rvCondMutualInfo (auxBcJoint ch P_UX) ((fun t => t.1.2) ∘ fun ω => (ω.1, ω.2.1))
        ((fun t => t.2) ∘ fun ω => (ω.1, ω.2.1)) ((fun t => t.1.1) ∘ fun ω => (ω.1, ω.2.1)) + _
    rw [heq1, herr.1]; exact hb1
/-- Multi-letter Fano decomposition for 3 independent uniform messages `(M₀, M₁, M₂)` over abstract observation
types `B₁, B₂` (avoiding `Pi`-type class synthesis during entropy algebra). -/
private theorem bc3_msg_fano_decomp {M₀ M₁ M₂ : ℕ} [Nonempty (Fin M₀)] [Nonempty (Fin M₁)] [Nonempty (Fin M₂)]
    {Ω B₁ B₂ : Type*} [Fintype Ω] [Fintype B₁] [Fintype B₂] [DecidableEq B₁] [DecidableEq B₂]
    (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (P : FinDist ((Fin M₀ × Fin M₁ × Fin M₂) × Ω))
    (hPM : finDistMap P Prod.fst = finDistProd (FinDist.uniform (Fin M₀))
        (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂))))
    (Y1s : ((Fin M₀ × Fin M₁ × Fin M₂) × Ω) → B₁)
    (Y2s : ((Fin M₀ × Fin M₁ × Fin M₂) × Ω) → B₂)
    (dec1 : B₁ → Fin M₀ × Fin M₁) (dec2 : B₂ → Fin M₀ × Fin M₂) :
    let δ₀₁ := fanoAllowance M₀ (errorProb P (fun ω => ω.1.1) (fun ω => (dec1 (Y1s ω)).1))
    let δ₀₂ := fanoAllowance M₀ (errorProb P (fun ω => ω.1.1) (fun ω => (dec2 (Y2s ω)).1))
    let δ₁ := fanoAllowance (M₀ * M₁) (errorProb P (fun ω => (ω.1.1, ω.1.2.1)) (fun ω => dec1 (Y1s ω)))
    let δ₂ := fanoAllowance (M₀ * M₂) (errorProb P (fun ω => (ω.1.1, ω.1.2.2)) (fun ω => dec2 (Y2s ω)))
    Real.logb 2 (M₀ : ℝ) ≤ rvMutualInfo P (fun ω => ω.1.1) Y1s + δ₀₁ ∧
    Real.logb 2 (M₀ : ℝ) ≤ rvMutualInfo P (fun ω => ω.1.1) Y2s + δ₀₂ ∧
    Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) ≤ rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.1)) Y1s + δ₁ ∧
    Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤ rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.2)) Y2s + δ₂ ∧
    Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤ rvMutualInfo P (fun ω => ω.1.1) Y2s +
        rvCondMutualInfo P (fun ω => ω.1.2.1) Y1s (fun ω => ω.1.1) +
        rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => (ω.1.1, ω.1.2.1)) + δ₁ + δ₂ ∧
    Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤ rvMutualInfo P (fun ω => ω.1.1) Y1s +
        rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => ω.1.1) +
        rvCondMutualInfo P (fun ω => ω.1.2.1) Y1s (fun ω => (ω.1.1, ω.1.2.2)) + δ₁ + δ₂ := by
  have hHM012 : rvEntropy P Prod.fst = Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ) := by
    unfold rvEntropy; rw [hPM, shannonEntropy_prod, shannonEntropy_prod, shannonEntropy_uniform,
      shannonEntropy_uniform, shannonEntropy_uniform, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    ring
  have hHM0 : rvEntropy P (fun ω => ω.1.1) = Real.logb 2 (M₀ : ℝ) := by
    unfold rvEntropy; rw [show (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × Ω => ω.1.1) =
        Prod.fst ∘ Prod.fst from rfl, ← finDistMap_comp, hPM, finDistMap_prod_fst,
      shannonEntropy_uniform, Fintype.card_fin]
  have hHM01 : rvEntropy P (fun ω => (ω.1.1, ω.1.2.1)) = Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) := by
    have hmap01 : finDistMap P (fun ω => (ω.1.1, ω.1.2.1)) =
        finDistProd (FinDist.uniform (Fin M₀)) (FinDist.uniform (Fin M₁)) := by
      apply finDist_eq_of_prob_eq; funext ⟨m₀, m₁⟩
      rw [show (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × Ω => (ω.1.1, ω.1.2.1)) =
          (fun m : Fin M₀ × Fin M₁ × Fin M₂ => (m.1, m.2.1)) ∘ Prod.fst from rfl,
        ← finDistMap_comp, hPM, finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single m₀]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single m₁]
        · simp only [↓reduceIte, finDistProd_prob]
          rw [← Finset.mul_sum, ← Finset.mul_sum, (FinDist.uniform (Fin M₂)).sum_one, mul_one]
        · intro m₁' _ hne; refine Finset.sum_eq_zero fun m₂ _ => by simp [Prod.mk.injEq, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro m₀' _ hne; refine Finset.sum_eq_zero fun m₁₂ _ => by simp [Prod.mk.injEq, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    unfold rvEntropy; rw [hmap01, shannonEntropy_prod, shannonEntropy_uniform, shannonEntropy_uniform,
      Fintype.card_fin, Fintype.card_fin]
  have hHM02 : rvEntropy P (fun ω => (ω.1.1, ω.1.2.2)) = Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₂ : ℝ) := by
    have hmap02 : finDistMap P (fun ω => (ω.1.1, ω.1.2.2)) =
        finDistProd (FinDist.uniform (Fin M₀)) (FinDist.uniform (Fin M₂)) := by
      apply finDist_eq_of_prob_eq; funext ⟨m₀, m₂⟩
      rw [show (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × Ω => (ω.1.1, ω.1.2.2)) =
          (fun m : Fin M₀ × Fin M₁ × Fin M₂ => (m.1, m.2.2)) ∘ Prod.fst from rfl,
        ← finDistMap_comp, hPM, finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single m₀]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m₂]
        · simp only [↓reduceIte, finDistProd_prob]
          calc ∑ m₁ : Fin M₁, (FinDist.uniform (Fin M₀)).prob m₀ *
                ((FinDist.uniform (Fin M₁)).prob m₁ * (FinDist.uniform (Fin M₂)).prob m₂)
              = ((FinDist.uniform (Fin M₀)).prob m₀ * (FinDist.uniform (Fin M₂)).prob m₂) *
                ∑ m₁ : Fin M₁, (FinDist.uniform (Fin M₁)).prob m₁ := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [(FinDist.uniform (Fin M₁)).sum_one, mul_one]
        · intro m₂' _ hne; refine Finset.sum_eq_zero fun m₁ _ => by simp [Prod.mk.injEq, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro m₀' _ hne; refine Finset.sum_eq_zero fun m₁₂ _ => by simp [Prod.mk.injEq, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    unfold rvEntropy; rw [hmap02, shannonEntropy_prod, shannonEntropy_uniform, shannonEntropy_uniform,
      Fintype.card_fin, Fintype.card_fin]
  have hf01 : rvCondEntropy P (fun ω => ω.1.1) Y1s ≤
      fanoAllowance M₀ (errorProb P (fun ω => ω.1.1) (fun ω => (dec1 (Y1s ω)).1)) := by
    have h := fano_bound_of_pos_card (by simpa using hM₀ : 1 ≤ Fintype.card (Fin M₀))
      P (fun ω => ω.1.1) Y1s (fun y₁ => (dec1 y₁).1)
    simp only [Fintype.card_fin] at h; exact h
  have hf02 : rvCondEntropy P (fun ω => ω.1.1) Y2s ≤
      fanoAllowance M₀ (errorProb P (fun ω => ω.1.1) (fun ω => (dec2 (Y2s ω)).1)) := by
    have h := fano_bound_of_pos_card (by simpa using hM₀ : 1 ≤ Fintype.card (Fin M₀))
      P (fun ω => ω.1.1) Y2s (fun y₂ => (dec2 y₂).1)
    simp only [Fintype.card_fin] at h; exact h
  have hf1 : rvCondEntropy P (fun ω => (ω.1.1, ω.1.2.1)) Y1s ≤
      fanoAllowance (M₀ * M₁) (errorProb P (fun ω => (ω.1.1, ω.1.2.1)) (fun ω => dec1 (Y1s ω))) := by
    have h := fano_bound_of_pos_card
      (by simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul hM₀ hM₁ :
        1 ≤ Fintype.card (Fin M₀ × Fin M₁))
      P (fun ω => (ω.1.1, ω.1.2.1)) Y1s dec1
    simp only [Fintype.card_prod, Fintype.card_fin] at h; exact h
  have hf2 : rvCondEntropy P (fun ω => (ω.1.1, ω.1.2.2)) Y2s ≤
      fanoAllowance (M₀ * M₂) (errorProb P (fun ω => (ω.1.1, ω.1.2.2)) (fun ω => dec2 (Y2s ω))) := by
    have h := fano_bound_of_pos_card
      (by simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul hM₀ hM₂ :
        1 ≤ Fintype.card (Fin M₀ × Fin M₂))
      P (fun ω => (ω.1.1, ω.1.2.2)) Y2s dec2
    simp only [Fintype.card_prod, Fintype.card_fin] at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rvMutualInfo; unfold rvCondEntropy at hf01
    have hs := rvEntropy_eq_of_same_fibers P (fun ω => (ω.1.1, Y1s ω)) (fun ω => (Y1s ω, ω.1.1))
      (fun _ _ => by simp [and_comm])
    linarith [hHM0, hf01, hs]
  · unfold rvMutualInfo; unfold rvCondEntropy at hf02
    have hs := rvEntropy_eq_of_same_fibers P (fun ω => (ω.1.1, Y2s ω)) (fun ω => (Y2s ω, ω.1.1))
      (fun _ _ => by simp [and_comm])
    linarith [hHM0, hf02, hs]
  · unfold rvMutualInfo; unfold rvCondEntropy at hf1
    have hs := rvEntropy_eq_of_same_fibers P (fun ω => ((ω.1.1, ω.1.2.1), Y1s ω)) (fun ω => (Y1s ω, (ω.1.1, ω.1.2.1)))
      (fun _ _ => by simp [and_comm])
    linarith [hHM01, hf1, hs]
  · unfold rvMutualInfo; unfold rvCondEntropy at hf2
    have hs := rvEntropy_eq_of_same_fibers P (fun ω => ((ω.1.1, ω.1.2.2), Y2s ω)) (fun ω => (Y2s ω, (ω.1.1, ω.1.2.2)))
      (fun _ _ => by simp [and_comm])
    linarith [hHM02, hf2, hs]
  · have hce_m2 := rvCondEntropy_pair_le P (fun ω => ω.1.2.2) (fun ω => ω.1.2.1) (fun ω => (ω.1.1, Y2s ω))
    have href1 : rvEntropy P Y1s ≤ rvEntropy P (fun ω => (Y1s ω, ω.1.1)) :=
      rvEntropy_le_of_refines P _ _ fun _ _ h => (Prod.mk.inj h).1
    unfold rvCondEntropy at hf1 hf2 hce_m2; unfold rvMutualInfo rvCondMutualInfo; dsimp only at hf1 hf2 hce_m2 ⊢
    have s0 : rvEntropy P (fun ω => (ω.1.2.1, ω.1.1)) = rvEntropy P (fun ω => (ω.1.1, ω.1.2.1)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
    have s1 : rvEntropy P (fun ω => ((ω.1.1, ω.1.2.1), Y1s ω)) = rvEntropy P (fun ω => (ω.1.2.1, Y1s ω, ω.1.1)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have s2 : rvEntropy P (fun ω => (Y1s ω, ω.1.1)) = rvEntropy P (fun ω => (ω.1.1, Y1s ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
    have s3 : rvEntropy P (fun ω => ((ω.1.1, ω.1.2.2), Y2s ω)) = rvEntropy P (fun ω => (ω.1.2.2, (ω.1.1, Y2s ω))) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have s4 : rvEntropy P (fun ω => (ω.1.2.2, (ω.1.2.1, (ω.1.1, Y2s ω)))) =
        rvEntropy P (fun ω => (ω.1.2.2, Y2s ω, (ω.1.1, ω.1.2.1))) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have s5 : rvEntropy P (fun ω => (ω.1.2.1, (ω.1.1, Y2s ω))) = rvEntropy P (fun ω => (Y2s ω, (ω.1.1, ω.1.2.1))) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have s6 : rvEntropy P (fun ω => (ω.1.2.2, (ω.1.1, ω.1.2.1))) = rvEntropy P Prod.fst :=
      rvEntropy_eq_of_same_fibers P _ _ fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ => by
        simp only [Prod.mk.injEq]; tauto
    linarith [hHM012, hf1, hf2, hce_m2, href1, s0, s1, s2, s3, s4, s5, s6]
  · have hce_m1 := rvCondEntropy_pair_le P (fun ω => ω.1.2.1) (fun ω => ω.1.2.2) (fun ω => (ω.1.1, Y1s ω))
    have href2 : rvEntropy P Y2s ≤ rvEntropy P (fun ω => (Y2s ω, ω.1.1)) :=
      rvEntropy_le_of_refines P _ _ fun _ _ h => (Prod.mk.inj h).1
    unfold rvCondEntropy at hf1 hf2 hce_m1; unfold rvMutualInfo rvCondMutualInfo; dsimp only at hf1 hf2 hce_m1 ⊢
    have s0 : rvEntropy P (fun ω => (ω.1.2.2, ω.1.1)) = rvEntropy P (fun ω => (ω.1.1, ω.1.2.2)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
    have s1 : rvEntropy P (fun ω => ((ω.1.1, ω.1.2.2), Y2s ω)) = rvEntropy P (fun ω => (ω.1.2.2, Y2s ω, ω.1.1)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have s2 : rvEntropy P (fun ω => (Y2s ω, ω.1.1)) = rvEntropy P (fun ω => (ω.1.1, Y2s ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
    have s3 : rvEntropy P (fun ω => ((ω.1.1, ω.1.2.1), Y1s ω)) = rvEntropy P (fun ω => (ω.1.2.1, (ω.1.1, Y1s ω))) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have s4 : rvEntropy P (fun ω => (ω.1.2.1, (ω.1.2.2, (ω.1.1, Y1s ω)))) =
        rvEntropy P (fun ω => (ω.1.2.1, Y1s ω, (ω.1.1, ω.1.2.2))) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have s5 : rvEntropy P (fun ω => (ω.1.2.2, (ω.1.1, Y1s ω))) = rvEntropy P (fun ω => (Y1s ω, (ω.1.1, ω.1.2.2))) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have s6 : rvEntropy P (fun ω => (ω.1.2.1, (ω.1.1, ω.1.2.2))) = rvEntropy P Prod.fst :=
      rvEntropy_eq_of_same_fibers P _ _ fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ => by
        simp only [Prod.mk.injEq]; tauto
    linarith [hHM012, hf1, hf2, hce_m1, href2, s0, s1, s2, s3, s4, s5, s6]
/-- Single-direction Csiszár-sum UVW telescoping (`1 -> 2`) for `nair_el_gamal_uvw_fano_converse`. -/
private theorem bc3_uvw_sum12 {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq Y₁] [DecidableEq Y₂]
    {M₀ M₁ M₂ n Kw Ku Kv : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n)
    (P : FinDist ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)))
    (hP : P = bc3BlockJoint hM₀ hM₁ hM₂ ch code)
    (Wi : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Kw)
    (Ui : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Ku)
    (Vi : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Kv)
    (hWi_fib : ∀ i a b, Wi i a = Wi i b ↔
      a.1.1 = b.1.1 ∧ prefMask (fun j => (a.2 j).1) i.1 = prefMask (fun j => (b.2 j).1) i.1 ∧
      suffMask (fun j => (a.2 j).2) (i.1 + 1) = suffMask (fun j => (b.2 j).2) (i.1 + 1))
    (hUi_fib : ∀ i a b, Ui i a = Ui i b ↔ (a.1.2.1, Wi i a) = (b.1.2.1, Wi i b))
    (hVi_fib : ∀ i a b, Vi i a = Vi i b ↔ (a.1.2.2, Wi i a) = (b.1.2.2, Wi i b)) :
    rvMutualInfo P (fun ω => ω.1.1) (fun ω j => (ω.2 j).2) +
      rvCondMutualInfo P (fun ω => ω.1.2.1) (fun ω j => (ω.2 j).1) (fun ω => ω.1.1) +
      rvCondMutualInfo P (fun ω => ω.1.2.2) (fun ω j => (ω.2 j).2) (fun ω => (ω.1.1, ω.1.2.1)) ≤
    ∑ i : Fin n, (rvMutualInfo P (Wi i) (fun ω => (ω.2 i).2) + rvCondMutualInfo P (Ui i) (fun ω => (ω.2 i).1) (Wi i) +
      rvCondMutualInfo P (Vi i) (fun ω => (ω.2 i).2) (Ui i)) := by
  rw [rvMutualInfo_eq_condMutualInfo_unit P (fun ω => ω.1.1) (fun ω j => (ω.2 j).2),
    rvCondMutualInfo_seq_chain_rev P (fun ω => ω.1.1) (fun ω j => (ω.2 j).2) (fun _ => ()),
    rvCondMutualInfo_seq_chain P (fun ω => ω.1.2.1) (fun ω j => (ω.2 j).1) (fun ω => ω.1.1),
    rvCondMutualInfo_seq_chain_rev P (fun ω => ω.1.2.2) (fun ω j => (ω.2 j).2) (fun ω => (ω.1.1, ω.1.2.1))]
  have hcs0 := csiszar_sum_identity P (fun ω j => (ω.2 j).2) (fun ω j => (ω.2 j).1) (fun ω => ω.1.1)
  have hcs01 := csiszar_sum_identity P (fun ω j => (ω.2 j).2) (fun ω j => (ω.2 j).1) (fun ω => (ω.1.1, ω.1.2.1))
  have hpt : ∀ i : Fin n, rvCondMutualInfo P (fun ω => ω.1.1) (fun ω => (ω.2 i).2)
        (fun ω => (suffMask (fun j => (ω.2 j).2) (i.1 + 1), ())) +
      rvCondMutualInfo P (fun ω => ω.1.2.1) (fun ω => (ω.2 i).1)
        (fun ω => (prefMask (fun j => (ω.2 j).1) i.1, ω.1.1)) +
      rvCondMutualInfo P (fun ω => ω.1.2.2) (fun ω => (ω.2 i).2)
        (fun ω => (suffMask (fun j => (ω.2 j).2) (i.1 + 1), (ω.1.1, ω.1.2.1))) +
      (rvCondMutualInfo P (fun ω => prefMask (fun j => (ω.2 j).1) i.1) (fun ω => (ω.2 i).2)
        (fun ω => (suffMask (fun j => (ω.2 j).2) (i.1 + 1), ω.1.1)) -
       rvCondMutualInfo P (fun ω => suffMask (fun j => (ω.2 j).2) (i.1 + 1)) (fun ω => (ω.2 i).1)
        (fun ω => (prefMask (fun j => (ω.2 j).1) i.1, ω.1.1))) +
      (rvCondMutualInfo P (fun ω => suffMask (fun j => (ω.2 j).2) (i.1 + 1)) (fun ω => (ω.2 i).1)
        (fun ω => (prefMask (fun j => (ω.2 j).1) i.1, (ω.1.1, ω.1.2.1))) -
       rvCondMutualInfo P (fun ω => prefMask (fun j => (ω.2 j).1) i.1) (fun ω => (ω.2 i).2)
        (fun ω => (suffMask (fun j => (ω.2 j).2) (i.1 + 1), (ω.1.1, ω.1.2.1)))) ≤
      rvMutualInfo P (Wi i) (fun ω => (ω.2 i).2) + rvCondMutualInfo P (Ui i) (fun ω => (ω.2 i).1) (Wi i) +
        rvCondMutualInfo P (Vi i) (fun ω => (ω.2 i).2) (Ui i) := by
    intro i
    have hm_flat : rvCondMutualInfo P (fun ω => prefMask (fun j => (ω.2 j).1) i.1) (fun ω => (ω.2 i).2)
        (fun ω => (ω.1, suffMask (fun j => (ω.2 j).2) (i.1 + 1))) = 0 := by
      rw [hP]; exact bc3_cond_memoryless_given_msg hM₀ hM₁ hM₂ ch code i
        (fun y => prefMask (fun j => (y j).1) i.1) Prod.snd (fun y => suffMask (fun j => (y j).2) (i.1 + 1))
        (fun y y' hj => funext fun j => by
          simp only [prefMask]; split_ifs with hlt
          · exact congrArg (some ∘ Prod.fst) (hj j (fun heq => by subst heq; omega))
          · rfl)
        (fun y y' hj => funext fun j => by
          simp only [suffMask]; split_ifs with hle
          · exact congrArg (some ∘ Prod.snd) (hj j (fun heq => by subst heq; omega))
          · rfl)
    exact uvw_coord_step P (fun ω => ω.1.1) (fun ω => ω.1.2.1) (fun ω => ω.1.2.2)
      (fun ω => prefMask (fun j => (ω.2 j).1) i.1) (fun ω => suffMask (fun j => (ω.2 j).2) (i.1 + 1))
      (fun ω => (ω.2 i).1) (fun ω => (ω.2 i).2) (Wi i) (Ui i) (Vi i)
      (fun a b => (hWi_fib i a b).trans (by simp only [Prod.mk.injEq])) (hUi_fib i) (hVi_fib i) hm_flat
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_pt ⊢; linarith [hcs0, hcs01, hsum_pt]
/-- Symmetric Csiszár-sum UVW telescoping (`2 -> 1`) for `nair_el_gamal_uvw_fano_converse`. -/
private theorem bc3_uvw_sum21 {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq Y₁] [DecidableEq Y₂]
    {M₀ M₁ M₂ n Kw Ku Kv : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n)
    (P : FinDist ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)))
    (hP : P = bc3BlockJoint hM₀ hM₁ hM₂ ch code)
    (Wi : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Kw)
    (Ui : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Ku)
    (Vi : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Kv)
    (hWi_fib : ∀ i a b, Wi i a = Wi i b ↔ a.1.1 = b.1.1 ∧ suffMask (fun j => (a.2 j).2) (i.1 + 1) =
        suffMask (fun j => (b.2 j).2) (i.1 + 1) ∧
      prefMask (fun j => (a.2 j).1) i.1 = prefMask (fun j => (b.2 j).1) i.1)
    (hVi_fib : ∀ i a b, Vi i a = Vi i b ↔ (a.1.2.2, Wi i a) = (b.1.2.2, Wi i b))
    (hUi_fib : ∀ i a b, Ui i a = Ui i b ↔ (a.1.2.1, Wi i a) = (b.1.2.1, Wi i b)) :
    rvMutualInfo P (fun ω => ω.1.1) (fun ω j => (ω.2 j).1) +
      rvCondMutualInfo P (fun ω => ω.1.2.2) (fun ω j => (ω.2 j).2) (fun ω => ω.1.1) +
      rvCondMutualInfo P (fun ω => ω.1.2.1) (fun ω j => (ω.2 j).1) (fun ω => (ω.1.1, ω.1.2.2)) ≤
    ∑ i : Fin n, (rvMutualInfo P (Wi i) (fun ω => (ω.2 i).1) + rvCondMutualInfo P (Vi i) (fun ω => (ω.2 i).2) (Wi i) +
      rvCondMutualInfo P (Ui i) (fun ω => (ω.2 i).1) (Vi i)) := by
  rw [rvMutualInfo_eq_condMutualInfo_unit P (fun ω => ω.1.1) (fun ω j => (ω.2 j).1),
    rvCondMutualInfo_seq_chain P (fun ω => ω.1.1) (fun ω j => (ω.2 j).1) (fun _ => ()),
    rvCondMutualInfo_seq_chain_rev P (fun ω => ω.1.2.2) (fun ω j => (ω.2 j).2) (fun ω => ω.1.1),
    rvCondMutualInfo_seq_chain P (fun ω => ω.1.2.1) (fun ω j => (ω.2 j).1) (fun ω => (ω.1.1, ω.1.2.2))]
  have hcs0 := csiszar_sum_identity P (fun ω j => (ω.2 j).2) (fun ω j => (ω.2 j).1) (fun ω => ω.1.1)
  have hcs02 := csiszar_sum_identity P (fun ω j => (ω.2 j).2) (fun ω j => (ω.2 j).1) (fun ω => (ω.1.1, ω.1.2.2))
  have hpt : ∀ i : Fin n, rvCondMutualInfo P (fun ω => ω.1.1) (fun ω => (ω.2 i).1)
        (fun ω => (prefMask (fun j => (ω.2 j).1) i.1, ())) +
      rvCondMutualInfo P (fun ω => ω.1.2.2) (fun ω => (ω.2 i).2)
        (fun ω => (suffMask (fun j => (ω.2 j).2) (i.1 + 1), ω.1.1)) +
      rvCondMutualInfo P (fun ω => ω.1.2.1) (fun ω => (ω.2 i).1)
        (fun ω => (prefMask (fun j => (ω.2 j).1) i.1, (ω.1.1, ω.1.2.2))) +
      (rvCondMutualInfo P (fun ω => suffMask (fun j => (ω.2 j).2) (i.1 + 1)) (fun ω => (ω.2 i).1)
        (fun ω => (prefMask (fun j => (ω.2 j).1) i.1, ω.1.1)) -
       rvCondMutualInfo P (fun ω => prefMask (fun j => (ω.2 j).1) i.1) (fun ω => (ω.2 i).2)
        (fun ω => (suffMask (fun j => (ω.2 j).2) (i.1 + 1), ω.1.1))) +
      (rvCondMutualInfo P (fun ω => prefMask (fun j => (ω.2 j).1) i.1) (fun ω => (ω.2 i).2)
        (fun ω => (suffMask (fun j => (ω.2 j).2) (i.1 + 1), (ω.1.1, ω.1.2.2))) -
       rvCondMutualInfo P (fun ω => suffMask (fun j => (ω.2 j).2) (i.1 + 1)) (fun ω => (ω.2 i).1)
        (fun ω => (prefMask (fun j => (ω.2 j).1) i.1, (ω.1.1, ω.1.2.2)))) ≤
      rvMutualInfo P (Wi i) (fun ω => (ω.2 i).1) + rvCondMutualInfo P (Vi i) (fun ω => (ω.2 i).2) (Wi i) +
        rvCondMutualInfo P (Ui i) (fun ω => (ω.2 i).1) (Vi i) := by
    intro i
    have hm_flat0 : rvCondMutualInfo P (fun ω => suffMask (fun j => (ω.2 j).2) (i.1 + 1)) (fun ω => (ω.2 i).1)
        (fun ω => (ω.1, prefMask (fun j => (ω.2 j).1) i.1)) = 0 := by
      rw [hP]; exact bc3_cond_memoryless_given_msg hM₀ hM₁ hM₂ ch code i
        (fun y => suffMask (fun j => (y j).2) (i.1 + 1)) Prod.fst (fun y => prefMask (fun j => (y j).1) i.1)
        (fun y y' hj => funext fun j => by
          simp only [suffMask]; split_ifs with hle
          · exact congrArg (some ∘ Prod.snd) (hj j (fun heq => by subst heq; omega))
          · rfl)
        (fun y y' hj => funext fun j => by
          simp only [prefMask]; split_ifs with hlt
          · exact congrArg (some ∘ Prod.fst) (hj j (fun heq => by subst heq; omega))
          · rfl)
    have hm_flat : rvCondMutualInfo P (fun ω => suffMask (fun j => (ω.2 j).2) (i.1 + 1)) (fun ω => (ω.2 i).1)
        (fun ω => ((ω.1.1, ω.1.2.2, ω.1.2.1), prefMask (fun j => (ω.2 j).1) i.1)) = 0 :=
      (rvCondMutualInfo_congr_equiv P _ _ _ _ _ _ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ => by simp only [Prod.mk.injEq]; tauto)).trans hm_flat0
    exact uvw_coord_step P (fun ω => ω.1.1) (fun ω => ω.1.2.2) (fun ω => ω.1.2.1)
      (fun ω => suffMask (fun j => (ω.2 j).2) (i.1 + 1)) (fun ω => prefMask (fun j => (ω.2 j).1) i.1)
      (fun ω => (ω.2 i).2) (fun ω => (ω.2 i).1) (Wi i) (Vi i) (Ui i)
      (fun a b => (hWi_fib i a b).trans (by simp only [Prod.mk.injEq])) (hVi_fib i) (hUi_fib i) hm_flat
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_pt ⊢; linarith [hcs0, hcs02, hsum_pt]
/-- Conditional time-sharing equality `(1/n) ∑_i I(Zi i; projY(Y_i) | Ci i) = I_Q(projZ; projY(Y) | projC)` when the
conditioning auxiliary `Ci` embeds the time index `Q`. -/
private theorem bc3_ts_cmi {A X Y₁ Y₂ Y Ωmsg : Type*}
    [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y] [Fintype Ωmsg]
    [DecidableEq A] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] [DecidableEq Y]
    {n Kz Kc : ℕ} [Nonempty (Fin n)] (ch : DMBC X Y₁ Y₂)
    (P : FinDist (Ωmsg × (Fin n → Y₁ × Y₂)))
    (Ai : Fin n → (Ωmsg × (Fin n → Y₁ × Y₂)) → A)
    (enc : Ωmsg → Fin n → X)
    (P_AX : FinDist (A × X))
    (hQ_eq : finDistMap (finDistProd (FinDist.uniform (Fin n)) P)
      (fun qω => ((Ai qω.1 qω.2, enc qω.2.1 qω.1), qω.2.2 qω.1)) = auxBcJoint ch P_AX)
    (Zi : Fin n → (Ωmsg × (Fin n → Y₁ × Y₂)) → Fin Kz)
    (Ci : Fin n → (Ωmsg × (Fin n → Y₁ × Y₂)) → Fin Kc)
    (projZ : A → Fin Kz) (projC : A → Fin Kc)
    (hZi : ∀ i ω, Zi i ω = projZ (Ai i ω)) (hCi : ∀ i ω, Ci i ω = projC (Ai i ω))
    (fQ : Fin Kc → Fin n) (hfQ : ∀ j ω', fQ (Ci j ω') = j)
    (projY : Y₁ × Y₂ → Y) :
    ((n : ℝ)⁻¹) * (∑ i : Fin n, rvCondMutualInfo P (Zi i) (fun ω => projY (ω.2 i)) (Ci i)) =
      rvCondMutualInfo (auxBcJoint ch P_AX) (fun ω => projZ ω.1.1) (fun ω => projY ω.2) (fun ω => projC ω.1.1) := by
  let Pt := finDistProd (FinDist.uniform (Fin n)) P
  rw [← rvCondMutualInfo_uniform_index_cond P Zi (fun i ω => projY (ω.2 i)) Ci]
  have hf_eq : ∀ a b : Fin n × (Ωmsg × (Fin n → Y₁ × Y₂)),
      (a.1, Ci a.1 a.2) = (b.1, Ci b.1 b.2) ↔ Ci a.1 a.2 = Ci b.1 b.2 :=
    fun a b => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (by have := congrArg fQ h; rwa [hfQ, hfQ] at this) h⟩
  have hcond_same := rvCondMutualInfo_congr_equiv Pt (fun qω => Zi qω.1 qω.2) (fun qω => projZ (Ai qω.1 qω.2))
    (fun qω => projY (qω.2.2 qω.1)) (fun qω => projY (qω.2.2 qω.1))
    (fun qω => (qω.1, Ci qω.1 qω.2)) (fun qω => projC (Ai qω.1 qω.2))
    (fun a b => by rw [hZi, hZi]) (fun _ _ => Iff.rfl)
    (fun a b => (hf_eq a b).trans (by rw [hCi, hCi]))
  have hmap_cmi := rvCondMutualInfo_eq_of_finDistMap_eq Pt (auxBcJoint ch P_AX)
    (fun qω => ((Ai qω.1 qω.2, enc qω.2.1 qω.1), qω.2.2 qω.1)) id
    (by rw [finDistMap_id]; exact hQ_eq)
    (fun t => projZ t.1.1) (fun t => projY t.2) (fun t => projC t.1.1)
  exact hcond_same.trans hmap_cmi
/-- **Nair–El Gamal (2007) UVW Outer Bound Fano Converse (`nair_el_gamal_uvw_fano_converse`):**
For every general 2-receiver `ch : DMBC X Y₁ Y₂`, message counts `M₀, M₁, M₂ ≥ 1`, block length `n ≥ 1`, and
3-message block code `code`, there exist finite auxiliary cardinalities `Kw, Ku, Kv ≥ 1` and a single-letter joint
input distribution `P_WUVX : FinDist ((Fin Kw × Fin Ku × Fin Kv) × X)` such that under `Q := auxBcJoint ch P_WUVX`
(writing `W = ω.1.1.1`, `U = ω.1.1.2.1`, `V = ω.1.1.2.2`, `X = ω.1.2`):
- `(log₂ M₀) / n ≤ I(W; Y₁) + fanoAllowance M₀ P_{e,01} / n`
- `(log₂ M₀) / n ≤ I(W; Y₂) + fanoAllowance M₀ P_{e,02} / n`
- `(log₂ M₀ + log₂ M₁) / n ≤ I(U; Y₁) + fanoAllowance (M₀ * M₁) P_{e,1} / n`
- `(log₂ M₀ + log₂ M₂) / n ≤ I(V; Y₂) + fanoAllowance (M₀ * M₂) P_{e,2} / n`
- `(log₂ M₀ + log₂ M₁ + log₂ M₂) / n ≤ I(W; Y₂) + I(U; Y₁ | W) + I(V; Y₂ | U) + (δ₁ + δ₂) / n`
- `(log₂ M₀ + log₂ M₁ + log₂ M₂) / n ≤ I(W; Y₁) + I(V; Y₂ | W) + I(U; Y₁ | V) + (δ₁ + δ₂) / n`
with functional dependencies `H(W | U) = 0`, `H(W | V) = 0`, and `H(X | U, V) = 0`. -/
theorem nair_el_gamal_uvw_fano_converse {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n) :
    ∃ (Kw Ku Kv : ℕ) (P_WUVX : FinDist ((Fin Kw × Fin Ku × Fin Kv) × X)), 1 ≤ Kw ∧ 1 ≤ Ku ∧ 1 ≤ Kv ∧
      let Q := auxBcJoint ch P_WUVX
      let δ₀₁ := fanoAllowance M₀ (bc3Err01 hM₀ hM₁ hM₂ ch code)
      let δ₀₂ := fanoAllowance M₀ (bc3Err02 hM₀ hM₁ hM₂ ch code)
      let δ₁ := fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code)
      let δ₂ := fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code)
      rvCondEntropy Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.1) = 0 ∧
      rvCondEntropy Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.2) = 0 ∧
      rvCondEntropy Q (fun ω => ω.1.2) (fun ω => (ω.1.1.2.1, ω.1.1.2.2)) = 0 ∧
      (M₂ = 1 → rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.2.1) = 0) ∧
      Real.logb 2 (M₀ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) + δ₀₁ / (n : ℝ) ∧
      Real.logb 2 (M₀ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) + δ₀₂ / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) + δ₁ / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) + δ₂ / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) +
          rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.1) +
          rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.2.1) +
          (δ₁ + δ₂) / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
          rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.1) +
          rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.2.2) +
          (δ₁ + δ₂) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let P := bc3BlockJoint hM₀ hM₁ hM₂ ch code
  let Wraw := Fin n × Fin M₀ × (Fin n → Option Y₁) × (Fin n → Option Y₂)
  let Kw := Fintype.card Wraw
  let eW : Wraw ≃ Fin Kw := Fintype.equivFin Wraw
  let Uraw := Fin M₁ × Fin Kw
  let Ku := Fintype.card Uraw
  let eU : Uraw ≃ Fin Ku := Fintype.equivFin Uraw
  let Vraw := Fin M₂ × Fin Kw
  let Kv := Fintype.card Vraw
  let eV : Vraw ≃ Fin Kv := Fintype.equivFin Vraw
  have hKw1 : 1 ≤ Kw := by
    have : Nonempty Wraw := ⟨(⟨0, hn⟩, ⟨0, hM₀⟩, fun _ => none, fun _ => none)⟩; exact Fintype.card_pos
  have hKu1 : 1 ≤ Ku := by have : Nonempty Uraw := ⟨(⟨0, hM₁⟩, ⟨0, hKw1⟩)⟩; exact Fintype.card_pos
  have hKv1 : 1 ≤ Kv := by have : Nonempty Vraw := ⟨(⟨0, hM₂⟩, ⟨0, hKw1⟩)⟩; exact Fintype.card_pos
  let Wi : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Kw :=
    fun i ω => eW (i, ω.1.1, prefMask (fun j => (ω.2 j).1) i.1, suffMask (fun j => (ω.2 j).2) (i.1 + 1))
  let Ui : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Ku := fun i ω => eU (ω.1.2.1, Wi i ω)
  let Vi : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Kv := fun i ω => eV (ω.1.2.2, Wi i ω)
  let Ai : Fin n → ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → Fin Kw × Fin Ku × Fin Kv :=
    fun i ω => (Wi i ω, Ui i ω, Vi i ω)
  have hWi_indep : ∀ (i : Fin n) (m : Fin M₀ × Fin M₁ × Fin M₂) (y y' : Fin n → Y₁ × Y₂),
      (∀ j : Fin n, j ≠ i → y j = y' j) → Wi i (m, y) = Wi i (m, y') := by
    intro i m y y' hj; dsimp only [Wi]; congr 1
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · funext j; simp only [prefMask]
      split_ifs with hlt
      · exact congrArg (some ∘ Prod.fst) (hj j (fun heq => by subst heq; omega))
      · rfl
    · funext j; simp only [suffMask]
      split_ifs with hle
      · exact congrArg (some ∘ Prod.snd) (hj j (fun heq => by subst heq; omega))
      · rfl
  have hAi_indep : ∀ (i : Fin n) (m : Fin M₀ × Fin M₁ × Fin M₂) (y y' : Fin n → Y₁ × Y₂),
      (∀ j : Fin n, j ≠ i → y j = y' j) → Ai i (m, y) = Ai i (m, y') := by
    intro i m y y' hj
    have hw := hWi_indep i m y y' hj; dsimp only [Ai, Ui, Vi]; rw [hw]
  let Pt := finDistProd (FinDist.uniform (Fin n)) P
  let P_WUVX : FinDist ((Fin Kw × Fin Ku × Fin Kv) × X) :=
    finDistMap Pt (fun qω => (Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1))
  have hQ_eq : finDistMap Pt (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) =
      auxBcJoint ch P_WUVX :=
    bc3_timeshare_eq_auxBcJoint hn hM₀ hM₁ hM₂ ch code Ai
      (fun wuv => (eW.symm wuv.1).1) (fun i ω => by simp [Ai, Wi]) hAi_indep
  -- Determinism properties `H(W | U) = 0`, `H(W | V) = 0`, `H(X | U, V) = 0` on `Q`
  have hdet_WU : rvCondEntropy (auxBcJoint ch P_WUVX) (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.1) = 0 := by
    unfold rvCondEntropy
    have e1 := rvEntropy_eq_of_finDistMap_eq Pt (auxBcJoint ch P_WUVX)
      (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) id
      (by rw [finDistMap_id]; exact hQ_eq) (fun t => (t.1.1.1, t.1.1.2.1))
    have e2 := rvEntropy_eq_of_finDistMap_eq Pt (auxBcJoint ch P_WUVX)
      (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) id
      (by rw [finDistMap_id]; exact hQ_eq) (fun t => t.1.1.2.1)
    have hsame : rvEntropy Pt (fun qω => ((Ai qω.1 qω.2).1, (Ai qω.1 qω.2).2.1)) =
        rvEntropy Pt (fun qω => (Ai qω.1 qω.2).2.1) :=
      rvEntropy_eq_of_same_fibers Pt _ _ fun a b => ⟨fun h => (Prod.mk.inj h).2,
         fun h => Prod.ext (by have := congrArg (fun u => (eU.symm u).2) h; simpa [Ai, Ui] using this) h⟩
    dsimp only [Function.comp_def, id] at e1 e2; linarith [e1, e2, hsame]
  have hdet_WV : rvCondEntropy (auxBcJoint ch P_WUVX) (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.2) = 0 := by
    unfold rvCondEntropy
    have e1 := rvEntropy_eq_of_finDistMap_eq Pt (auxBcJoint ch P_WUVX)
      (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) id
      (by rw [finDistMap_id]; exact hQ_eq) (fun t => (t.1.1.1, t.1.1.2.2))
    have e2 := rvEntropy_eq_of_finDistMap_eq Pt (auxBcJoint ch P_WUVX)
      (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) id
      (by rw [finDistMap_id]; exact hQ_eq) (fun t => t.1.1.2.2)
    have hsame : rvEntropy Pt (fun qω => ((Ai qω.1 qω.2).1, (Ai qω.1 qω.2).2.2)) =
        rvEntropy Pt (fun qω => (Ai qω.1 qω.2).2.2) :=
      rvEntropy_eq_of_same_fibers Pt _ _ fun a b => ⟨fun h => (Prod.mk.inj h).2,
         fun h => Prod.ext (by have := congrArg (fun v => (eV.symm v).2) h; simpa [Ai, Vi] using this) h⟩
    dsimp only [Function.comp_def, id] at e1 e2; linarith [e1, e2, hsame]
  have hdet_XUV : rvCondEntropy (auxBcJoint ch P_WUVX) (fun ω => ω.1.2) (fun ω => (ω.1.1.2.1, ω.1.1.2.2)) = 0 := by
    unfold rvCondEntropy
    have e1 := rvEntropy_eq_of_finDistMap_eq Pt (auxBcJoint ch P_WUVX)
      (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) id
      (by rw [finDistMap_id]; exact hQ_eq) (fun t => (t.1.2, (t.1.1.2.1, t.1.1.2.2)))
    have e2 := rvEntropy_eq_of_finDistMap_eq Pt (auxBcJoint ch P_WUVX)
      (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) id
      (by rw [finDistMap_id]; exact hQ_eq) (fun t => (t.1.1.2.1, t.1.1.2.2))
    have hsame : rvEntropy Pt (fun qω => (code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1,
            ((Ai qω.1 qω.2).2.1, (Ai qω.1 qω.2).2.2))) =
        rvEntropy Pt (fun qω => ((Ai qω.1 qω.2).2.1, (Ai qω.1 qω.2).2.2)) :=
      rvEntropy_eq_of_same_fibers Pt _ _ fun a b => by
        refine ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext ?_ h⟩
        have hu : eU.symm (Ui a.1 a.2) = eU.symm (Ui b.1 b.2) := congrArg eU.symm (Prod.mk.inj h).1
        have hv : eV.symm (Vi a.1 a.2) = eV.symm (Vi b.1 b.2) := congrArg eV.symm (Prod.mk.inj h).2
        simp only [Ui, Vi, Equiv.symm_apply_apply] at hu hv
        have hw : eW.symm (Wi a.1 a.2) = eW.symm (Wi b.1 b.2) := congrArg eW.symm (Prod.mk.inj hu).2
        simp only [Wi, Equiv.symm_apply_apply] at hw
        have hi : a.1 = b.1 := (Prod.mk.inj hw).1
        have hm0 : a.2.1.1 = b.2.1.1 := (Prod.mk.inj (Prod.mk.inj hw).2).1
        have hm1 : a.2.1.2.1 = b.2.1.2.1 := (Prod.mk.inj hu).1
        have hm2 : a.2.1.2.2 = b.2.1.2.2 := (Prod.mk.inj hv).1; rw [hi, hm0, hm1, hm2]
    dsimp only [Function.comp_def, id] at e1 e2; linarith [e1, e2, hsame]
  have hV_zero_of_M2_one : M₂ = 1 → rvCondMutualInfo (auxBcJoint ch P_WUVX)
        (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.2.1) = 0 := by
    intro h1
    have hpull := rvCondMutualInfo_eq_of_finDistMap_eq Pt (auxBcJoint ch P_WUVX)
      (fun qω => ((Ai qω.1 qω.2, code.enc qω.2.1.1 qω.2.1.2.1 qω.2.1.2.2 qω.1), qω.2.2 qω.1)) id
      (by rw [finDistMap_id]; exact hQ_eq)
      (fun t => t.1.1.2.2) (fun t => t.2.2) (fun t => t.1.1.2.1)
    dsimp only [Function.comp_def, id] at hpull; rw [← hpull]
    have hsub : Subsingleton (Fin M₂) := Fintype.card_le_one_iff_subsingleton.mp (by simp [h1])
    have hvu : ∀ a b : Fin n × ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)),
        Ui a.1 a.2 = Ui b.1 b.2 → Vi a.1 a.2 = Vi b.1 b.2 := by
      intro a b hu; dsimp only [Vi]; rw [Subsingleton.elim a.2.1.2.2 b.2.1.2.2, (Prod.mk.inj (eU.injective hu)).2]
    unfold rvCondMutualInfo
    have s1 := rvEntropy_eq_of_same_fibers Pt
      (fun qω => ((Ai qω.1 qω.2).2.2, (Ai qω.1 qω.2).2.1)) (fun qω => (Ai qω.1 qω.2).2.1)
      (fun a b => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (hvu a b h) h⟩)
    have s2 := rvEntropy_eq_of_same_fibers Pt (fun qω => ((Ai qω.1 qω.2).2.2, (qω.2.2 qω.1).2, (Ai qω.1 qω.2).2.1))
      (fun qω => ((qω.2.2 qω.1).2, (Ai qω.1 qω.2).2.1))
      (fun a b => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (hvu a b (Prod.mk.inj h).2) h⟩)
    linarith [s1, s2]
  let Y1s : ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → (Fin n → Y₁) := fun ω j => (ω.2 j).1
  let Y2s : ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → (Fin n → Y₂) := fun ω j => (ω.2 j).2
  obtain ⟨h1_01, h1_02, h1_1, h1_2, hf_sum12, hf_sum21⟩ :=
    bc3_msg_fano_decomp hM₀ hM₁ hM₂ P (finDistMap_bind_fst _ _) Y1s Y2s code.dec1 code.dec2
  change Real.logb 2 (M₀ : ℝ) ≤
      rvMutualInfo P (fun ω => ω.1.1) Y1s + fanoAllowance M₀ (bc3Err01 hM₀ hM₁ hM₂ ch code) at h1_01
  change Real.logb 2 (M₀ : ℝ) ≤
      rvMutualInfo P (fun ω => ω.1.1) Y2s + fanoAllowance M₀ (bc3Err02 hM₀ hM₁ hM₂ ch code) at h1_02
  change Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) ≤ rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.1)) Y1s +
        fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code) at h1_1
  change Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤ rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.2)) Y2s +
        fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code) at h1_2
  change Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤ rvMutualInfo P (fun ω => ω.1.1) Y2s +
        rvCondMutualInfo P (fun ω => ω.1.2.1) Y1s (fun ω => ω.1.1) +
        rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => (ω.1.1, ω.1.2.1)) +
        fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code) +
        fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code) at hf_sum12
  change Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤ rvMutualInfo P (fun ω => ω.1.1) Y1s +
        rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => ω.1.1) +
        rvCondMutualInfo P (fun ω => ω.1.2.1) Y1s (fun ω => (ω.1.1, ω.1.2.2)) +
        fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code) +
        fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code) at hf_sum21
  let enc3 : (Fin M₀ × Fin M₁ × Fin M₂) → Fin n → X := fun m i => code.enc m.1 m.2.1 m.2.2 i
  have hb01 : Real.logb 2 (M₀ : ℝ) ≤ (∑ i : Fin n, rvMutualInfo P (Wi i) (fun ω => (ω.2 i).1)) +
        fanoAllowance M₀ (bc3Err01 hM₀ hM₁ hM₂ ch code) := by
    have h2 : rvMutualInfo P (fun ω => ω.1.1) Y1s ≤ ∑ i : Fin n, rvMutualInfo P (Wi i) (fun ω => (ω.2 i).1) := by
      rw [rvMutualInfo_eq_condMutualInfo_unit P (fun ω => ω.1.1) Y1s,
        rvCondMutualInfo_seq_chain P (fun ω => ω.1.1) Y1s (fun _ => ())]
      refine Finset.sum_le_sum fun i _ => rvCondMutualInfo_le_of_proj P (fun ω => ω.1.1) (fun ω => (ω.2 i).1)
          (fun ω => (prefMask (Y1s ω) i.1, ())) (Wi i)
          (fun w => ((eW.symm w).2.1, ((eW.symm w).2.2.1, ()))) (fun ω => by simp [Wi, Y1s])
    linarith [h1_01, h2]
  have hb02 : Real.logb 2 (M₀ : ℝ) ≤ (∑ i : Fin n, rvMutualInfo P (Wi i) (fun ω => (ω.2 i).2)) +
        fanoAllowance M₀ (bc3Err02 hM₀ hM₁ hM₂ ch code) := by
    have h2 : rvMutualInfo P (fun ω => ω.1.1) Y2s ≤ ∑ i : Fin n, rvMutualInfo P (Wi i) (fun ω => (ω.2 i).2) := by
      rw [rvMutualInfo_eq_condMutualInfo_unit P (fun ω => ω.1.1) Y2s,
        rvCondMutualInfo_seq_chain_rev P (fun ω => ω.1.1) Y2s (fun _ => ())]
      refine Finset.sum_le_sum fun i _ => rvCondMutualInfo_le_of_proj P (fun ω => ω.1.1) (fun ω => (ω.2 i).2)
          (fun ω => (suffMask (Y2s ω) (i.1 + 1), ())) (Wi i)
          (fun w => ((eW.symm w).2.1, ((eW.symm w).2.2.2, ()))) (fun ω => by simp [Wi, Y2s])
    linarith [h1_02, h2]
  have hb1 : Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) ≤ (∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => (ω.2 i).1)) +
        fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code) := by
    have h2 : rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.1)) Y1s ≤
        ∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => (ω.2 i).1) := by
      rw [rvMutualInfo_eq_condMutualInfo_unit P (fun ω => (ω.1.1, ω.1.2.1)) Y1s,
        rvCondMutualInfo_seq_chain P (fun ω => (ω.1.1, ω.1.2.1)) Y1s (fun _ => ())]
      refine Finset.sum_le_sum fun i _ =>
        rvCondMutualInfo_le_of_proj P (fun ω => (ω.1.1, ω.1.2.1)) (fun ω => (ω.2 i).1)
          (fun ω => (prefMask (Y1s ω) i.1, ())) (Ui i)
          (fun u => (((eW.symm (eU.symm u).2).2.1, (eU.symm u).1), ((eW.symm (eU.symm u).2).2.2.1, ())))
          (fun ω => by simp [Ui, Wi, Y1s])
    linarith [h1_1, h2]
  have hb2 : Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤ (∑ i : Fin n, rvMutualInfo P (Vi i) (fun ω => (ω.2 i).2)) +
        fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code) := by
    have h2 : rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.2)) Y2s ≤
        ∑ i : Fin n, rvMutualInfo P (Vi i) (fun ω => (ω.2 i).2) := by
      rw [rvMutualInfo_eq_condMutualInfo_unit P (fun ω => (ω.1.1, ω.1.2.2)) Y2s,
        rvCondMutualInfo_seq_chain_rev P (fun ω => (ω.1.1, ω.1.2.2)) Y2s (fun _ => ())]
      refine Finset.sum_le_sum fun i _ =>
        rvCondMutualInfo_le_of_proj P (fun ω => (ω.1.1, ω.1.2.2)) (fun ω => (ω.2 i).2)
          (fun ω => (suffMask (Y2s ω) (i.1 + 1), ())) (Vi i)
          (fun v => (((eW.symm (eV.symm v).2).2.1, (eV.symm v).1), ((eW.symm (eV.symm v).2).2.2.2, ())))
          (fun ω => by simp [Vi, Wi, Y2s])
    linarith [h1_2, h2]
  have hsum12 := bc3_uvw_sum12 hM₀ hM₁ hM₂ ch code P rfl Wi Ui Vi
    (fun i a b => (eW.injective.eq_iff).trans (by dsimp only [Wraw]; simp only [Prod.mk.injEq, true_and]))
    (fun i a b => eU.injective.eq_iff) (fun i a b => eV.injective.eq_iff)
  have hsum21 := bc3_uvw_sum21 hM₀ hM₁ hM₂ ch code P rfl Wi Ui Vi (fun i a b => (eW.injective.eq_iff).trans
      (by dsimp only [Wraw]; simp only [Prod.mk.injEq, true_and]; tauto))
    (fun i a b => eV.injective.eq_iff) (fun i a b => eU.injective.eq_iff)
  have hmi_W1 := bc3_ts_mi ch P Ai enc3 P_WUVX hQ_eq Wi (fun wuv => wuv.1) (fun _ _ => rfl)
    (fun w => (eW.symm w).1) (fun j ω' => by simp [Wi]) Prod.fst
  have hmi_W2 := bc3_ts_mi ch P Ai enc3 P_WUVX hQ_eq Wi (fun wuv => wuv.1) (fun _ _ => rfl)
    (fun w => (eW.symm w).1) (fun j ω' => by simp [Wi]) Prod.snd
  have hmi_U1 := bc3_ts_mi ch P Ai enc3 P_WUVX hQ_eq Ui (fun wuv => wuv.2.1) (fun _ _ => rfl)
    (fun u => (eW.symm (eU.symm u).2).1) (fun j ω' => by simp [Ui, Wi]) Prod.fst
  have hmi_V2 := bc3_ts_mi ch P Ai enc3 P_WUVX hQ_eq Vi (fun wuv => wuv.2.2) (fun _ _ => rfl)
    (fun v => (eW.symm (eV.symm v).2).1) (fun j ω' => by simp [Vi, Wi]) Prod.snd
  have hcmi_U1W := bc3_ts_cmi ch P Ai enc3 P_WUVX hQ_eq Ui Wi (fun wuv => wuv.2.1) (fun wuv => wuv.1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun w => (eW.symm w).1) (fun j ω' => by simp [Wi]) Prod.fst
  have hcmi_V2W := bc3_ts_cmi ch P Ai enc3 P_WUVX hQ_eq Vi Wi (fun wuv => wuv.2.2) (fun wuv => wuv.1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun w => (eW.symm w).1) (fun j ω' => by simp [Wi]) Prod.snd
  have hcmi_V2U := bc3_ts_cmi ch P Ai enc3 P_WUVX hQ_eq Vi Ui
    (fun wuv => wuv.2.2) (fun wuv => wuv.2.1) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun u => (eW.symm (eU.symm u).2).1) (fun j ω' => by simp [Ui, Wi]) Prod.snd
  have hcmi_U1V := bc3_ts_cmi ch P Ai enc3 P_WUVX hQ_eq Ui Vi
    (fun wuv => wuv.2.1) (fun wuv => wuv.2.2) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v => (eW.symm (eV.symm v).2).1) (fun j ω' => by simp [Vi, Wi]) Prod.fst
  have hdiv_le : ∀ {a b c : ℝ}, a ≤ b + c → a / (n : ℝ) ≤ (n : ℝ)⁻¹ * b + c / (n : ℝ) := by
    intro a b c hab; rw [div_eq_inv_mul, div_eq_inv_mul c, ← mul_add]
    exact mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hn_pos.le)
  refine ⟨Kw, Ku, Kv, P_WUVX, hKw1, hKu1, hKv1, hdet_WU, hdet_WV, hdet_XUV, hV_zero_of_M2_one,
    (hdiv_le hb01).trans (by linarith [hmi_W1]), (hdiv_le hb02).trans (by linarith [hmi_W2]),
    (hdiv_le hb1).trans (by linarith [hmi_U1]), (hdiv_le hb2).trans (by linarith [hmi_V2]), ?_, ?_⟩
  · have hd := hdiv_le (hf_sum12.trans (by dsimp only [Y1s, Y2s]; linarith [hsum12] :
      rvMutualInfo P (fun ω => ω.1.1) Y2s + rvCondMutualInfo P (fun ω => ω.1.2.1) Y1s (fun ω => ω.1.1) +
        rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => (ω.1.1, ω.1.2.1)) +
        fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code) +
        fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code) ≤
      (∑ i : Fin n, (rvMutualInfo P (Wi i) (fun ω => (ω.2 i).2) +
        rvCondMutualInfo P (Ui i) (fun ω => (ω.2 i).1) (Wi i) +
        rvCondMutualInfo P (Vi i) (fun ω => (ω.2 i).2) (Ui i))) +
      (fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code) +
        fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code))))
    simp only [Finset.sum_add_distrib, mul_add] at hd; linarith [hd, hmi_W2, hcmi_U1W, hcmi_V2U]
  · have hd := hdiv_le (hf_sum21.trans (by dsimp only [Y1s, Y2s]; linarith [hsum21] :
      rvMutualInfo P (fun ω => ω.1.1) Y1s + rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => ω.1.1) +
        rvCondMutualInfo P (fun ω => ω.1.2.1) Y1s (fun ω => (ω.1.1, ω.1.2.2)) +
        fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code) +
        fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code) ≤
      (∑ i : Fin n, (rvMutualInfo P (Wi i) (fun ω => (ω.2 i).1) +
        rvCondMutualInfo P (Vi i) (fun ω => (ω.2 i).2) (Wi i) +
        rvCondMutualInfo P (Ui i) (fun ω => (ω.2 i).1) (Vi i))) +
      (fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code) +
        fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code))))
    simp only [Finset.sum_add_distrib, mul_add] at hd; linarith [hd, hmi_W1, hcmi_V2W, hcmi_U1V]
/-- Mapping the auxiliary coordinate `a ↦ f a` commutes with `auxBcJoint ch`. -/
private theorem auxBcJoint_map_aux {A B X Y₁ Y₂ : Type*}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq B] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    (ch : DMBC X Y₁ Y₂) (P_AX : FinDist (A × X)) (f : A → B) :
    finDistMap (auxBcJoint ch P_AX) (fun ω => ((f ω.1.1, ω.1.2), ω.2)) =
      auxBcJoint ch (finDistMap P_AX (fun ax => (f ax.1, ax.2))) := by
  apply finDist_eq_of_prob_eq; funext ⟨⟨b, x⟩, y⟩; dsimp only [auxBcJoint]
  rw [finDistMap_prob, Fintype.sum_prod_type, finDistBind_prob, finDistMap_prob, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ax _ => ?_
  rw [Finset.sum_eq_single y]
  · by_cases hax : (f ax.1, ax.2) = (b, x)
    · have hb : f ax.1 = b := (Prod.mk.inj hax).1
      have hx : ax.2 = x := (Prod.mk.inj hax).2; simp [hb, hx, finDistBind_prob]
    · simp [Prod.mk.injEq, hax]
  · intro y' _ hne; simp [Prod.mk.injEq, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Under `Q = auxBcJoint ch P_AX`, `I(A; Y₁ | X) = 0` and `I(A; Y₁) + I(X; Y₁ | A) = I(X; Y₁)`. -/
private theorem auxBcJoint_y1_chain {A X Y₁ Y₂ : Type*}
    [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq A] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    (ch : DMBC X Y₁ Y₂) (P_AX : FinDist (A × X)) :
    let Q := auxBcJoint ch P_AX
    rvCondMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.1) (fun ω => ω.1.2) = 0 ∧
    rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.1) +
      rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) =
      rvMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) := by
  let Q := auxBcJoint ch P_AX
  have h0_mk := (rvCondMutualInfo_eq_zero_iff _ _ _ _).mpr (auxBcJoint_markov ch P_AX)
  have h0_y1 : rvCondMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.1) (fun ω => ω.1.2) = 0 := by
    have hc := rvCondMutualInfo_chain_right Q (fun ω => ω.1.1) (fun ω => ω.2.2) (fun ω => ω.2.1) (fun ω => ω.1.2)
    have hnn1 := rvCondMutualInfo_nonneg Q (fun ω => ω.1.1) (fun ω => ω.2.1) (fun ω => ω.1.2)
    have hnn2 := rvCondMutualInfo_nonneg Q (fun ω => ω.1.1) (fun ω => ω.2.2) (fun ω => (ω.2.1, ω.1.2))
    have heq_y : rvCondMutualInfo Q (fun ω => ω.1.1) (fun ω => (ω.2.2, ω.2.1)) (fun ω => ω.1.2) =
        rvCondMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2) (fun ω => ω.1.2) :=
      rvCondMutualInfo_congr_equiv Q _ _ _ _ _ _ (fun _ _ => Iff.rfl)
        (fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq, and_comm]) (fun _ _ => Iff.rfl)
    linarith
  refine ⟨h0_y1, ?_⟩
  have h0' := h0_y1; unfold rvCondMutualInfo at h0' ⊢; unfold rvMutualInfo; dsimp only at h0' ⊢
  have s1 := rvEntropy_eq_of_same_fibers Q (fun ω => (ω.1.2, ω.1.1)) (fun ω => (ω.1.1, ω.1.2))
    (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ => by simp only [Prod.mk.injEq, and_comm])
  have s2 := rvEntropy_eq_of_same_fibers Q (fun ω => (ω.1.2, ω.2.1, ω.1.1)) (fun ω => (ω.1.1, ω.2.1, ω.1.2))
    (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
  have s3 := rvEntropy_eq_of_same_fibers Q (fun ω => (ω.2.1, ω.1.1)) (fun ω => (ω.1.1, ω.2.1))
    (fun _ _ => by simp [and_comm])
  have s4 := rvEntropy_eq_of_same_fibers Q (fun ω => (ω.2.1, ω.1.2)) (fun ω => (ω.1.2, ω.2.1))
    (fun _ _ => by simp [and_comm])
  linarith [h0', s1, s2, s3, s4]
/-- **Körner–Marton (1977) Degraded-Message-Set Broadcast Fano Converse
(`korner_marton_degraded_msg_fano_converse`):** For any general 2-receiver `ch : DMBC X Y₁ Y₂` with common message
`M₀` decoded by both receivers and private message `M₁` decoded by Receiver 1 (`M₂ = 1`), there exist `Kw ≥ 1` and
`P_WX : FinDist (Fin Kw × X)` such that under `Q := auxBcJoint ch P_WX`:
- `(log₂ M₀) / n ≤ I(W; Y₁) + δ₀₁ / n` and `(log₂ M₀) / n ≤ I(W; Y₂) + δ₀₂ / n`
- `(log₂ M₀ + log₂ M₁) / n ≤ I(X; Y₁) + δ₁ / n`
- `(log₂ M₀ + log₂ M₁) / n ≤ I(W; Y₂) + I(X; Y₁ | W) + (δ₁ + δ₀₂) / n`. -/
theorem korner_marton_degraded_msg_fano_converse {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₀ M₁ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hn : 1 ≤ n)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ 1 n) :
    ∃ (Kw : ℕ) (P_WX : FinDist (Fin Kw × X)), 1 ≤ Kw ∧
      let Q := auxBcJoint ch P_WX
      let δ₀₁ := fanoAllowance M₀ (bc3Err01 hM₀ hM₁ le_rfl ch code)
      let δ₀₂ := fanoAllowance M₀ (bc3Err02 hM₀ hM₁ le_rfl ch code)
      let δ₁ := fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ le_rfl ch code)
      Real.logb 2 (M₀ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.1) + δ₀₁ / (n : ℝ) ∧
      Real.logb 2 (M₀ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) + δ₀₂ / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) + δ₁ / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ)) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) + (δ₁ + δ₀₂) / (n : ℝ) := by
  obtain ⟨Kw, Ku, Kv, P_WUVX, hKw1, _, _, _, _, _, hv0, hb01, hb02, hb1, _, hbsum, _⟩ :=
    nair_el_gamal_uvw_fano_converse hM₀ hM₁ le_rfl hn ch code
  let Q3 := auxBcJoint ch P_WUVX
  let P_WX : FinDist (Fin Kw × X) := finDistMap P_WUVX (fun wuvx => (wuvx.1.1, wuvx.2))
  have hmap : finDistMap Q3 (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) = auxBcJoint ch P_WX :=
    auxBcJoint_map_aux ch P_WUVX (fun wuv => wuv.1)
  have h0_y1 : rvCondMutualInfo Q3 (fun ω => ω.1.1) (fun ω => ω.2.1) (fun ω => ω.1.2) = 0 :=
    (auxBcJoint_y1_chain ch P_WUVX).1
  have hdpi_UX : rvMutualInfo Q3 (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) ≤
      rvMutualInfo Q3 (fun ω => ω.1.2) (fun ω => ω.2.1) := by
    have h1 := rvMutualInfo_comp_left_le Q3 (fun ω => ω.1.1) (fun ω => ω.2.1) (fun wuv => wuv.2.1)
    dsimp only [Function.comp_def] at h1
    have hdpi2 := data_processing_ineq Q3 (fun ω => ω.2.1) (fun ω => ω.1.2) (fun ω => ω.1.1)
      ((rvCondMutualInfo_eq_zero_iff _ _ _ _).mp ((rvCondMutualInfo_symm Q3 _ _ _).symm.trans h0_y1))
    linarith [rvMutualInfo_symm Q3 (fun ω => ω.1.1) (fun ω => ω.2.1),
      rvMutualInfo_symm Q3 (fun ω => ω.2.1) (fun ω => ω.1.2)]
  have hcdpi_UXW : rvCondMutualInfo Q3 (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.1) ≤
      rvCondMutualInfo Q3 (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1.1) := by
    have h0_uw : rvCondMutualInfo Q3 (fun ω => ω.2.1) (fun ω => ω.1.1.2.1) (fun ω => (ω.1.2, ω.1.1.1)) = 0 := by
      have hnn1 := rvCondMutualInfo_nonneg Q3 (fun ω => ω.2.1) (fun ω => ω.1.1.2.1) (fun ω => (ω.1.2, ω.1.1.1))
      have hnn2 := rvCondMutualInfo_nonneg Q3 (fun ω => ω.2.1) (fun ω => ω.1.1.1) (fun ω => ω.1.2)
      have hnn3 := rvCondMutualInfo_nonneg Q3 (fun ω => ω.2.1) (fun ω => ω.1.1.2.2)
        (fun ω => (ω.1.1.2.1, (ω.1.2, ω.1.1.1)))
      have h0_y1' := h0_y1; unfold rvCondMutualInfo at h0_y1' hnn1 hnn2 hnn3 ⊢
      have r1 := rvEntropy_eq_of_same_fibers Q3 (fun ω => (ω.1.1, ω.1.2))
        (fun ω => (ω.1.1.2.2, (ω.1.1.2.1, (ω.1.2, ω.1.1.1))))
        (fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => by simp only [Prod.mk.injEq]; tauto)
      have r2 := rvEntropy_eq_of_same_fibers Q3 (fun ω => (ω.1.1, ω.2.1, ω.1.2))
        (fun ω => (ω.2.1, ω.1.1.2.2, (ω.1.1.2.1, (ω.1.2, ω.1.1.1))))
        (fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => by simp only [Prod.mk.injEq]; tauto)
      have r3 := rvEntropy_eq_of_same_fibers Q3 (fun ω => (ω.1.1.1, ω.1.2))
        (fun ω => (ω.1.2, ω.1.1.1)) (fun _ _ => by simp [and_comm])
      have r4 := rvEntropy_eq_of_same_fibers Q3 (fun ω => (ω.2.1, ω.1.1.1, ω.1.2))
        (fun ω => (ω.2.1, (ω.1.2, ω.1.1.1))) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
      linarith
    have hcd := cond_data_processing_ineq Q3 (fun ω => ω.2.1) (fun ω => ω.1.2)
      (fun ω => ω.1.1.2.1) (fun ω => ω.1.1.1) ((rvCondMutualInfo_eq_zero_iff _ _ _ _).mp h0_uw)
    linarith [rvCondMutualInfo_symm Q3 (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.1),
      rvCondMutualInfo_symm Q3 (fun ω => ω.2.1) (fun ω => ω.1.2) (fun ω => ω.1.1.1)]
  have herr2_eq : bc3Err2 hM₀ hM₁ le_rfl ch code = bc3Err02 hM₀ hM₁ le_rfl ch code := by
    unfold bc3Err2 bc3Err02 errorProb
    refine Finset.sum_congr rfl fun ω _ => if_congr (not_congr ?_) rfl rfl
    exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (Subsingleton.elim _ _)⟩
  have eW1 := rvMutualInfo_eq_of_finDistMap_eq Q3 (auxBcJoint ch P_WX)
    (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hmap) (fun t => t.1.1) (fun t => t.2.1)
  have eW2 := rvMutualInfo_eq_of_finDistMap_eq Q3 (auxBcJoint ch P_WX)
    (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hmap) (fun t => t.1.1) (fun t => t.2.2)
  have eX1 := rvMutualInfo_eq_of_finDistMap_eq Q3 (auxBcJoint ch P_WX)
    (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hmap) (fun t => t.1.2) (fun t => t.2.1)
  have eX1W := rvCondMutualInfo_eq_of_finDistMap_eq Q3 (auxBcJoint ch P_WX)
    (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hmap)
    (fun t => t.1.2) (fun t => t.2.1) (fun t => t.1.1)
  dsimp only [Function.comp_def, id] at eW1 eW2 eX1 eX1W
  have hv0' := hv0 rfl; rw [Nat.cast_one, Real.logb_one, add_zero, Nat.mul_one, herr2_eq, hv0', add_zero] at hbsum
  exact ⟨Kw, P_WX, hKw1, by linarith, by linarith, by linarith, by linarith⟩
/-- Chain rule for Shannon entropy of `finDistBind`: `H(PC ≫ W) = H(PC) + ∑_c PC(c) · H(W c)`. -/
theorem shannonEntropy_finDistBind {C A : Type*} [Fintype C] [Fintype A] (PC : FinDist C) (W : C → FinDist A) :
    shannonEntropy (finDistBind PC W) = shannonEntropy PC + ∑ c : C, PC.prob c * shannonEntropy (W c) := by
  simp only [shannonEntropy, finDistBind_prob, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : PC.prob c = 0
  · simp [hc]
  · have hpt : ∀ a : A, -((PC.prob c * (W c).prob a) * Real.logb 2 (PC.prob c * (W c).prob a)) =
        -(PC.prob c * Real.logb 2 (PC.prob c)) * (W c).prob a +
          PC.prob c * -((W c).prob a * Real.logb 2 ((W c).prob a)) := by
      intro a
      by_cases ha : (W c).prob a = 0
      · simp [ha]
      · rw [Real.logb_mul hc ha]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, (W c).sum_one, mul_one]
/-- Exact fiberwise decomposition of `I_Q(X; projY(Y) | C)` under `Q = auxBcJoint ch P_CX`. -/
private theorem auxBcJoint_condMutualInfo_decomp {C X Y₁ Y₂ Y : Type*}
    [Fintype C] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y]
    [DecidableEq C] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] [DecidableEq Y]
    (ch : DMBC X Y₁ Y₂) (P_CX : FinDist (C × X))
    (PC : FinDist C) (hPC : PC = finDistMap P_CX Prod.fst)
    (WX : C → FinDist X) (hmul : ∀ (c : C) (x : X), PC.prob c * (WX c).prob x = P_CX.prob (c, x))
    (projY : Y₁ × Y₂ → Y) :
    rvCondMutualInfo (auxBcJoint ch P_CX) (fun ω => ω.1.2) (fun ω => projY ω.2) (fun ω => ω.1.1) =
      ∑ c : C, PC.prob c * rvMutualInfo (finDistBind (WX c) ch.channel) Prod.fst (fun xy => projY xy.2) := by
  let Q := auxBcJoint ch P_CX
  have hm_cx : finDistMap Q (fun ω => (ω.1.1, ω.1.2)) = finDistBind PC WX := by
    dsimp only [Q, auxBcJoint]
    rw [show (fun ω : (C × X) × (Y₁ × Y₂) => (ω.1.1, ω.1.2)) = Prod.fst from rfl, finDistMap_bind_fst]
    apply finDist_eq_of_prob_eq; funext ⟨c, x⟩; simp [finDistBind_prob, hmul c x]
  have hm_cy : finDistMap Q (fun ω => (ω.1.1, projY ω.2)) = finDistBind PC (fun c =>
        finDistMap (finDistBind (WX c) ch.channel) (fun xy => projY xy.2)) := by
    apply finDist_eq_of_prob_eq; funext ⟨c, y₀⟩
    rw [finDistMap_prob, finDistBind_prob, finDistMap_prob (finDistBind (WX c) ch.channel), Finset.mul_sum]
    simp only [Q, auxBcJoint, finDistBind_prob, Fintype.sum_prod_type]; rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      by_cases hy : projY (y₁, y₂) = y₀ <;> simp [hy, ← mul_assoc, hmul c x]
    · intro c' _ hne'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hm_cxy : finDistMap Q (fun ω => (ω.1.1, (ω.1.2, projY ω.2))) = finDistBind PC (fun c =>
        finDistMap (finDistBind (WX c) ch.channel) (fun xy => (xy.1, projY xy.2))) := by
    apply finDist_eq_of_prob_eq; funext ⟨c, x, y₀⟩
    rw [finDistMap_prob, finDistBind_prob, finDistMap_prob (finDistBind (WX c) ch.channel), Finset.mul_sum]
    simp only [Q, auxBcJoint, finDistBind_prob, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c, Finset.sum_eq_single x, Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      by_cases hy : projY (y₁, y₂) = y₀ <;> simp [hy, ← mul_assoc, hmul c x]
    · intro x' _ hne'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [Prod.mk.injEq, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x' _ hne'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [Prod.mk.injEq, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro c' _ hne'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hm_c : finDistMap Q (fun ω => ω.1.1) = PC := by
    dsimp only [Q, auxBcJoint]; rw [show (fun ω : (C × X) × (Y₁ × Y₂) => ω.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← finDistMap_comp, finDistMap_bind_fst, hPC]
  have s1 : rvEntropy Q (fun ω => (ω.1.2, ω.1.1)) = rvEntropy Q (fun ω => (ω.1.1, ω.1.2)) :=
    rvEntropy_eq_of_same_fibers Q _ _ fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ => by
      simp only [Prod.mk.injEq, and_comm]
  have s2 : rvEntropy Q (fun ω => (projY ω.2, ω.1.1)) = rvEntropy Q (fun ω => (ω.1.1, projY ω.2)) :=
    rvEntropy_eq_of_same_fibers Q _ _ fun _ _ => by simp [and_comm]
  have s3 : rvEntropy Q (fun ω => (ω.1.2, projY ω.2, ω.1.1)) = rvEntropy Q (fun ω => (ω.1.1, (ω.1.2, projY ω.2))) :=
    rvEntropy_eq_of_same_fibers Q _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  unfold rvCondMutualInfo; change rvEntropy Q _ + rvEntropy Q _ - rvEntropy Q _ - rvEntropy Q _ = _; rw [s1, s2, s3]
  unfold rvEntropy
  rw [hm_cx, hm_cy, hm_c, hm_cxy, shannonEntropy_finDistBind, shannonEntropy_finDistBind, shannonEntropy_finDistBind]
  have hsum : ∑ c : C, PC.prob c * rvMutualInfo (finDistBind (WX c) ch.channel) Prod.fst (fun xy => projY xy.2) =
      (∑ c : C, PC.prob c * shannonEntropy (WX c)) +
      (∑ c : C, PC.prob c * shannonEntropy (finDistMap (finDistBind (WX c) ch.channel) (fun xy => projY xy.2))) -
      (∑ c : C, PC.prob c * shannonEntropy (finDistMap (finDistBind (WX c) ch.channel)
          (fun xy => (xy.1, projY xy.2)))) := by
    simp only [rvMutualInfo, rvEntropy, finDistMap_bind_fst, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith [hsum]
/-- Lifting `IsMoreCapable` from unconditional input distributions `P_X` to conditioned input mutual information
`I(X; Y₂ | C) ≤ I(X; Y₁ | C)` under `auxBcJoint ch P_CX`. -/
theorem isMoreCapable_condMutualInfo_le {C X Y₁ Y₂ : Type*} [Fintype C] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq C] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {ch : DMBC X Y₁ Y₂} (hMC : IsMoreCapable ch) (P_CX : FinDist (C × X)) :
    rvCondMutualInfo (auxBcJoint ch P_CX) (fun ω => ω.1.2) (fun ω => ω.2.2) (fun ω => ω.1.1) ≤
      rvCondMutualInfo (auxBcJoint ch P_CX) (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) := by
  have hne : (Finset.univ : Finset (C × X)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hs := P_CX.sum_one; rw [hemp, Finset.sum_empty] at hs; norm_num at hs
  let x₀ : X := hne.choose.2
  let PC : FinDist C := finDistMap P_CX Prod.fst
  have hPC_prob : ∀ c : C, PC.prob c = ∑ x : X, P_CX.prob (c, x) := by
    intro c; simp only [PC, finDistMap_prob, Fintype.sum_prod_type]; rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne'; simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let WX : C → FinDist X := fun c => if hc : PC.prob c = 0 then
      FinDist.finsetUniform {x₀} (Finset.singleton_nonempty x₀)
    else
      { prob := fun x => P_CX.prob (c, x) / PC.prob c,
        nonneg := fun x => div_nonneg (P_CX.nonneg (c, x)) (PC.nonneg c),
        sum_one := by rw [← Finset.sum_div, ← hPC_prob c, div_self hc] }
  have hmul : ∀ (c : C) (x : X), PC.prob c * (WX c).prob x = P_CX.prob (c, x) := by
    intro c x; dsimp only [WX]
    split_ifs with hc
    · rw [hc, zero_mul]
      have hle : P_CX.prob (c, x) ≤ ∑ x' : X, P_CX.prob (c, x') :=
        Finset.single_le_sum (fun x' _ => P_CX.nonneg (c, x')) (Finset.mem_univ x)
      linarith [P_CX.nonneg (c, x), hPC_prob c]
    · exact mul_div_cancel₀ _ hc
  rw [auxBcJoint_condMutualInfo_decomp ch P_CX PC rfl WX hmul Prod.snd,
    auxBcJoint_condMutualInfo_decomp ch P_CX PC rfl WX hmul Prod.fst]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hMC (WX c)) (PC.nonneg c)
/-- Receiver-swapped 2-receiver DM-BC `W'(y₂, y₁ | x) = W(y₁, y₂ | x)`. -/
noncomputable def DMBC.swap {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    [DecidableEq Y₁] [DecidableEq Y₂] (ch : DMBC X Y₁ Y₂) : DMBC X Y₂ Y₁ where
  channel x := finDistMap (ch.channel x) Prod.swap
/-- Receiver-swapped private-message broadcast block code. -/
def BCBlockCode.swap {X Y₁ Y₂ : Type*} {M₁ M₂ n : ℕ}
    (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) : BCBlockCode X Y₂ Y₁ M₂ M₁ n where
  enc m₂ m₁ i := code.enc m₁ m₂ i
  dec1 := code.dec2
  dec2 := code.dec1
/-- Time-shared single-letter input distribution `P_{X_Q}` of a `BCBlockCode`. -/
noncomputable def bcTimeShareInput {X : Type*} [Fintype X] [DecidableEq X]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    {Y₁ Y₂ : Type*} (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) : FinDist X :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  finDistMap (finDistProd (FinDist.uniform (Fin n))
      (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂))))
    (fun qm => code.enc qm.2.1 qm.2.2 qm.1)
/-- **Universal Single-Auxiliary Broadcast Fano Converse (`general_bc_single_aux_fano_converse`):**
For **any** 2-receiver `ch : DMBC X Y₁ Y₂` (requiring no degradation condition) and private-message `code :
BCBlockCode X Y₁ Y₂ M₁ M₂ n`, there exist `K ≥ 1` and `P_UX : FinDist (Fin K × X)` whose `X`-marginal equals
`bcTimeShareInput hM₁ hM₂ hn code` such that under `Q := auxBcJoint ch P_UX`:
- `(log₂ M₂) / n ≤ I(U; Y₂) + δ₂ / n`
- `(log₂ M₁ + log₂ M₂) / n ≤ I(U; Y₂) + I(X; Y₁ | U) + (δ₁ + δ₂) / n`. -/
theorem general_bc_single_aux_fano_converse {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    (ch : DMBC X Y₁ Y₂) (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) :
    ∃ (K : ℕ) (P_UX : FinDist (Fin K × X)), 1 ≤ K ∧ finDistMap P_UX Prod.snd = bcTimeShareInput hM₁ hM₂ hn code ∧
      let Q := auxBcJoint ch P_UX
      Real.logb 2 (M₂ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) / (n : ℝ) ∧
      (Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) +
          (fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) + fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code)) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let P := bc3BlockJoint le_rfl hM₁ hM₂ ch code.toBC3
  let Y1s : ((Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → (Fin n → Y₁) := fun ω j => (ω.2 j).1
  let Y2s : ((Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → (Fin n → Y₂) := fun ω j => (ω.2 j).2
  obtain ⟨_, _, _, h1_2, _, hf_sum21⟩ := bc3_msg_fano_decomp le_rfl hM₁ hM₂ P (finDistMap_bind_fst _ _) Y1s Y2s
      code.toBC3.dec1 code.toBC3.dec2
  change Real.logb 2 ((1 : ℕ) : ℝ) + Real.logb 2 (M₂ : ℝ) ≤ rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.2)) Y2s +
        fanoAllowance (1 * M₂) (bcErr2 hM₁ hM₂ ch code) at h1_2
  change Real.logb 2 ((1 : ℕ) : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤
      rvMutualInfo P (fun ω => ω.1.1) Y1s + rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => ω.1.1) +
        rvCondMutualInfo P (fun ω => ω.1.2.1) Y1s (fun ω => (ω.1.1, ω.1.2.2)) +
        fanoAllowance (1 * M₁) (bcErr1 hM₁ hM₂ ch code) +
        fanoAllowance (1 * M₂) (bcErr2 hM₁ hM₂ ch code) at hf_sum21
  rw [Nat.cast_one, Real.logb_one, zero_add, Nat.one_mul] at h1_2
  rw [Nat.cast_one, Real.logb_one, zero_add, Nat.one_mul, Nat.one_mul] at hf_sum21
  -- Re-index `(0, m₁, m₂) ↦ (m₂, m₁, 0)` to reuse `bc3_uvw_sum12` directly
  let codeR : BC3BlockCode X Y₁ Y₂ M₂ M₁ 1 n :=
    ⟨fun m₂ m₁ _ i => code.enc m₁ m₂ i, fun _ => (⟨0, hM₂⟩, ⟨0, hM₁⟩),
      fun y₂ => (code.dec2 y₂, ⟨0, Nat.zero_lt_one⟩)⟩
  let P' := bc3BlockJoint hM₂ hM₁ le_rfl ch codeR
  let reidx : ((Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) → ((Fin M₂ × Fin M₁ × Fin 1) × (Fin n → Y₁ × Y₂)) :=
    fun ω => ((ω.1.2.2, ω.1.2.1, ω.1.1), ω.2)
  have hP'_eq : finDistMap P reidx = P' := by
    apply finDist_eq_of_prob_eq; funext ⟨⟨m₂, m₁, z⟩, y⟩; rw [finDistMap_prob, Finset.sum_eq_single ((z, m₁, m₂), y)]
    · simp only [reidx, ↓reduceIte, P, P', bc3BlockJoint, finDistBind_prob, finDistProd_prob,
        FinDist.uniform_prob, Fintype.card_fin, Nat.cast_one, inv_one, BCBlockCode.toBC3, codeR]
      ring
    · rintro ⟨⟨z', m₁', m₂'⟩, y'⟩ _ hne
      have hc : ¬(reidx ((z', m₁', m₂'), y') = ((m₂, m₁, z), y)) := by
        dsimp only [reidx]; intro h; exact hne (Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2
          (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1
            (Prod.mk.inj (Prod.mk.inj h).1).1)) (Prod.mk.inj h).2)
      simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Push the `P` multi-letter mutual informations forward along `reidx` onto `P'`
  have h0_fin1 : rvMutualInfo P (fun ω => ω.1.1) Y1s = 0 := by
    unfold rvMutualInfo
    have s1 := rvEntropy_eq_of_same_fibers P (fun ω => (ω.1.1, Y1s ω)) Y1s
      (fun a b => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (Subsingleton.elim _ _) h⟩)
    have hH0 : rvEntropy P (fun ω => ω.1.1) = 0 := by
      have hle := rvEntropy_le_logb_card P (fun ω => ω.1.1)
      have hnn : 0 ≤ rvEntropy P (fun ω => ω.1.1) := shannonEntropy_nonneg _
      rw [Fintype.card_fin, Nat.cast_one, Real.logb_one] at hle; linarith
    linarith
  have heq_m2 : rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.2)) Y2s =
      rvMutualInfo P' (fun ω => ω.1.1) (fun ω j => (ω.2 j).2) := by
    have h1 : rvMutualInfo P (fun ω => (ω.1.1, ω.1.2.2)) Y2s = rvMutualInfo P (fun ω => ω.1.2.2) Y2s := by
      unfold rvMutualInfo
      have s1 := rvEntropy_eq_of_same_fibers P (fun ω => (ω.1.1, ω.1.2.2)) (fun ω => ω.1.2.2)
        (fun _ _ => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (Subsingleton.elim _ _) h⟩)
      have s2 := rvEntropy_eq_of_same_fibers P (fun ω => ((ω.1.1, ω.1.2.2), Y2s ω)) (fun ω => (ω.1.2.2, Y2s ω))
        (fun _ _ => ⟨fun h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2,
          fun h => Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩)
      linarith
    exact h1.trans (rvMutualInfo_eq_of_finDistMap_eq P P' reidx id
      (by rw [finDistMap_id]; exact hP'_eq) (fun t => t.1.1) (fun t j => (t.2 j).2))
  have heq_cm2 : rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => ω.1.1) =
      rvMutualInfo P' (fun ω => ω.1.1) (fun ω j => (ω.2 j).2) := by
    have h1 : rvCondMutualInfo P (fun ω => ω.1.2.2) Y2s (fun ω => ω.1.1) = rvMutualInfo P (fun ω => ω.1.2.2) Y2s := by
      unfold rvCondMutualInfo rvMutualInfo
      have s1 := rvEntropy_eq_of_same_fibers P (fun ω => (ω.1.2.2, ω.1.1)) (fun ω => ω.1.2.2)
        (fun _ _ => ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h (Subsingleton.elim _ _)⟩)
      have s2 := rvEntropy_eq_of_same_fibers P (fun ω => (Y2s ω, ω.1.1)) Y2s
        (fun _ _ => ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h (Subsingleton.elim _ _)⟩)
      have s3 := rvEntropy_eq_of_same_fibers P (fun ω => (ω.1.2.2, Y2s ω, ω.1.1)) (fun ω => (ω.1.2.2, Y2s ω))
        (fun _ _ => ⟨fun h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1,
          fun h => Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj h).2 (Subsingleton.elim _ _))⟩)
      have hH0 : rvEntropy P (fun ω => ω.1.1) = 0 := by
        have hle := rvEntropy_le_logb_card P (fun ω => ω.1.1)
        have hnn : 0 ≤ rvEntropy P (fun ω => ω.1.1) := shannonEntropy_nonneg _
        rw [Fintype.card_fin, Nat.cast_one, Real.logb_one] at hle; linarith
      linarith
    exact h1.trans (rvMutualInfo_eq_of_finDistMap_eq P P' reidx id
      (by rw [finDistMap_id]; exact hP'_eq) (fun t => t.1.1) (fun t j => (t.2 j).2))
  have heq_cm1 : rvCondMutualInfo P (fun ω => ω.1.2.1) Y1s (fun ω => (ω.1.1, ω.1.2.2)) =
      rvCondMutualInfo P' (fun ω => ω.1.2.1) (fun ω j => (ω.2 j).1) (fun ω => ω.1.1) := by
    have h1 := rvCondMutualInfo_congr_equiv P (fun ω => ω.1.2.1) (fun ω => ω.1.2.1) Y1s Y1s
      (fun ω => (ω.1.1, ω.1.2.2)) (fun ω => ω.1.2.2)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (Subsingleton.elim _ _) h⟩)
    exact h1.trans (rvCondMutualInfo_eq_of_finDistMap_eq P P' reidx id (by rw [finDistMap_id]; exact hP'_eq)
      (fun t => t.1.2.1) (fun t j => (t.2 j).1) (fun t => t.1.1))
  dsimp only [Function.comp_def, id, reidx, Y1s, Y2s] at heq_m2 heq_cm2 heq_cm1
  -- Apply `bc3_uvw_sum12` on `P'` with `Vi := Wi` (since `M₂' = 1`)
  let Wraw := Fin n × Fin M₂ × (Fin n → Option Y₁) × (Fin n → Option Y₂)
  let Kw := Fintype.card Wraw
  let eW : Wraw ≃ Fin Kw := Fintype.equivFin Wraw
  have hKw1 : 1 ≤ Kw := by
    have : Nonempty Wraw := ⟨(⟨0, hn⟩, ⟨0, hM₂⟩, fun _ => none, fun _ => none)⟩; exact Fintype.card_pos
  let Uraw := Fin M₁ × Fin Kw
  let Ku := Fintype.card Uraw
  let eU : Uraw ≃ Fin Ku := Fintype.equivFin Uraw
  let Wi : Fin n → ((Fin M₂ × Fin M₁ × Fin 1) × (Fin n → Y₁ × Y₂)) → Fin Kw :=
    fun i ω => eW (i, ω.1.1, prefMask (fun j => (ω.2 j).1) i.1, suffMask (fun j => (ω.2 j).2) (i.1 + 1))
  let Ui : Fin n → ((Fin M₂ × Fin M₁ × Fin 1) × (Fin n → Y₁ × Y₂)) → Fin Ku := fun i ω => eU (ω.1.2.1, Wi i ω)
  have hWi_indep : ∀ (i : Fin n) (m : Fin M₂ × Fin M₁ × Fin 1) (y y' : Fin n → Y₁ × Y₂),
      (∀ j : Fin n, j ≠ i → y j = y' j) → Wi i (m, y) = Wi i (m, y') := by
    intro i m y y' hj; dsimp only [Wi]; congr 1
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · funext j; simp only [prefMask]; split_ifs with hlt
      · exact congrArg (some ∘ Prod.fst) (hj j (fun heq => by subst heq; omega))
      · rfl
    · funext j; simp only [suffMask]; split_ifs with hle
      · exact congrArg (some ∘ Prod.snd) (hj j (fun heq => by subst heq; omega))
      · rfl
  let Ai : Fin n → ((Fin M₂ × Fin M₁ × Fin 1) × (Fin n → Y₁ × Y₂)) → Fin Kw × Fin Ku := fun i ω => (Wi i ω, Ui i ω)
  have hAi_indep : ∀ (i : Fin n) (m : Fin M₂ × Fin M₁ × Fin 1) (y y' : Fin n → Y₁ × Y₂),
      (∀ j : Fin n, j ≠ i → y j = y' j) → Ai i (m, y) = Ai i (m, y') := by
    intro i m y y' hj; have hw := hWi_indep i m y y' hj; dsimp only [Ai, Ui]; rw [hw]
  let Pt' := finDistProd (FinDist.uniform (Fin n)) P'
  let encR : (Fin M₂ × Fin M₁ × Fin 1) → Fin n → X := fun m i => code.enc m.2.1 m.1 i
  let P_WUX : FinDist ((Fin Kw × Fin Ku) × X) := finDistMap Pt' (fun qω => (Ai qω.1 qω.2, encR qω.2.1 qω.1))
  have hQ_eq : finDistMap Pt' (fun qω => ((Ai qω.1 qω.2, encR qω.2.1 qω.1), qω.2.2 qω.1)) = auxBcJoint ch P_WUX :=
    bc3_timeshare_eq_auxBcJoint hn hM₂ hM₁ le_rfl ch codeR Ai
      (fun wu => (eW.symm wu.1).1) (fun i ω => by simp [Ai, Wi]) hAi_indep
  have hsum := bc3_uvw_sum12 hM₂ hM₁ le_rfl ch codeR P' rfl Wi Ui Wi
    (fun i a b => (eW.injective.eq_iff).trans (by dsimp only [Wraw]; simp only [Prod.mk.injEq, true_and]))
    (fun i a b => eU.injective.eq_iff)
    (fun i a b => ⟨fun h => Prod.ext (Subsingleton.elim _ _) h, fun h => (Prod.mk.inj h).2⟩)
  have hV_zero : ∀ i : Fin n, rvCondMutualInfo P' (Wi i) (fun ω => (ω.2 i).2) (Ui i) = 0 := by
    intro i; unfold rvCondMutualInfo
    have hwu : ∀ a b, Ui i a = Ui i b → Wi i a = Wi i b := fun a b h => (Prod.mk.inj (eU.injective h)).2
    have s1 := rvEntropy_eq_of_same_fibers P' (fun ω => (Wi i ω, Ui i ω)) (Ui i)
      (fun a b => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (hwu a b h) h⟩)
    have s2 := rvEntropy_eq_of_same_fibers P' (fun ω => (Wi i ω, (ω.2 i).2, Ui i ω)) (fun ω => ((ω.2 i).2, Ui i ω))
      (fun a b => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (hwu a b (Prod.mk.inj h).2) h⟩)
    linarith
  simp_rw [hV_zero, add_zero] at hsum
  have hb2_sum : Real.logb 2 (M₂ : ℝ) ≤ (∑ i : Fin n, rvMutualInfo P' (Wi i) (fun ω => (ω.2 i).2)) +
        fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) := by
    have h2 : rvMutualInfo P' (fun ω => ω.1.1) (fun ω j => (ω.2 j).2) ≤
        ∑ i : Fin n, rvMutualInfo P' (Wi i) (fun ω => (ω.2 i).2) := by
      rw [rvMutualInfo_eq_condMutualInfo_unit P' (fun ω => ω.1.1) (fun ω j => (ω.2 j).2),
        rvCondMutualInfo_seq_chain_rev P' (fun ω => ω.1.1) (fun ω j => (ω.2 j).2) (fun _ => ())]
      refine Finset.sum_le_sum fun i _ => rvCondMutualInfo_le_of_proj P' (fun ω => ω.1.1) (fun ω => (ω.2 i).2)
          (fun ω => (suffMask (fun j => (ω.2 j).2) (i.1 + 1), ())) (Wi i)
          (fun w => ((eW.symm w).2.1, ((eW.symm w).2.2.2, ()))) (fun ω => by simp [Wi])
    linarith [h1_2, heq_m2, h2]
  have hmi_W2 := bc3_ts_mi ch P' Ai encR P_WUX hQ_eq Wi Prod.fst (fun _ _ => rfl)
    (fun w => (eW.symm w).1) (fun j ω' => by simp [Wi]) Prod.snd
  have hcmi_U1W := bc3_ts_cmi ch P' Ai encR P_WUX hQ_eq Ui Wi Prod.snd Prod.fst
    (fun _ _ => rfl) (fun _ _ => rfl) (fun w => (eW.symm w).1) (fun j ω' => by simp [Wi]) Prod.fst
  -- Marginalize `U` out of `P_WUX` to `P_WX : FinDist (Fin Kw × X)` using `I(U; Y₁ | W) ≤ I(X; Y₁ | W)`
  let Q2 := auxBcJoint ch P_WUX
  let P_WX : FinDist (Fin Kw × X) := finDistMap P_WUX (fun wux => (wux.1.1, wux.2))
  have hmap_wx : finDistMap Q2 (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) = auxBcJoint ch P_WX :=
    auxBcJoint_map_aux ch P_WUX Prod.fst
  have hcdpi : rvCondMutualInfo Q2 (fun ω => ω.1.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1.1) ≤
      rvCondMutualInfo Q2 (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1.1) := by
    have h0_y1 := (auxBcJoint_y1_chain ch P_WUX).1
    have h0_uw : rvCondMutualInfo Q2 (fun ω => ω.2.1) (fun ω => ω.1.1.2) (fun ω => (ω.1.2, ω.1.1.1)) = 0 := by
      have hnn1 := rvCondMutualInfo_nonneg Q2 (fun ω => ω.2.1) (fun ω => ω.1.1.2) (fun ω => (ω.1.2, ω.1.1.1))
      have hnn2 := rvCondMutualInfo_nonneg Q2 (fun ω => ω.2.1) (fun ω => ω.1.1.1) (fun ω => ω.1.2)
      unfold rvCondMutualInfo at h0_y1 hnn1 hnn2 ⊢
      have r1 := rvEntropy_eq_of_same_fibers Q2 (fun ω => (ω.1.1, ω.1.2))
        (fun ω => (ω.1.1.2, (ω.1.2, ω.1.1.1)))
        (fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ => by simp only [Prod.mk.injEq]; tauto)
      have r2 := rvEntropy_eq_of_same_fibers Q2 (fun ω => (ω.1.1, ω.2.1, ω.1.2))
        (fun ω => (ω.2.1, ω.1.1.2, (ω.1.2, ω.1.1.1)))
        (fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ => by simp only [Prod.mk.injEq]; tauto)
      have r3 := rvEntropy_eq_of_same_fibers Q2 (fun ω => (ω.1.1.1, ω.1.2)) (fun ω => (ω.1.2, ω.1.1.1))
        (fun _ _ => by simp [and_comm])
      have r4 := rvEntropy_eq_of_same_fibers Q2 (fun ω => (ω.2.1, ω.1.1.1, ω.1.2))
        (fun ω => (ω.2.1, (ω.1.2, ω.1.1.1))) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
      linarith
    have hcd := cond_data_processing_ineq Q2 (fun ω => ω.2.1) (fun ω => ω.1.2)
      (fun ω => ω.1.1.2) (fun ω => ω.1.1.1) ((rvCondMutualInfo_eq_zero_iff _ _ _ _).mp h0_uw)
    linarith [rvCondMutualInfo_symm Q2 (fun ω => ω.1.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1.1),
      rvCondMutualInfo_symm Q2 (fun ω => ω.2.1) (fun ω => ω.1.2) (fun ω => ω.1.1.1)]
  have eW2 := rvMutualInfo_eq_of_finDistMap_eq Q2 (auxBcJoint ch P_WX)
    (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hmap_wx) (fun t => t.1.1) (fun t => t.2.2)
  have eX1W := rvCondMutualInfo_eq_of_finDistMap_eq Q2 (auxBcJoint ch P_WX)
    (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hmap_wx)
    (fun t => t.1.2) (fun t => t.2.1) (fun t => t.1.1)
  dsimp only [Function.comp_def, id] at eW2 eX1W
  have hX_marg : finDistMap P_WX Prod.snd = bcTimeShareInput hM₁ hM₂ hn code := by
    have hc1 : finDistMap P_WX Prod.snd = finDistMap Pt' (fun qω => code.enc qω.2.1.2.1 qω.2.1.1 qω.1) := by
      dsimp only [P_WX, P_WUX]; rw [finDistMap_comp, finDistMap_comp]; rfl
    rw [hc1]; unfold bcTimeShareInput
    have hPt'_m : finDistMap Pt' (fun qω => (qω.1, qω.2.1.2.1, qω.2.1.1)) = finDistProd (FinDist.uniform (Fin n))
          (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin M₂))) := by
      apply finDist_eq_of_prob_eq; funext ⟨i, m₁, m₂⟩; rw [finDistMap_prob]
      have hPM' : finDistMap P' Prod.fst = finDistProd (FinDist.uniform (Fin M₂))
            (finDistProd (FinDist.uniform (Fin M₁)) (FinDist.uniform (Fin 1))) := finDistMap_bind_fst _ _
      simp only [Pt', finDistProd_prob, Fintype.sum_prod_type]; rw [Finset.sum_eq_single i]
      · trans ∑ m₂' : Fin M₂, ∑ m₁' : Fin M₁, ∑ z : Fin 1, if (i, m₁', m₂') = (i, m₁, m₂) then
              (FinDist.uniform (Fin n)).prob i * (finDistMap P' Prod.fst).prob (m₂', m₁', z) else 0
        · refine Finset.sum_congr rfl fun m₂' _ => Finset.sum_congr rfl fun m₁' _ => Finset.sum_congr rfl fun z _ => ?_
          by_cases hm : (i, m₁', m₂') = (i, m₁, m₂)
          · simp only [hm, ↓reduceIte, ← Finset.mul_sum, P', bc3BlockJoint, finDistBind_prob]
            rw [finDistMap_bind_fst, (finDistPi _).sum_one, mul_one]
          · simp [hm]
        · rw [Finset.sum_eq_single m₂, Finset.sum_eq_single m₁, Finset.sum_eq_single (⟨0, Nat.zero_lt_one⟩ : Fin 1)]
          · simp only [↓reduceIte, hPM', finDistProd_prob, FinDist.uniform_prob, Fintype.card_fin,
              Nat.cast_one, inv_one]; ring
          · intro z _ hne; exact absurd (Subsingleton.elim _ _) hne
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro m₁' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro m₂' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← hPt'_m, finDistMap_comp]; rfl
  have hdiv_le : ∀ {a b c : ℝ}, a ≤ b + c → a / (n : ℝ) ≤ (n : ℝ)⁻¹ * b + c / (n : ℝ) := fun hab => by
    rw [div_eq_inv_mul, div_eq_inv_mul _, ← mul_add]; exact mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hn_pos.le)
  refine ⟨Kw, P_WX, hKw1, hX_marg, (hdiv_le hb2_sum).trans (by linarith [hmi_W2, eW2]), ?_⟩
  have hsum_all : Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ) ≤
      (∑ i : Fin n, (rvMutualInfo P' (Wi i) (fun ω => (ω.2 i).2) +
        rvCondMutualInfo P' (Ui i) (fun ω => (ω.2 i).1) (Wi i))) +
      (fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) + fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code)) := by
    have hnn_z := rvCondMutualInfo_nonneg P' (fun ω => ω.1.2.2) (fun ω j => (ω.2 j).2) (fun ω => (ω.1.1, ω.1.2.1))
    dsimp only [Y1s, Y2s] at hf_sum21 h0_fin1; rw [Finset.sum_add_distrib] at hsum ⊢
    linarith [hf_sum21, h0_fin1, heq_cm2, heq_cm1, hsum, hnn_z]
  have hd := hdiv_le hsum_all
  simp only [Finset.sum_add_distrib, mul_add] at hd; linarith [hd, hmi_W2, hcmi_U1W, hcdpi, eW2, eX1W]
/-- **El Gamal (1979) More-Capable Broadcast Channel Fano Converse (`moreCapable_bc_fano_converse`):**
If `ch : DMBC X Y₁ Y₂` is more capable (`IsMoreCapable ch`), then for every private-message `code : BCBlockCode X Y₁
Y₂ M₁ M₂ n`, there exist `K ≥ 1` and `P_UX : FinDist (Fin K × X)` such that under the **same** joint law `Q :=
auxBcJoint ch P_UX`:
- `(log₂ M₂) / n ≤ I(U; Y₂) + δ₂ / n`
- `(log₂ M₁ + log₂ M₂) / n ≤ I(U; Y₂) + I(X; Y₁ | U) + (δ₁ + δ₂) / n`
- `(log₂ M₁ + log₂ M₂) / n ≤ I(X; Y₁) + (δ₁ + δ₂) / n`. -/
theorem moreCapable_bc_fano_converse {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    {ch : DMBC X Y₁ Y₂} (hMC : IsMoreCapable ch) (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) :
    ∃ (K : ℕ) (P_UX : FinDist (Fin K × X)), 1 ≤ K ∧
      let Q := auxBcJoint ch P_UX
      Real.logb 2 (M₂ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) / (n : ℝ) ∧
      (Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) +
          (fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) + fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code)) / (n : ℝ) ∧
      (Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) +
          (fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) + fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code)) / (n : ℝ) := by
  obtain ⟨K, P_UX, hK1, hXmU, hb2, hbsum1⟩ := general_bc_single_aux_fano_converse hM₁ hM₂ hn ch code
  obtain ⟨Kt, P_TX, _, hXmT, _, hbsum_sw⟩ := general_bc_single_aux_fano_converse hM₂ hM₁ hn ch.swap code.swap
  have herr_sw : bcErr1 hM₂ hM₁ ch.swap code.swap = bcErr2 hM₁ hM₂ ch code ∧
      bcErr2 hM₂ hM₁ ch.swap code.swap = bcErr1 hM₁ hM₂ ch code := by
    let swMap : ((Fin 1 × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) ≃ ((Fin 1 × Fin M₂ × Fin M₁) × (Fin n → Y₂ × Y₁)) :=
      { toFun := fun ω => ((ω.1.1, ω.1.2.2, ω.1.2.1), fun i => (ω.2 i).swap)
        invFun := fun ω => ((ω.1.1, ω.1.2.2, ω.1.2.1), fun i => (ω.2 i).swap)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    have hprob_sw : ∀ ω, (bc3BlockJoint le_rfl hM₂ hM₁ ch.swap code.swap.toBC3).prob (swMap ω) =
        (bc3BlockJoint le_rfl hM₁ hM₂ ch code.toBC3).prob ω := by
      intro ⟨⟨z, m₁, m₂⟩, y⟩
      have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
      have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
      simp only [bc3BlockJoint, finDistBind_prob, finDistProd_prob, FinDist.uniform_prob, Fintype.card_fin,
        finDistPi_prob, swMap, Equiv.coe_fn_mk, DMBC.swap, BCBlockCode.swap, BCBlockCode.toBC3]
      have hprod : (∏ i : Fin n, (finDistMap (ch.channel (code.enc m₁ m₂ i)) Prod.swap).prob (y i).swap) =
          ∏ i : Fin n, (ch.channel (code.enc m₁ m₂ i)).prob (y i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [finDistMap_prob, Finset.sum_eq_single (y i)]
        · simp
        · intro y' _ hne; have hc : ¬(y'.swap = (y i).swap) := fun h => hne (Prod.swap_inj.mp h); simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hprod]; ring
    exact ⟨by unfold bcErr1 bcErr2 bc3Err1 bc3Err2 errorProb; rw [← swMap.sum_comp]
              exact Finset.sum_congr rfl fun ω _ => by rw [hprob_sw ω]; rfl,
           by unfold bcErr2 bcErr1 bc3Err2 bc3Err1 errorProb; rw [← swMap.sum_comp]
              exact Finset.sum_congr rfl fun ω _ => by rw [hprob_sw ω]; rfl⟩
  have hQ_sw : finDistMap (auxBcJoint ch P_TX) (fun ω => (ω.1, ω.2.swap)) = auxBcJoint ch.swap P_TX := by
    apply finDist_eq_of_prob_eq; funext ⟨tx, y₂₁⟩
    rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single tx, Finset.sum_eq_single y₂₁.swap]
    · simp only [Prod.swap_swap, ↓reduceIte, auxBcJoint, finDistBind_prob, DMBC.swap]
      rw [finDistMap_prob, Finset.sum_eq_single y₂₁.swap]
      · simp
      · intro y' _ hne; have hc : ¬(y'.swap = y₂₁) := fun h => hne (by rw [← h, Prod.swap_swap]); simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y' _ hne
      have hc : ¬((tx, y'.swap) = (tx, y₂₁)) := fun h => hne (by rw [← (Prod.mk.inj h).2, Prod.swap_swap]); simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro tx' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have eT1 := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_TX) (auxBcJoint ch.swap P_TX)
    (fun ω => (ω.1, ω.2.swap)) id (by rw [finDistMap_id]; exact hQ_sw) (fun t => t.1.1) (fun t => t.2.2)
  have eXT2 := rvCondMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_TX) (auxBcJoint ch.swap P_TX)
    (fun ω => (ω.1, ω.2.swap)) id (by rw [finDistMap_id]; exact hQ_sw)
    (fun t => t.1.2) (fun t => t.2.1) (fun t => t.1.1)
  dsimp only [Function.comp_def, id, Prod.swap] at eT1 eXT2
  have hmc_T := isMoreCapable_condMutualInfo_le hMC P_TX
  have hchain_TX := (auxBcJoint_y1_chain ch P_TX).2
  have hXm_sw : bcTimeShareInput hM₂ hM₁ hn code.swap = bcTimeShareInput hM₁ hM₂ hn code := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
    have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩; apply finDist_eq_of_prob_eq; funext x
    simp only [bcTimeShareInput, finDistMap_prob, finDistProd_prob, FinDist.uniform_prob,
      Fintype.card_fin, Fintype.sum_prod_type, BCBlockCode.swap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => by split_ifs <;> ring
  have hXY_eq : finDistMap (auxBcJoint ch P_TX) (fun ω => (ω.1.2, ω.2.1)) =
      finDistMap (auxBcJoint ch P_UX) (fun ω => (ω.1.2, ω.2.1)) := by
    have hxy : ∀ {k : ℕ} (PA : FinDist (Fin k × X)), finDistMap (auxBcJoint ch PA) (fun ω => (ω.1.2, ω.2.1)) =
          finDistBind (finDistMap PA Prod.snd) (dmbcMarg1 ch) := by
      intro k PA; apply finDist_eq_of_prob_eq; funext ⟨x, y₁⟩
      rw [finDistMap_prob, finDistBind_prob, finDistMap_prob, dmbcMarg1_prob, Finset.sum_mul]
      simp only [auxBcJoint, finDistBind_prob, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y₁, Finset.mul_sum]
        · simp
        · intro y₁' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hxy P_TX, hxy P_UX, hXmT, hXm_sw, hXmU]
  have hIX1_eq := rvMutualInfo_eq_of_finDistMap_eq (auxBcJoint ch P_TX) (auxBcJoint ch P_UX)
    (fun ω => (ω.1.2, ω.2.1)) (fun ω => (ω.1.2, ω.2.1)) hXY_eq Prod.fst Prod.snd
  dsimp only [Function.comp_def] at hIX1_eq
  refine ⟨K, P_UX, hK1, hb2, hbsum1, ?_⟩
  rw [herr_sw.1, herr_sw.2, add_comm (Real.logb 2 (M₂ : ℝ)), add_comm (fanoAllowance M₂ _)] at hbsum_sw
  linarith [hbsum_sw, eT1, eXT2, hmc_T, hchain_TX, hIX1_eq]
/-- **El Gamal (1979) / Körner–Marton (1977) Less-Noisy Broadcast Channel Fano Converse
(`lessNoisy_bc_fano_converse`):** When `ch : DMBC X Y₁ Y₂` is less noisy (`IsLessNoisy ch`), for **every** `P_UX`
under `Q := auxBcJoint ch P_UX` one automatically has `I(U; Y₂) + I(X; Y₁ | U) ≤ I(X; Y₁)` (so the third
more-capable sum-rate constraint is dominated by `I(U; Y₂) + I(X; Y₁ | U)`), and every block code satisfies `(log₂
M₂) / n ≤ I(U; Y₂) + δ₂ / n` and `(log₂ M₁ + log₂ M₂) / n ≤ I(U; Y₂) + I(X; Y₁ | U) + (δ₁ + δ₂) / n`. -/
theorem lessNoisy_bc_fano_converse {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    {ch : DMBC X Y₁ Y₂} (hLN : IsLessNoisy ch) (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n) :
    (∀ (K : ℕ) (P_UX : FinDist (Fin K × X)),
      let Q := auxBcJoint ch P_UX
      rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
        rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) ≤
        rvMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1)) ∧
    ∃ (K : ℕ) (P_UX : FinDist (Fin K × X)), 1 ≤ K ∧
      let Q := auxBcJoint ch P_UX
      Real.logb 2 (M₂ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) / (n : ℝ) ∧
      (Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) +
          (fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) + fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code)) / (n : ℝ) := by
  refine ⟨fun K P_UX => by linarith [hLN K P_UX, (auxBcJoint_y1_chain ch P_UX).2], ?_⟩
  obtain ⟨K, P_UX, hK1, _, hb2, hbsum⟩ := general_bc_single_aux_fano_converse hM₁ hM₂ hn ch code
  exact ⟨K, P_UX, hK1, hb2, hbsum⟩
end MultiLetterConverses
/-! ## Section 3: Marton (1979) Correlated-Auxiliary Inner Bound, Fourier–Motzkin Elimination, & UVW Containment -/
section MartonInnerAndOuterBounds
/-- **Marton (1979) Private-Message Correlated-Auxiliary Inner Bound (`InMartonPrivateInner`):**
Achievable private-message rate pairs `(R₁, R₂)` satisfying `R₁ ≤ I(U₁; Y₁)`, `R₂ ≤ I(U₂; Y₂)`, and `R₁ + R₂ ≤ I(U₁;
Y₁) + I(U₂; Y₂) - I(U₁; U₂)` for some finite auxiliary distribution `P_{U₁, U₂, X}`. -/
def InMartonPrivateInner {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] (ch : DMBC X Y₁ Y₂) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∃ (Ku₁ Ku₂ : ℕ) (P_U1U2X : FinDist ((Fin Ku₁ × Fin Ku₂) × X)),
    1 ≤ Ku₁ ∧ 1 ≤ Ku₂ ∧
    let Q := auxBcJoint ch P_U1U2X
    R₁ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) ∧
    R₂ ≤ rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) ∧
    R₁ + R₂ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
      rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) -
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2)
/-- **Marton (1979) Common-plus-Private Inner Bound (`InMartonCommonInner`):**
Rate triples `(R₀, R₁, R₂)` combining superposition of a common cloud center `W` with correlated binning auxiliaries
`(U₁, U₂)` given `W`. -/
def InMartonCommonInner {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    (ch : DMBC X Y₁ Y₂) (R₀ R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∃ (Kw Ku₁ Ku₂ : ℕ) (P_WU1U2X : FinDist ((Fin Kw × Fin Ku₁ × Fin Ku₂) × X)),
    1 ≤ Kw ∧ 1 ≤ Ku₁ ∧ 1 ≤ Ku₂ ∧
    let Q := auxBcJoint ch P_WU1U2X
    R₀ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) ∧
    R₀ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) ∧
    R₀ + R₁ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.1) ∧
    R₀ + R₂ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.1) ∧
    R₀ + R₁ + R₂ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.1) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.1) -
      rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.1.1.2.2) (fun ω => ω.1.1.1) ∧
    R₀ + R₁ + R₂ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.1) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.1) -
      rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.1.1.2.2) (fun ω => ω.1.1.1)
/-- **Nair–El Gamal (2007) Single-Letter UVW Outer Region (`InNairElGamalOuter`):**
Single-letter rate triples `(R₀, R₁, R₂)` cut out by `nair_el_gamal_uvw_fano_converse`. -/
def InNairElGamalOuter {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    (ch : DMBC X Y₁ Y₂) (R₀ R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₀ ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∃ (Kw Ku Kv : ℕ) (P_WUVX : FinDist ((Fin Kw × Fin Ku × Fin Kv) × X)),
    1 ≤ Kw ∧ 1 ≤ Ku ∧ 1 ≤ Kv ∧
    let Q := auxBcJoint ch P_WUVX
    R₀ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) ∧
    R₀ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) ∧
    R₀ + R₁ ≤ rvMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) ∧
    R₀ + R₂ ≤ rvMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) ∧
    R₀ + R₁ + R₂ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.1) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.2.1) ∧
    R₀ + R₁ + R₂ ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.1) +
      rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.2.2)
/-- **Marton (1979) Random-Binning Fourier–Motzkin Elimination (`marton_fourier_motzkin_elimination`):**
For `0 ≤ I₁₂` (corresponding to `I(U₁; U₂) ≥ 0`), nonnegatively allocating auxiliary bin-index rates `(R₁', R₂')`
satisfying the mutual-covering threshold `I₁₂ ≤ R₁' + R₂'` and joint-typicality decoding thresholds `R₁ + R₁' ≤ I₁`,
`R₂ + R₂' ≤ I₂` is equivalent to Marton's pentagon `R₁ ≤ I₁`, `R₂ ≤ I₂`, and `R₁ + R₂ ≤ I₁ + I₂ - I₁₂`. -/
theorem marton_fourier_motzkin_elimination {R₁ R₂ I₁ I₂ I₁₂ : ℝ} (hI₁₂ : 0 ≤ I₁₂) :
    (∃ R₁' R₂' : ℝ, 0 ≤ R₁' ∧ 0 ≤ R₂' ∧ I₁₂ ≤ R₁' + R₂' ∧ R₁ + R₁' ≤ I₁ ∧ R₂ + R₂' ≤ I₂) ↔
      (R₁ ≤ I₁ ∧ R₂ ≤ I₂ ∧ R₁ + R₂ ≤ I₁ + I₂ - I₁₂) := by
  constructor
  · rintro ⟨R₁', R₂', h1, h2, hcov, hd1, hd2⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, hsum⟩
    refine ⟨min (I₁ - R₁) I₁₂, I₁₂ - min (I₁ - R₁) I₁₂, le_min (by linarith) hI₁₂,
      sub_nonneg.mpr (min_le_right _ _), by linarith, by linarith [min_le_left (I₁ - R₁) I₁₂], ?_⟩
    rcases le_total (I₁ - R₁) I₁₂ with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
/-- Joint-embedding chain identity `I(W; Y) + I(U; Y | W) = I(e(W, U); Y)` and `I(e(W, U); Y | W) = I(U; Y | W)`. -/
private theorem marton_w_side_chain {Ω W A Y : Type*} [Fintype Ω] [Fintype W] [Fintype A] [Fintype Y]
    [DecidableEq W] [DecidableEq A] [DecidableEq Y] {K : ℕ}
    (Q : FinDist Ω) (w : Ω → W) (u : Ω → A) (y : Ω → Y) (e : (W × A) ≃ Fin K) :
    (rvMutualInfo Q w y + rvCondMutualInfo Q u y w = rvMutualInfo Q (fun ω => e (w ω, u ω)) y) ∧
    (rvCondMutualInfo Q (fun ω => e (w ω, u ω)) y w = rvCondMutualInfo Q u y w) := by
  have s1 := rvEntropy_eq_of_same_fibers Q (fun ω => (u ω, w ω)) (fun ω => e (w ω, u ω))
    (fun _ _ => by simp only [e.injective.eq_iff, Prod.mk.injEq, and_comm])
  have s2 := rvEntropy_eq_of_same_fibers Q (fun ω => (y ω, w ω)) (fun ω => (w ω, y ω)) (fun _ _ => by simp [and_comm])
  have s3 := rvEntropy_eq_of_same_fibers Q (fun ω => (u ω, y ω, w ω)) (fun ω => (e (w ω, u ω), y ω))
    (fun _ _ => by simp only [Prod.mk.injEq, e.injective.eq_iff]; tauto)
  have s4 := rvEntropy_eq_of_same_fibers Q (fun ω => (e (w ω, u ω), w ω)) (fun ω => (u ω, w ω))
    (fun _ _ => by simp only [Prod.mk.injEq, e.injective.eq_iff]; tauto)
  have s5 := rvEntropy_eq_of_same_fibers Q (fun ω => (e (w ω, u ω), y ω, w ω)) (fun ω => (u ω, y ω, w ω))
    (fun _ _ => by simp only [Prod.mk.injEq, e.injective.eq_iff]; tauto)
  unfold rvMutualInfo rvCondMutualInfo; dsimp only; exact ⟨by linarith, by linarith⟩
/-- Marton-to-UVW conditional mutual information slack `I(U₂; Y | W) - I(U₁; U₂ | W) ≤ I(e₂(W, U₂); Y | e₁(W, U₁))`. -/
private theorem marton_w_slack_le {Ω W A₁ A₂ Y : Type*} [Fintype Ω] [Fintype W] [Fintype A₁] [Fintype A₂] [Fintype Y]
    [DecidableEq W] [DecidableEq A₁] [DecidableEq A₂] [DecidableEq Y] {K₁ K₂ : ℕ}
    (Q : FinDist Ω) (w : Ω → W) (u₁ : Ω → A₁) (u₂ : Ω → A₂) (y : Ω → Y)
    (e₁ : (W × A₁) ≃ Fin K₁) (e₂ : (W × A₂) ≃ Fin K₂) :
    rvCondMutualInfo Q u₂ y w - rvCondMutualInfo Q u₁ u₂ w ≤
      rvCondMutualInfo Q (fun ω => e₂ (w ω, u₂ ω)) y (fun ω => e₁ (w ω, u₁ ω)) := by
  have hnn := rvCondMutualInfo_nonneg Q u₁ u₂ (fun ω => (w ω, y ω))
  unfold rvCondMutualInfo at hnn ⊢; dsimp only at hnn ⊢
  have s1 := rvEntropy_eq_of_same_fibers Q (fun ω => (e₂ (w ω, u₂ ω), e₁ (w ω, u₁ ω))) (fun ω => (u₁ ω, u₂ ω, w ω))
    (fun _ _ => by simp only [Prod.mk.injEq, e₁.injective.eq_iff, e₂.injective.eq_iff]; tauto)
  have s2 := rvEntropy_eq_of_same_fibers Q (fun ω => (y ω, e₁ (w ω, u₁ ω))) (fun ω => (u₁ ω, (w ω, y ω)))
    (fun _ _ => by simp only [Prod.mk.injEq, e₁.injective.eq_iff]; tauto)
  have s3 := rvEntropy_eq_of_same_fibers Q (fun ω => e₁ (w ω, u₁ ω)) (fun ω => (u₁ ω, w ω))
    (fun _ _ => by simp only [e₁.injective.eq_iff, Prod.mk.injEq, and_comm])
  have s4 := rvEntropy_eq_of_same_fibers Q (fun ω => (e₂ (w ω, u₂ ω), y ω, e₁ (w ω, u₁ ω)))
    (fun ω => (u₁ ω, u₂ ω, (w ω, y ω)))
    (fun _ _ => by simp only [Prod.mk.injEq, e₁.injective.eq_iff, e₂.injective.eq_iff]; tauto)
  have s5 := rvEntropy_eq_of_same_fibers Q (fun ω => (u₂ ω, (w ω, y ω))) (fun ω => (u₂ ω, y ω, w ω))
    (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
  have s6 := rvEntropy_eq_of_same_fibers Q (fun ω => (w ω, y ω)) (fun ω => (y ω, w ω)) (fun _ _ => by simp [and_comm])
  linarith [hnn, s1, s2, s3, s4, s5, s6]
/-- **Containment of Marton's Inner Bound in the Nair–El Gamal UVW Outer Bound
(`martonCommonInner_subset_nairElGamalOuter`):** Setting `U := (W, U₁)` and `V := (W, U₂)` embeds
`InMartonCommonInner ch R₀ R₁ R₂` inside `InNairElGamalOuter ch R₀ R₁ R₂` with exact nonnegative conditional
mutual-information slacks `I(U₁; U₂ | W, Y₂) ≥ 0` and `I(U₁; U₂ | W, Y₁) ≥ 0`. -/
theorem martonCommonInner_subset_nairElGamalOuter {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {ch : DMBC X Y₁ Y₂} {R₀ R₁ R₂ : ℝ} (hm : InMartonCommonInner ch R₀ R₁ R₂) :
    InNairElGamalOuter ch R₀ R₁ R₂ := by
  rcases hm with ⟨hR0, hR1, hR2, Kw, Ku₁, Ku₂, P0, hKw, hKu1, hKu2, hb01, hb02, hb1, hb2, hbs2, hbs1⟩
  let Q0 := auxBcJoint ch P0
  let eU : (Fin Kw × Fin Ku₁) ≃ Fin (Kw * Ku₁) :=
    (Fintype.equivFin (Fin Kw × Fin Ku₁)).trans (finCongr (by simp [Fintype.card_prod]))
  let eV : (Fin Kw × Fin Ku₂) ≃ Fin (Kw * Ku₂) :=
    (Fintype.equivFin (Fin Kw × Fin Ku₂)).trans (finCongr (by simp [Fintype.card_prod]))
  let fA : (Fin Kw × Fin Ku₁ × Fin Ku₂) → (Fin Kw × Fin (Kw * Ku₁) × Fin (Kw * Ku₂)) :=
    fun a => (a.1, eU (a.1, a.2.1), eV (a.1, a.2.2))
  let P_WUVX : FinDist ((Fin Kw × Fin (Kw * Ku₁) × Fin (Kw * Ku₂)) × X) := finDistMap P0 (fun ax => (fA ax.1, ax.2))
  have hQ_map : finDistMap Q0 (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) = auxBcJoint ch P_WUVX :=
    auxBcJoint_map_aux ch P0 fA
  have eW1 := rvMutualInfo_eq_of_finDistMap_eq Q0 (auxBcJoint ch P_WUVX)
    (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hQ_map) (fun t => t.1.1.1) (fun t => t.2.1)
  have eW2 := rvMutualInfo_eq_of_finDistMap_eq Q0 (auxBcJoint ch P_WUVX)
    (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hQ_map) (fun t => t.1.1.1) (fun t => t.2.2)
  have eU1 := rvMutualInfo_eq_of_finDistMap_eq Q0 (auxBcJoint ch P_WUVX)
    (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hQ_map) (fun t => t.1.1.2.1) (fun t => t.2.1)
  have eV2 := rvMutualInfo_eq_of_finDistMap_eq Q0 (auxBcJoint ch P_WUVX)
    (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hQ_map) (fun t => t.1.1.2.2) (fun t => t.2.2)
  have ecUW := rvCondMutualInfo_eq_of_finDistMap_eq Q0 (auxBcJoint ch P_WUVX)
    (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hQ_map)
    (fun t => t.1.1.2.1) (fun t => t.2.1) (fun t => t.1.1.1)
  have ecVW := rvCondMutualInfo_eq_of_finDistMap_eq Q0 (auxBcJoint ch P_WUVX)
    (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hQ_map)
    (fun t => t.1.1.2.2) (fun t => t.2.2) (fun t => t.1.1.1)
  have ecVU := rvCondMutualInfo_eq_of_finDistMap_eq Q0 (auxBcJoint ch P_WUVX)
    (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hQ_map)
    (fun t => t.1.1.2.2) (fun t => t.2.2) (fun t => t.1.1.2.1)
  have ecUV := rvCondMutualInfo_eq_of_finDistMap_eq Q0 (auxBcJoint ch P_WUVX)
    (fun ω => ((fA ω.1.1, ω.1.2), ω.2)) id (by rw [finDistMap_id]; exact hQ_map)
    (fun t => t.1.1.2.1) (fun t => t.2.1) (fun t => t.1.1.2.2)
  dsimp only [Function.comp_def, id, fA] at eW1 eW2 eU1 eV2 ecUW ecVW ecVU ecUV
  have hsU := marton_w_side_chain Q0 (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) eU
  have hsV := marton_w_side_chain Q0 (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) eV
  have hsl2 := marton_w_slack_le Q0 (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.1) (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) eU eV
  have hsl1 := marton_w_slack_le Q0 (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.2) (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) eV eU
  have hsym12 := rvCondMutualInfo_symm Q0 (fun ω => ω.1.1.2.1) (fun ω => ω.1.1.2.2) (fun ω => ω.1.1.1)
  refine ⟨hR0, hR1, hR2, Kw, Kw * Ku₁, Kw * Ku₂, P_WUVX, hKw, Nat.mul_le_mul hKw hKu1,
    Nat.mul_le_mul hKw hKu2, by linarith [hb01, eW1], by linarith [hb02, eW2],
    by linarith [hb1, hsU.1, eU1], by linarith [hb2, hsV.1, eV2],
    by linarith [hbs2, hsU.2, ecUW, hsl2, ecVU, eW2],
    by linarith [hbs1, hsV.2, ecVW, hsl1, hsym12, ecUV, eW1]⟩
/-- **Universal Marton Sum-Rate Slack Identity (`marton_sum_rate_slack_identity`):**
For every finite joint distribution `Q` and observables `(U₁, U₂, Y₁, Y₂)`, `H(Y₁, Y₂) - [I(U₁; Y₁) + I(U₂; Y₂) -
I(U₁; U₂)] = H(Y₁, Y₂ | U₁, U₂) + I(U₁; Y₂ | Y₁) + I(U₂; (U₁, Y₁) | Y₂)`. Since every term on the RHS is
nonnegative, `I(U₁; Y₁) + I(U₂; Y₂) - I(U₁; U₂) ≤ H(Y₁, Y₂)` with equality if and only if all three RHS terms
vanish. -/
theorem marton_sum_rate_slack_identity {Ω A₁ A₂ B₁ B₂ : Type*} [Fintype Ω]
    [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
    (Q : FinDist Ω) (U₁ : Ω → A₁) (U₂ : Ω → A₂) (Y₁ : Ω → B₁) (Y₂ : Ω → B₂) :
    rvEntropy Q (fun ω => (Y₁ ω, Y₂ ω)) -
      (rvMutualInfo Q U₁ Y₁ + rvMutualInfo Q U₂ Y₂ - rvMutualInfo Q U₁ U₂) =
    rvCondEntropy Q (fun ω => (Y₁ ω, Y₂ ω)) (fun ω => (U₁ ω, U₂ ω)) +
      rvCondMutualInfo Q U₁ Y₂ Y₁ + rvCondMutualInfo Q U₂ (fun ω => (U₁ ω, Y₁ ω)) Y₂ := by
  unfold rvMutualInfo rvCondEntropy rvCondMutualInfo; dsimp only
  have s1 := rvEntropy_eq_of_same_fibers Q (fun ω => (Y₂ ω, Y₁ ω)) (fun ω => (Y₁ ω, Y₂ ω))
    (fun _ _ => by simp [and_comm])
  have s2 := rvEntropy_eq_of_same_fibers Q (fun ω => (U₁ ω, Y₂ ω, Y₁ ω))
    (fun ω => ((U₁ ω, Y₁ ω), Y₂ ω)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
  have s3 := rvEntropy_eq_of_same_fibers Q (fun ω => ((Y₁ ω, Y₂ ω), (U₁ ω, U₂ ω)))
    (fun ω => (U₂ ω, (U₁ ω, Y₁ ω), Y₂ ω)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
  linarith [s1, s2, s3]
end MartonInnerAndOuterBounds
/-! ## Section 4: Blackwell Broadcast Channel and Exact Correlated vs. Independent Separation -/
section BlackwellBroadcastSeparation
/-- Deterministic transition map of the **Blackwell broadcast channel** `Fin 3 → Bool × Bool`: `0 ↦ (false, false)`,
`1 ↦ (false, true)`, `2 ↦ (true, false)`. -/
def blackwellOut (x : Fin 3) : Bool × Bool :=
  if x = 0 then (false, false) else if x = 1 then (false, true) else (true, false)
/-- Concrete kernel-checked `decide` verification of `blackwellOut` and absence of `(true, true)`. -/
theorem witness_blackwell_transitions_decide :
    (blackwellOut 0 = (false, false) ∧ blackwellOut 1 = (false, true) ∧
      blackwellOut 2 = (true, false)) ∧
    (∀ x y : Fin 3, blackwellOut x = blackwellOut y → x = y) ∧
    (∀ x : Fin 3, blackwellOut x ≠ (true, true)) := by decide
/-- The **Blackwell 2-receiver DM-BC** (`blackwellBC : DMBC (Fin 3) Bool Bool`). -/
noncomputable def blackwellBC : DMBC (Fin 3) Bool Bool where
  channel x := FinDist.finsetUniform {blackwellOut x} (Finset.singleton_nonempty _)
/-- Pushforward collapse under `auxBcJoint blackwellBC P_AX`: since `blackwellBC` is deterministic, pushing `Q`
forward along `g` equals pushing `P_AX` forward along `fun ax => g (ax, blackwellOut ax.2)`. -/
private theorem blackwell_auxBcJoint_map {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (P_AX : FinDist (A × Fin 3)) (g : (A × Fin 3) × (Bool × Bool) → B) :
    finDistMap (auxBcJoint blackwellBC P_AX) g =
      finDistMap P_AX (fun ax => g (ax, blackwellOut ax.2)) := by
  apply finDist_eq_of_prob_eq; funext b
  simp only [finDistMap_prob, auxBcJoint, finDistBind_prob, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (blackwellOut x).1, Finset.sum_eq_single (blackwellOut x).2]
  · have h1 : (blackwellBC.channel x).prob ((blackwellOut x).1, (blackwellOut x).2) = 1 := by
      simp [blackwellBC, FinDist.finsetUniform]
    rw [h1, mul_one, Prod.mk.eta]
  · intro b₂ _ hne
    have h0 : (blackwellBC.channel x).prob ((blackwellOut x).1, b₂) = 0 := by
      have hc : ¬(((blackwellOut x).1, b₂) = blackwellOut x) := fun h => hne (congrArg Prod.snd h)
      simp [blackwellBC, FinDist.finsetUniform, hc]
    simp [h0]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro b₁ _ hne; refine Finset.sum_eq_zero fun b₂ _ => ?_
    have h0 : (blackwellBC.channel x).prob (b₁, b₂) = 0 := by
      have hc : ¬((b₁, b₂) = blackwellOut x) := fun h => hne (congrArg Prod.fst h)
      simp [blackwellBC, FinDist.finsetUniform, hc]
    simp [h0]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Under `Q = auxBcJoint blackwellBC P_AX`, the joint output `(Y₁, Y₂)` has the exact pushforward distribution
`finDistMap (finDistMap P_AX Prod.snd) blackwellOut`. -/
theorem blackwell_output_dist {A : Type*} [Fintype A] [DecidableEq A]
    (P_AX : FinDist (A × Fin 3)) :
    finDistMap (auxBcJoint blackwellBC P_AX) Prod.snd =
      finDistMap (finDistMap P_AX Prod.snd) blackwellOut := by
  rw [blackwell_auxBcJoint_map, finDistMap_comp]; rfl
/-- Mutual information vanishes whenever one observable has zero entropy. -/
private theorem rvMutualInfo_eq_zero_of_entropy_zero {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (hH : rvEntropy P Y = 0) :
    rvMutualInfo P X Y = 0 := by
  have hle : rvMutualInfo P X Y ≤ rvEntropy P Y := by
    have hce := rvCondEntropy_nonneg P Y X
    have hs := rvEntropy_eq_of_same_fibers P (fun ω => (Y ω, X ω)) (fun ω => (X ω, Y ω))
      (fun _ _ => by simp [and_comm])
    unfold rvMutualInfo; unfold rvCondEntropy at hce; linarith
  linarith [rvMutualInfo_nonneg P X Y]
/-- Any random variable with `Bool`-valued target has mutual information at most `1` bit. -/
private theorem rvMutualInfo_bool_le_one {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → Bool) :
    rvMutualInfo P X Y ≤ 1 := by
  have hce := rvCondEntropy_nonneg P Y X
  have hs := rvEntropy_eq_of_same_fibers P (fun ω => (Y ω, X ω)) (fun ω => (X ω, Y ω))
    (fun _ _ => by simp [and_comm])
  have hub := rvEntropy_le_logb_card P Y
  rw [Fintype.card_bool, Nat.cast_two, Real.logb_self_eq_one one_lt_two] at hub
  unfold rvMutualInfo; unfold rvCondEntropy at hce; linarith
/-- Output entropy of `blackwellBC` equals input `X`-marginal entropy and never exceeds `log₂ 3`. -/
theorem blackwell_output_entropy_eq_and_le {A : Type*} [Fintype A] [DecidableEq A]
    (P_AX : FinDist (A × Fin 3)) :
    rvEntropy (auxBcJoint blackwellBC P_AX) Prod.snd = shannonEntropy (finDistMap P_AX Prod.snd) ∧
    rvEntropy (auxBcJoint blackwellBC P_AX) Prod.snd ≤ Real.logb 2 3 := by
  have hinj := witness_blackwell_transitions_decide.2.1
  have heq : rvEntropy (auxBcJoint blackwellBC P_AX) Prod.snd = shannonEntropy (finDistMap P_AX Prod.snd) := by
    unfold rvEntropy; rw [blackwell_output_dist]
    have hf := rvEntropy_eq_of_same_fibers (finDistMap P_AX Prod.snd) blackwellOut id
      (fun x y => ⟨hinj x y, fun h => congrArg blackwellOut h⟩)
    unfold rvEntropy at hf; rwa [finDistMap_id] at hf
  exact ⟨heq, heq.trans_le (by simpa using shannonEntropy_le_logb_card (finDistMap P_AX Prod.snd))⟩
/-- Positive-witness extraction when a finite sum equals `1 / 3`. -/
private theorem exists_pos_of_sum_eq_third {α : Type*} [Fintype α] (f : α → ℝ) (hsum : ∑ a, f a = 1 / 3) :
    ∃ a, 0 < f a := by
  by_contra hno; simp only [not_exists, not_lt] at hno
  linarith [Finset.sum_nonpos (s := Finset.univ) (fun a _ => hno a)]
/-- Pure real-algebraic contradiction ruling out independent auxiliaries achieving `log₂ 3` on `blackwellBC`. -/
private theorem blackwell_poly_contradiction {U₁ U₂ : Type*}
    (p : U₁ → U₂ → Fin 3 → ℝ) (m₁ : U₁ → Fin 3 → ℝ) (m₂ : U₂ → Fin 3 → ℝ)
    (P₁ : U₁ → ℝ) (P₂ : U₂ → ℝ)
    (hm2_nn : ∀ u₂ x, 0 ≤ m₂ u₂ x)
    (hprod0 : ∀ u₁ u₂, p u₁ u₂ 1 * p u₁ u₂ 2 = 0)
    (hdich1 : ∀ u₁ u₂, p u₁ u₂ 1 = 0 ∨ p u₁ u₂ 1 = P₁ u₁ * P₂ u₂)
    (hdich2 : ∀ u₁ u₂, p u₁ u₂ 2 = 0 ∨ p u₁ u₂ 2 = P₁ u₁ * P₂ u₂)
    (hP1_eq : ∀ u₁, P₁ u₁ = 2 * m₁ u₁ 1 + m₁ u₁ 2)
    (hP2_eq : ∀ u₂, P₂ u₂ = 2 * m₂ u₂ 2 + m₂ u₂ 1)
    (hp1_eq : ∀ u₁ u₂, p u₁ u₂ 1 = 3 * m₁ u₁ 1 * m₂ u₂ 1)
    (hp2_eq : ∀ u₁ u₂, p u₁ u₂ 2 = 3 * m₁ u₁ 2 * m₂ u₂ 2)
    (u₁_a u₁_b : U₁) (u₂_a u₂_b : U₂)
    (hu1a : 0 < m₁ u₁_a 1) (hu1b : 0 < m₁ u₁_b 2) (hu2a : 0 < m₂ u₂_a 1) (hu2b : 0 < m₂ u₂_b 2) :
    False := by
  have heq_1aa : 3 * m₁ u₁_a 1 * m₂ u₂_a 1 = P₁ u₁_a * P₂ u₂_a := by
    rcases hdich1 u₁_a u₂_a with h0 | h1
    · linarith [hp1_eq u₁_a u₂_a, mul_pos hu1a hu2a]
    · linarith [hp1_eq u₁_a u₂_a]
  rcases eq_or_lt_of_le (hm2_nn u₂_a 2) with h2a0 | h2apos
  · have hm1a_eq : m₁ u₁_a 2 = m₁ u₁_a 1 := by
      rw [hP1_eq u₁_a, hP2_eq u₂_a, ← h2a0] at heq_1aa; nlinarith
    have h1ab_0 : p u₁_a u₂_b 1 = 0 := by
      have hp2_pos : 0 < p u₁_a u₂_b 2 := by rw [hp2_eq, hm1a_eq]; exact mul_pos (mul_pos (by norm_num) hu1a) hu2b
      exact (mul_eq_zero.mp (hprod0 u₁_a u₂_b)).resolve_right hp2_pos.ne'
    have hm2b1_0 : m₂ u₂_b 1 = 0 := by rw [hp1_eq] at h1ab_0; nlinarith
    rcases hdich2 u₁_a u₂_b with h0 | h2
    · rw [hp2_eq, hm1a_eq] at h0; nlinarith [mul_pos hu1a hu2b]
    · rw [hp2_eq, hP1_eq, hP2_eq, hm1a_eq, hm2b1_0] at h2; nlinarith [mul_pos hu1a hu2b]
  · have h2aa_0 : p u₁_a u₂_a 2 = 0 := by
      have hp1_pos : 0 < p u₁_a u₂_a 1 := by rw [hp1_eq]; exact mul_pos (mul_pos (by norm_num) hu1a) hu2a
      exact (mul_eq_zero.mp (hprod0 u₁_a u₂_a)).resolve_left hp1_pos.ne'
    have hm1a2_0 : m₁ u₁_a 2 = 0 := by rw [hp2_eq] at h2aa_0; nlinarith [mul_pos hu1a h2apos]
    have hm2a_rel : m₂ u₂_a 1 = 4 * m₂ u₂_a 2 := by rw [hP1_eq, hP2_eq, hm1a2_0] at heq_1aa; nlinarith
    have h1ba_0 : p u₁_b u₂_a 1 = 0 := by
      have hp2_pos : 0 < p u₁_b u₂_a 2 := by rw [hp2_eq]; exact mul_pos (mul_pos (by norm_num) hu1b) h2apos
      exact (mul_eq_zero.mp (hprod0 u₁_b u₂_a)).resolve_right hp2_pos.ne'
    have hm1b1_0 : m₁ u₁_b 1 = 0 := by rw [hp1_eq] at h1ba_0; nlinarith
    rcases hdich2 u₁_b u₂_a with h0 | h2
    · rw [hp2_eq] at h0; nlinarith [mul_pos hu1b h2apos]
    · rw [hp2_eq, hP1_eq, hP2_eq, hm1b1_0, hm2a_rel] at h2; nlinarith [mul_pos hu1b h2apos]
/-- **Blackwell Channel Non-Degradability (`blackwell_not_moreCapable_both_ways`):**
`blackwellBC` is NOT more capable (and hence by `dmbc_degradation_hierarchy` neither physically degraded,
stochastically degraded, nor less noisy) in **either** direction (`1 → 2` or `2 → 1`). -/
theorem blackwell_not_moreCapable_both_ways :
    ¬ IsMoreCapable blackwellBC ∧ ¬ IsMoreCapable blackwellBC.swap := by
  have hdis : ∀ (ch : DMBC (Fin 3) Bool Bool) (k : Fin 3) (h0k : (0 : Fin 3) ≠ k)
      (P0 : FinDist (Fin 3)) (hP0 : P0 = FinDist.finsetUniform ({0, k} : Finset (Fin 3)) (by simp)),
      let Q := finDistBind P0 ch.channel
      finDistMap Q (fun ω => ω.2.1) = FinDist.finsetUniform {false} (by simp) →
      finDistMap Q (fun ω => ω.2.2) = FinDist.uniform Bool →
      finDistMap Q (fun ω => (ω.1, ω.2.2)) =
        FinDist.finsetUniform ({(0, false), (k, true)} : Finset (Fin 3 × Bool)) (by simp) →
      ¬ IsMoreCapable ch := by
    intro ch k h0k P0 hP0 Q hY1 hY2 hXY2 hMC
    have hle := hMC P0
    have hI1 : rvMutualInfo Q Prod.fst (fun ω => ω.2.1) = 0 :=
      rvMutualInfo_eq_zero_of_entropy_zero Q Prod.fst (fun ω => ω.2.1)
        (by unfold rvEntropy; rw [hY1, shannonEntropy_finsetUniform]; simp)
    have hc1 : ({(0, false), (k, true)} : Finset (Fin 3 × Bool)).card = 2 := by
      rw [Finset.card_pair (fun h => h0k (Prod.mk.inj h).1)]
    have hc2 : ({0, k} : Finset (Fin 3)).card = 2 := Finset.card_pair h0k
    have hI2 : rvMutualInfo Q Prod.fst (fun ω => ω.2.2) = 1 := by
      unfold rvMutualInfo rvEntropy
      rw [finDistMap_bind_fst, hP0, hY2, hXY2, shannonEntropy_finsetUniform, shannonEntropy_finsetUniform,
        shannonEntropy_uniform, Fintype.card_bool, hc1, hc2, Nat.cast_two, Real.logb_self_eq_one one_lt_two]; ring
    linarith
  refine ⟨hdis blackwellBC 1 (by decide) _ rfl ?_ ?_ ?_, hdis blackwellBC.swap 2 (by decide) _ rfl ?_ ?_ ?_⟩
  · apply finDist_eq_of_prob_eq; funext b; simp only [finDistMap_prob, finDistBind_prob, blackwellBC,
      FinDist.finsetUniform, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, Fin.isValue]
    cases b <;> norm_num [blackwellOut]
  · apply finDist_eq_of_prob_eq; funext b; simp only [finDistMap_prob, finDistBind_prob, blackwellBC,
      FinDist.finsetUniform, FinDist.uniform_prob, Fintype.card_bool, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool, Fin.isValue]
    cases b <;> norm_num [blackwellOut]
  · apply finDist_eq_of_prob_eq; funext ⟨x, b⟩; simp only [finDistMap_prob, finDistBind_prob, blackwellBC,
      FinDist.finsetUniform, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, Fin.isValue]
    fin_cases x <;> cases b <;> norm_num [blackwellOut]
  · apply finDist_eq_of_prob_eq; funext b; simp only [finDistMap_prob, finDistBind_prob, DMBC.swap, blackwellBC,
      FinDist.finsetUniform, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, Fin.isValue, Prod.swap]
    cases b <;> norm_num [blackwellOut]
  · apply finDist_eq_of_prob_eq; funext b; simp only [finDistMap_prob, finDistBind_prob, DMBC.swap, blackwellBC,
      FinDist.finsetUniform, FinDist.uniform_prob, Fintype.card_bool, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool, Fin.isValue, Prod.swap]
    cases b <;> norm_num [blackwellOut]
  · apply finDist_eq_of_prob_eq; funext ⟨x, b⟩; simp only [finDistMap_prob, finDistBind_prob, DMBC.swap, blackwellBC,
      FinDist.finsetUniform, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, Fin.isValue, Prod.swap]
    fin_cases x <;> cases b <;> norm_num [blackwellOut]
/-- **Blackwell Universal Sum-Rate Upper Bound & Correlated Attainment of `log₂ 3`
(`blackwell_correlated_achieves_log2_3`):**
1. Every Marton sum-rate on `blackwellBC` (and every joint output entropy `H(Y₁, Y₂)`) is bounded above by `log₂ 3`.
2. Correlated binary auxiliaries `(U₁, U₂)` distributed uniformly on `{(0, 0), (0, 1), (1, 0)}` achieve
   `I(U₁; Y₁) + I(U₂; Y₂) - I(U₁; U₂) = Real.logb 2 3` and realize the Marton inner-bound corner pairs
   `(2 / 3, binaryEntropy (1 / 3))` and `(binaryEntropy (1 / 3), 2 / 3)`. -/
theorem blackwell_correlated_achieves_log2_3 :
    (∀ {A : Type*} [Fintype A] [DecidableEq A] (P_AX : FinDist (A × Fin 3)),
      rvEntropy (auxBcJoint blackwellBC P_AX) Prod.snd ≤ Real.logb 2 3) ∧
    (2 / 3 + binaryEntropy (1 / 3) = Real.logb 2 3) ∧
    InMartonPrivateInner blackwellBC (2 / 3) (binaryEntropy (1 / 3)) ∧
    InMartonPrivateInner blackwellBC (binaryEntropy (1 / 3)) (2 / 3) := by
  have hbin13 : 2 / 3 + binaryEntropy (1 / 3) = Real.logb 2 3 := by
    unfold binaryEntropy
    have h1 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by ring
    have hlog13 : Real.logb 2 (1 / 3 : ℝ) = -Real.logb 2 3 := by rw [one_div, Real.logb_inv]
    have hlog23 : Real.logb 2 (2 / 3 : ℝ) = 1 - Real.logb 2 3 := by
      rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one one_lt_two]
    rw [h1, hlog13, hlog23]; ring
  let S : Finset ((Fin 2 × Fin 2) × Fin 3) := {((0, 0), 0), ((0, 1), 1), ((1, 0), 2)}
  have hS_card : S.card = 3 := by decide
  let P_corr : FinDist ((Fin 2 × Fin 2) × Fin 3) := FinDist.finsetUniform S (Finset.card_pos.mp (by omega))
  let Q := auxBcJoint blackwellBC P_corr
  have hcoord : ∀ (pU : Fin 2 × Fin 2 → Fin 2) (pY : Bool × Bool → Bool),
      shannonEntropy (finDistMap Q (fun ω => pY ω.2)) = binaryEntropy (1 / 3) →
      (finDistMap Q (fun ω => pU ω.1.1) =
        finDistMap (finDistMap Q (fun ω => pY ω.2)) (fun b => if b then (1 : Fin 2) else 0)) →
      (finDistMap Q (fun ω => (pU ω.1.1, pY ω.2)) =
        finDistMap (finDistMap Q (fun ω => pY ω.2)) (fun b => (if b then (1 : Fin 2) else 0, b))) →
      shannonEntropy (finDistMap Q (fun ω => pU ω.1.1)) = binaryEntropy (1 / 3) ∧
      rvMutualInfo Q (fun ω => pU ω.1.1) (fun ω => pY ω.2) = binaryEntropy (1 / 3) := by
    intro pU pY hY hmU hmUY
    have hU : shannonEntropy (finDistMap Q (fun ω => pU ω.1.1)) = binaryEntropy (1 / 3) := by
      rw [hmU]; change rvEntropy (finDistMap Q (fun ω => pY ω.2)) _ = _
      rw [rvEntropy_eq_of_same_fibers _ _ id (fun a b => by cases a <;> cases b <;> decide)]
      unfold rvEntropy; rw [finDistMap_id, hY]
    have hUY : shannonEntropy (finDistMap Q (fun ω => (pU ω.1.1, pY ω.2))) = binaryEntropy (1 / 3) := by
      rw [hmUY]; change rvEntropy (finDistMap Q (fun ω => pY ω.2)) _ = _
      rw [rvEntropy_eq_of_same_fibers _ _ id (fun a b => by cases a <;> cases b <;> decide)]
      unfold rvEntropy; rw [finDistMap_id, hY]
    exact ⟨hU, by unfold rvMutualInfo rvEntropy; linarith⟩
  have hC1 : shannonEntropy (finDistMap Q (fun ω => ω.1.1.1)) = binaryEntropy (1 / 3) ∧
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) = binaryEntropy (1 / 3) :=
    hcoord Prod.fst Prod.fst
      (by rw [binaryEntropy_eq_shannonEntropy (1 / 3) (by norm_num) (by norm_num)]; congr 1
          apply finDist_eq_of_prob_eq; funext b; rw [blackwell_auxBcJoint_map]
          simp only [finDistMap_prob, P_corr, S, FinDist.finsetUniform, Fintype.sum_prod_type,
            Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hS_card]; cases b <;> norm_num [blackwellOut])
      (by apply finDist_eq_of_prob_eq; funext u
          rw [finDistMap_comp, blackwell_auxBcJoint_map, blackwell_auxBcJoint_map]
          simp only [finDistMap_prob, Function.comp_def, P_corr, S, FinDist.finsetUniform,
            Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hS_card]
          fin_cases u <;> norm_num [blackwellOut])
      (by apply finDist_eq_of_prob_eq; funext ⟨u, b⟩
          rw [finDistMap_comp, blackwell_auxBcJoint_map, blackwell_auxBcJoint_map]
          simp only [finDistMap_prob, Function.comp_def, P_corr, S, FinDist.finsetUniform,
            Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hS_card]
          fin_cases u <;> cases b <;> norm_num [blackwellOut])
  have hC2 : shannonEntropy (finDistMap Q (fun ω => ω.1.1.2)) = binaryEntropy (1 / 3) ∧
      rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) = binaryEntropy (1 / 3) :=
    hcoord Prod.snd Prod.snd
      (by rw [binaryEntropy_eq_shannonEntropy (1 / 3) (by norm_num) (by norm_num)]; congr 1
          apply finDist_eq_of_prob_eq; funext b; rw [blackwell_auxBcJoint_map]
          simp only [finDistMap_prob, P_corr, S, FinDist.finsetUniform, Fintype.sum_prod_type,
            Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hS_card]; cases b <;> norm_num [blackwellOut])
      (by apply finDist_eq_of_prob_eq; funext u
          rw [finDistMap_comp, blackwell_auxBcJoint_map, blackwell_auxBcJoint_map]
          simp only [finDistMap_prob, Function.comp_def, P_corr, S, FinDist.finsetUniform,
            Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hS_card]
          fin_cases u <;> norm_num [blackwellOut])
      (by apply finDist_eq_of_prob_eq; funext ⟨u, b⟩
          rw [finDistMap_comp, blackwell_auxBcJoint_map, blackwell_auxBcJoint_map]
          simp only [finDistMap_prob, Function.comp_def, P_corr, S, FinDist.finsetUniform,
            Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hS_card]
          fin_cases u <;> cases b <;> norm_num [blackwellOut])
  have hI12 : rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2) = 2 * binaryEntropy (1 / 3) - Real.logb 2 3 := by
    have hU12 : shannonEntropy (finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2))) = Real.logb 2 3 := by
      have hm : finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2)) =
          FinDist.finsetUniform ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) (by simp) := by
        apply finDist_eq_of_prob_eq; funext ⟨u₁, u₂⟩; rw [blackwell_auxBcJoint_map]
        simp only [finDistMap_prob, P_corr, S, FinDist.finsetUniform, Fintype.sum_prod_type,
          Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hS_card]
        fin_cases u₁ <;> fin_cases u₂ <;> norm_num [blackwellOut]
      have hc3 : ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)).card = 3 := by decide
      rw [hm, shannonEntropy_finsetUniform, hc3]; norm_num
    unfold rvMutualInfo rvEntropy; linarith [hC1.1, hC2.1, hU12]
  have h23_le : (2 / 3 : ℝ) ≤ binaryEntropy (1 / 3) := by
    have h16_27 : Real.logb 2 (16 : ℝ) < Real.logb 2 (27 : ℝ) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    have h16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    have h27 : Real.logb 2 (27 : ℝ) = 3 * Real.logb 2 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow]; norm_num
    linarith [hbin13, h16_27, h16, h27]
  have hbin_nn : 0 ≤ binaryEntropy (1 / 3) := by linarith
  refine ⟨fun P_AX => (blackwell_output_entropy_eq_and_le P_AX).2, hbin13, ?_, ?_⟩
  · exact ⟨by norm_num, hbin_nn, 2, 2, P_corr, by decide, by decide,
      by linarith [hC1.2, h23_le], by linarith [hC2.2], by linarith [hC1.2, hC2.2, hI12, hbin13]⟩
  · exact ⟨hbin_nn, by norm_num, 2, 2, P_corr, by decide, by decide,
      by linarith [hC1.2], by linarith [hC2.2, h23_le], by linarith [hC1.2, hC2.2, hI12, hbin13]⟩
/-- **Blackwell Time-Sharing Sum-Rate Ceiling (`blackwell_timeSharing_le_one`):**
Every convex time-sharing combination between single-receiver point-to-point transmissions on `blackwellBC` has
sum-rate at most `1` bit (`λ I(X₁; Y₁) + (1 - λ) I(X₂; Y₂) ≤ 1`). -/
theorem blackwell_timeSharing_le_one (P₁ P₂ : FinDist (Fin 3)) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    lam * rvMutualInfo (finDistBind P₁ blackwellBC.channel) Prod.fst (fun ω => ω.2.1) +
      (1 - lam) * rvMutualInfo (finDistBind P₂ blackwellBC.channel) Prod.fst (fun ω => ω.2.2) ≤ 1 := by
  have h1 := rvMutualInfo_bool_le_one (finDistBind P₁ blackwellBC.channel) Prod.fst (fun ω => ω.2.1)
  have h2 := rvMutualInfo_bool_le_one (finDistBind P₂ blackwellBC.channel) Prod.fst (fun ω => ω.2.2); nlinarith
/-- **Independent Binary Auxiliaries Strictly Beat Time-Sharing on the Blackwell Channel
(`blackwell_indep_binary_beats_timeSharing`):** Independent uniform binary auxiliaries `(U₁, U₂) ~ Unif(Fin 2 × Fin
2)` with deterministic mapping `(0,0) ↦ 0, (0,1) ↦ 1, (1,0) ↦ 2, (1,1) ↦ 2` satisfy `I(U₁; U₂) = 0`, achieve the
Marton private rate pair `(1, binaryEntropy (1 / 4) - 1 / 2)`, and attain sum-rate `1 / 2 + binaryEntropy (1 / 4) >
1`, strictly exceeding `blackwell_timeSharing_le_one`. -/
theorem blackwell_indep_binary_beats_timeSharing :
    1 < (1 / 2 : ℝ) + binaryEntropy (1 / 4) ∧
    InMartonPrivateInner blackwellBC 1 (binaryEntropy (1 / 4) - 1 / 2) := by
  have hgt_quarter : (1 / 2 : ℝ) < binaryEntropy (1 / 4) := by
    have h := binaryEntropy_half_gt_self (p := 1 / 2) (by norm_num) (by norm_num); norm_num at h; exact h
  refine ⟨by linarith, by norm_num, by linarith, 2, 2, ?_⟩
  let encInd : Fin 2 × Fin 2 → Fin 3 := fun u => if u = (0, 0) then 0 else if u = (0, 1) then 1 else 2
  let P_ind : FinDist ((Fin 2 × Fin 2) × Fin 3) :=
    finDistMap (FinDist.uniform (Fin 2 × Fin 2)) (fun u => (u, encInd u))
  let Q := auxBcJoint blackwellBC P_ind
  have hpush : ∀ {B : Type} [Fintype B] [DecidableEq B] (g : ((Fin 2 × Fin 2) × Fin 3) × (Bool × Bool) → B),
      finDistMap Q g = finDistMap (FinDist.uniform (Fin 2 × Fin 2))
        (fun u => g ((u, encInd u), blackwellOut (encInd u))) := fun g => by
    dsimp only [Q, P_ind]; rw [blackwell_auxBcJoint_map, finDistMap_comp]; rfl
  have hU1 : shannonEntropy (finDistMap Q (fun ω => ω.1.1.1)) = 1 := by
    have hm : finDistMap Q (fun ω => ω.1.1.1) = FinDist.uniform (Fin 2) := by
      rw [hpush]; apply finDist_eq_of_prob_eq; funext u
      simp only [finDistMap_prob, FinDist.uniform_prob, Fintype.card_prod, Fintype.card_fin,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
      fin_cases u <;> norm_num
    rw [hm, shannonEntropy_uniform, Fintype.card_fin, Nat.cast_two, Real.logb_self_eq_one one_lt_two]
  have hU2 : shannonEntropy (finDistMap Q (fun ω => ω.1.1.2)) = 1 := by
    have hm : finDistMap Q (fun ω => ω.1.1.2) = FinDist.uniform (Fin 2) := by
      rw [hpush]; apply finDist_eq_of_prob_eq; funext u
      simp only [finDistMap_prob, FinDist.uniform_prob, Fintype.card_prod, Fintype.card_fin,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
      fin_cases u <;> norm_num
    rw [hm, shannonEntropy_uniform, Fintype.card_fin, Nat.cast_two, Real.logb_self_eq_one one_lt_two]
  have hU12 : shannonEntropy (finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2))) = 2 := by
    have hm : finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2)) = FinDist.uniform (Fin 2 × Fin 2) := by
      rw [hpush]; exact finDistMap_id _
    rw [hm, shannonEntropy_uniform, Fintype.card_prod, Fintype.card_fin,
      show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hI1 : rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) = 1 := by
    have hY1 : shannonEntropy (finDistMap Q (fun ω => ω.2.1)) = 1 := by
      have hm : finDistMap Q (fun ω => ω.2.1) = FinDist.uniform Bool := by
        rw [hpush]; apply finDist_eq_of_prob_eq; funext b
        simp only [finDistMap_prob, FinDist.uniform_prob, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
        cases b <;> norm_num [encInd, blackwellOut]
      rw [hm, shannonEntropy_uniform, Fintype.card_bool, Nat.cast_two, Real.logb_self_eq_one one_lt_two]
    have hUY1 : shannonEntropy (finDistMap Q (fun ω => (ω.1.1.1, ω.2.1))) = 1 := by
      have hm : finDistMap Q (fun ω => (ω.1.1.1, ω.2.1)) =
          FinDist.finsetUniform ({(0, false), (1, true)} : Finset (Fin 2 × Bool)) (by simp) := by
        rw [hpush]; apply finDist_eq_of_prob_eq; funext ⟨u, b⟩
        simp only [finDistMap_prob, FinDist.uniform_prob, FinDist.finsetUniform, Fintype.card_prod,
          Fintype.card_fin, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
        fin_cases u <;> cases b <;> norm_num [encInd, blackwellOut]
      have hc : ({(0, false), (1, true)} : Finset (Fin 2 × Bool)).card = 2 := by decide
      rw [hm, shannonEntropy_finsetUniform, hc, Nat.cast_two, Real.logb_self_eq_one one_lt_two]
    unfold rvMutualInfo rvEntropy; linarith
  have hI2 : rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) = binaryEntropy (1 / 4) - 1 / 2 := by
    have hY2 : shannonEntropy (finDistMap Q (fun ω => ω.2.2)) = binaryEntropy (1 / 4) := by
      rw [binaryEntropy_eq_shannonEntropy (1 / 4) (by norm_num) (by norm_num)]; congr 1
      rw [hpush]; apply finDist_eq_of_prob_eq; funext b
      simp only [finDistMap_prob, FinDist.uniform_prob, Fintype.card_prod, Fintype.card_fin,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
      cases b <;> norm_num [encInd, blackwellOut]
    have hUY2 : shannonEntropy (finDistMap Q (fun ω => (ω.1.1.2, ω.2.2))) = 3 / 2 := by
      let D := finDistMap Q (fun ω => (ω.1.1.2, ω.2.2))
      have hd0f : D.prob (0, false) = 1 / 2 := by
        dsimp only [D]; rw [hpush]; norm_num [finDistMap_prob, FinDist.uniform_prob,
          Fintype.sum_prod_type, Fin.sum_univ_two, encInd, blackwellOut]
      have hd0t : D.prob (0, true) = 0 := by
        dsimp only [D]; rw [hpush]; norm_num [finDistMap_prob, FinDist.uniform_prob,
          Fintype.sum_prod_type, Fin.sum_univ_two, encInd, blackwellOut]
      have hd1f : D.prob (1, false) = 1 / 4 := by
        dsimp only [D]; rw [hpush]; norm_num [finDistMap_prob, FinDist.uniform_prob,
          Fintype.sum_prod_type, Fin.sum_univ_two, encInd, blackwellOut]
      have hd1t : D.prob (1, true) = 1 / 4 := by
        dsimp only [D]; rw [hpush]; norm_num [finDistMap_prob, FinDist.uniform_prob,
          Fintype.sum_prod_type, Fin.sum_univ_two, encInd, blackwellOut]
      have hl2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
      have hl4 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
        rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]; norm_num
      change shannonEntropy D = 3 / 2; unfold shannonEntropy
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool,
        hd0f, hd0t, hd1f, hd1t, hl2, hl4]; norm_num
    unfold rvMutualInfo rvEntropy; linarith
  have hI12 : rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2) = 0 := by unfold rvMutualInfo rvEntropy; linarith
  exact ⟨P_ind, by decide, by decide, by linarith [hI1], by linarith [hI2], by linarith [hI1, hI2, hI12]⟩
/-- **Strict Separation Between Correlated and Independent Auxiliaries on the Blackwell Channel
(`blackwell_independent_aux_strictly_below_log2_3`):** For **every** pair of finite auxiliary alphabets `U₁, U₂` (of
arbitrary finite cardinalities) and
**every** joint auxiliary-input distribution `P_AUX : FinDist ((U₁ × U₂) × Fin 3)` under which
`U₁` and `U₂` are independent (`I(U₁; U₂) = 0`, including every factored encoding `finDistBind (finDistProd P₁ P₂)
enc`), the achieved sum-rate is **strictly below** `log₂ 3`: `I(U₁; Y₁) + I(U₂; Y₂) < Real.logb 2 3`. -/
theorem blackwell_independent_aux_strictly_below_log2_3 {U₁ U₂ : Type*}
    [Fintype U₁] [Fintype U₂] [DecidableEq U₁] [DecidableEq U₂] :
    (∀ (P_AUX : FinDist ((U₁ × U₂) × Fin 3)),
      let Q := auxBcJoint blackwellBC P_AUX
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2) = 0 →
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
        rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) < Real.logb 2 3) ∧
    (∀ (P₁ : FinDist U₁) (P₂ : FinDist U₂) (enc : U₁ × U₂ → FinDist (Fin 3)),
      let Q := auxBcJoint blackwellBC (finDistBind (finDistProd P₁ P₂) enc)
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
        rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) < Real.logb 2 3) := by
  have hmain : ∀ (P_AUX : FinDist ((U₁ × U₂) × Fin 3)),
      let Q := auxBcJoint blackwellBC P_AUX
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2) = 0 →
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
        rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) < Real.logb 2 3 := by
    intro P_AUX; dsimp only; intro hind
    let Q := auxBcJoint blackwellBC P_AUX
    have hinj := witness_blackwell_transitions_decide.2.1
    have hHub := blackwell_correlated_achieves_log2_3.1 P_AUX
    have hsl12 := marton_sum_rate_slack_identity Q
      (fun ω => ω.1.1.1) (fun ω => ω.1.1.2) (fun ω => ω.2.1) (fun ω => ω.2.2)
    have hnn_ce12 := rvCondEntropy_nonneg Q (fun ω => (ω.2.1, ω.2.2)) (fun ω => (ω.1.1.1, ω.1.1.2))
    have hnn_ci1 := rvCondMutualInfo_nonneg Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) (fun ω => ω.2.1)
    have hnn_ci2 := rvCondMutualInfo_nonneg Q (fun ω => ω.1.1.2) (fun ω => (ω.1.1.1, ω.2.1)) (fun ω => ω.2.2)
    have hle : rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
        rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) ≤ Real.logb 2 3 := by
      change rvEntropy Q (fun ω => (ω.2.1, ω.2.2)) ≤ Real.logb 2 3 at hHub; linarith
    refine lt_of_le_of_ne hle fun heq => ?_
    change rvEntropy Q (fun ω => (ω.2.1, ω.2.2)) ≤ Real.logb 2 3 at hHub
    have hHY : rvEntropy Q Prod.snd = Real.logb 2 3 := by
      change rvEntropy Q (fun ω => (ω.2.1, ω.2.2)) = Real.logb 2 3; linarith
    have hce0 : rvCondEntropy Q Prod.snd (fun ω => ω.1.1) = 0 := by
      change rvCondEntropy Q (fun ω => (ω.2.1, ω.2.2)) (fun ω => (ω.1.1.1, ω.1.1.2)) = 0; linarith
    have hci1 : rvCondMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) (fun ω => ω.2.1) = 0 := by linarith
    have hci2 : rvCondMutualInfo Q (fun ω => ω.1.1.2) (fun ω => (ω.1.1.1, ω.2.1)) (fun ω => ω.2.2) = 0 := by linarith
    have hsl21 := marton_sum_rate_slack_identity Q
      (fun ω => ω.1.1.2) (fun ω => ω.1.1.1) (fun ω => ω.2.2) (fun ω => ω.2.1)
    have hHY_sw : rvEntropy Q (fun ω => (ω.2.2, ω.2.1)) = Real.logb 2 3 :=
      (rvEntropy_eq_of_same_fibers Q _ Prod.snd (fun _ _ => by simp [Prod.ext_iff, and_comm])).trans hHY
    have hind_sw : rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.1.1.1) = 0 :=
      (rvMutualInfo_symm Q _ _).trans hind
    have hnn_ce21 := rvCondEntropy_nonneg Q (fun ω => (ω.2.2, ω.2.1)) (fun ω => (ω.1.1.2, ω.1.1.1))
    have hnn_ci3 := rvCondMutualInfo_nonneg Q (fun ω => ω.1.1.2) (fun ω => ω.2.1) (fun ω => ω.2.2)
    have hnn_ci4 := rvCondMutualInfo_nonneg Q (fun ω => ω.1.1.1) (fun ω => (ω.1.1.2, ω.2.2)) (fun ω => ω.2.1)
    have hci3 : rvCondMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.1) (fun ω => ω.2.2) = 0 := by linarith
    have hci4 : rvCondMutualInfo Q (fun ω => ω.1.1.1) (fun ω => (ω.1.1.2, ω.2.2)) (fun ω => ω.2.1) = 0 := by linarith
    -- Step 1: Uniformity `P_X = Unif(Fin 3)` from `H(Y₁, Y₂) = log₂ 3`
    have hPX_unif : finDistMap P_AUX Prod.snd = FinDist.uniform (Fin 3) := by
      apply finDist_eq_of_prob_eq
      apply (shannonEntropy_eq_logb_card_iff (finDistMap P_AUX Prod.snd)).mp
      rw [Fintype.card_fin, Nat.cast_ofNat, ← (blackwell_output_entropy_eq_and_le P_AUX).1, hHY]
    let p (u₁ : U₁) (u₂ : U₂) (x : Fin 3) : ℝ := P_AUX.prob ((u₁, u₂), x)
    let m₁ (u₁ : U₁) (x : Fin 3) : ℝ := ∑ u₂ : U₂, p u₁ u₂ x
    let m₂ (u₂ : U₂) (x : Fin 3) : ℝ := ∑ u₁ : U₁, p u₁ u₂ x
    let P₁ (u₁ : U₁) : ℝ := (finDistMap Q (fun ω => ω.1.1.1)).prob u₁
    let P₂ (u₂ : U₂) : ℝ := (finDistMap Q (fun ω => ω.1.1.2)).prob u₂
    have hm1_nn : ∀ u₁ x, 0 ≤ m₁ u₁ x := fun u₁ x => Finset.sum_nonneg fun u₂ _ => P_AUX.nonneg _
    have hm2_nn : ∀ u₂ x, 0 ≤ m₂ u₂ x := fun u₂ x => Finset.sum_nonneg fun u₁ _ => P_AUX.nonneg _
    -- Step 2: Marginal formulas via `blackwell_auxBcJoint_map`
    have hy_marg : ∀ {B : Type} [Fintype B] [DecidableEq B] (h : Bool × Bool → B) (b : B),
        (finDistMap Q (fun ω => h ω.2)).prob b =
          (finDistMap (FinDist.uniform (Fin 3)) (h ∘ blackwellOut)).prob b := fun h b => by
      rw [show (fun ω : ((U₁ × U₂) × Fin 3) × (Bool × Bool) => h ω.2) = h ∘ Prod.snd from rfl,
        ← finDistMap_comp, blackwell_output_dist, hPX_unif, finDistMap_comp]
    have hu1_marg : ∀ {B : Type} [Fintype B] [DecidableEq B] (h : Bool × Bool → B) (u₁ : U₁) (b : B),
        (finDistMap Q (fun ω => (ω.1.1.1, h ω.2))).prob (u₁, b) =
          (if h (false, false) = b then m₁ u₁ 0 else 0) +
          (if h (false, true) = b then m₁ u₁ 1 else 0) +
          (if h (true, false) = b then m₁ u₁ 2 else 0) := by
      intro B _ _ h u₁ b; dsimp only [Q]; rw [blackwell_auxBcJoint_map, finDistMap_prob, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single u₁]
      · simp_rw [Fin.sum_univ_three, Prod.mk.injEq, true_and, Finset.sum_add_distrib]
        have hite : ∀ (c : Prop) [Decidable c] (x : Fin 3),
            (∑ u₂ : U₂, if c then P_AUX.prob ((u₁, u₂), x) else 0) = if c then m₁ u₁ x else 0 := by
          intro c _ x; split_ifs <;> simp [m₁, p]
        rw [hite, hite, hite]; norm_num [blackwellOut]
      · intro u₁' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hu2_marg : ∀ {B : Type} [Fintype B] [DecidableEq B] (h : Bool × Bool → B) (u₂ : U₂) (b : B),
        (finDistMap Q (fun ω => (ω.1.1.2, h ω.2))).prob (u₂, b) =
          (if h (false, false) = b then m₂ u₂ 0 else 0) +
          (if h (false, true) = b then m₂ u₂ 1 else 0) +
          (if h (true, false) = b then m₂ u₂ 2 else 0) := by
      intro B _ _ h u₂ b; dsimp only [Q]; rw [blackwell_auxBcJoint_map, finDistMap_prob, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm, Finset.sum_eq_single u₂]
      · simp_rw [Fin.sum_univ_three, Prod.mk.injEq, true_and, Finset.sum_add_distrib]
        have hite : ∀ (c : Prop) [Decidable c] (x : Fin 3),
            (∑ u₁ : U₁, if c then P_AUX.prob ((u₁, u₂), x) else 0) = if c then m₂ u₂ x else 0 := by
          intro c _ x; split_ifs <;> simp [m₂, p]
        rw [hite, hite, hite]; norm_num [blackwellOut]
      · intro u₂' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hu12_marg : ∀ {B : Type} [Fintype B] [DecidableEq B] (h : Bool × Bool → B) (u₁ : U₁) (u₂ : U₂) (b : B),
        (finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2, h ω.2))).prob (u₁, u₂, b) =
          (if h (false, false) = b then p u₁ u₂ 0 else 0) +
          (if h (false, true) = b then p u₁ u₂ 1 else 0) +
          (if h (true, false) = b then p u₁ u₂ 2 else 0) := by
      intro B _ _ h u₁ u₂ b; dsimp only [Q]; rw [blackwell_auxBcJoint_map, finDistMap_prob, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (u₁, u₂)]
      · simp [Fin.sum_univ_three, blackwellOut, p]
      · rintro ⟨u₁', u₂'⟩ _ hne; refine Finset.sum_eq_zero fun _ _ => ?_
        simp only [Prod.mk.injEq]; split_ifs with h'
        · exact absurd (Prod.ext h'.1 h'.2.1) hne
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Step 3: Sum of `m₁(·, x)` and `m₂(·, x)` equals `1 / 3`
    have hsum_m1 : ∀ x : Fin 3, ∑ u₁ : U₁, m₁ u₁ x = 1 / 3 := fun x => by
      have hx := congrFun (congrArg FinDist.prob hPX_unif) x
      simp only [finDistMap_prob, Fintype.sum_prod_type, FinDist.uniform_prob, Fintype.card_fin,
        Nat.cast_ofNat] at hx
      rw [one_div, ← hx]; refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_ite_eq']; simp [p]
    have hsum_m2 : ∀ x : Fin 3, ∑ u₂ : U₂, m₂ u₂ x = 1 / 3 := fun x => by
      dsimp only [m₂]; rw [Finset.sum_comm]; exact hsum_m1 x
    -- Step 4: Determinism dichotomy `p(u₁, u₂, k) ∈ {0, P₁(u₁) P₂(u₂)}` and `p₁ * p₂ = 0`
    have hp_sum : ∀ u₁ u₂, p u₁ u₂ 0 + p u₁ u₂ 1 + p u₁ u₂ 2 = P₁ u₁ * P₂ u₂ := fun u₁ u₂ => by
      have hi := (rvMutualInfo_eq_zero_iff Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2)).mp hind u₁ u₂
      have hm := hu12_marg (fun _ => ()) u₁ u₂ ()
      have heq_p : (finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2, ()))).prob (u₁, u₂, ()) =
          (finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2))).prob (u₁, u₂) := by simp [finDistMap_prob, Prod.ext_iff]
      simp only [↓reduceIte] at hm; linarith
    have hp_excl : ∀ u₁ u₂ (x₁ x₂ : Fin 3), 0 < p u₁ u₂ x₁ → 0 < p u₁ u₂ x₂ → x₁ = x₂ := by
      intro u₁ u₂ x₁ x₂ h1 h2
      have hdet := (rvCondEntropy_eq_zero_iff Q Prod.snd (fun ω => ω.1.1)).mp hce0
      have hprob : ∀ x : Fin 3, (finDistMap Q (fun ω => (ω.2, ω.1.1))).prob (blackwellOut x, (u₁, u₂)) =
          p u₁ u₂ x := fun x => by
        dsimp only [Q]; rw [blackwell_auxBcJoint_map, finDistMap_prob, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (u₁, u₂), Finset.sum_eq_single x]
        · simp [p]
        · intro x' _ hne; have hc : ¬(blackwellOut x' = blackwellOut x) := fun h => hne (hinj _ _ h); simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      exact hinj x₁ x₂ (hdet (blackwellOut x₁) (blackwellOut x₂) (u₁, u₂)
        (by rwa [hprob]) (by rwa [hprob]))
    have hprod0 : ∀ u₁ u₂, p u₁ u₂ 1 * p u₁ u₂ 2 = 0 := fun u₁ u₂ => by
      rcases eq_or_lt_of_le (P_AUX.nonneg ((u₁, u₂), 1)) with h1 | h1
      · change 0 = p u₁ u₂ 1 at h1; rw [← h1, zero_mul]
      · rcases eq_or_lt_of_le (P_AUX.nonneg ((u₁, u₂), 2)) with h2 | h2
        · change 0 = p u₁ u₂ 2 at h2; rw [← h2, mul_zero]
        · exact absurd (hp_excl u₁ u₂ 1 2 h1 h2) (by decide)
    have hdich1 : ∀ u₁ u₂, p u₁ u₂ 1 = 0 ∨ p u₁ u₂ 1 = P₁ u₁ * P₂ u₂ := fun u₁ u₂ => by
      rcases eq_or_lt_of_le (P_AUX.nonneg ((u₁, u₂), 1)) with h1 | h1
      · exact Or.inl h1.symm
      · have h0 : p u₁ u₂ 0 = 0 := le_antisymm (le_of_not_gt fun h0 =>
          absurd (hp_excl u₁ u₂ 1 0 h1 h0) (by decide)) (P_AUX.nonneg _)
        have h2 : p u₁ u₂ 2 = 0 := le_antisymm (le_of_not_gt fun h2 =>
          absurd (hp_excl u₁ u₂ 1 2 h1 h2) (by decide)) (P_AUX.nonneg _)
        exact Or.inr (by linarith [hp_sum u₁ u₂])
    have hdich2 : ∀ u₁ u₂, p u₁ u₂ 2 = 0 ∨ p u₁ u₂ 2 = P₁ u₁ * P₂ u₂ := fun u₁ u₂ => by
      rcases eq_or_lt_of_le (P_AUX.nonneg ((u₁, u₂), 2)) with h2 | h2
      · exact Or.inl h2.symm
      · have h0 : p u₁ u₂ 0 = 0 := le_antisymm (le_of_not_gt fun h0 =>
          absurd (hp_excl u₁ u₂ 2 0 h2 h0) (by decide)) (P_AUX.nonneg _)
        have h1 : p u₁ u₂ 1 = 0 := le_antisymm (le_of_not_gt fun h1 =>
          absurd (hp_excl u₁ u₂ 2 1 h2 h1) (by decide)) (P_AUX.nonneg _)
        exact Or.inr (by linarith [hp_sum u₁ u₂])
    -- Step 5: Four conditional-independence polynomial relations
    have hY1f : (finDistMap Q (fun ω => ω.2.1)).prob false = 2 / 3 := by
      rw [hy_marg Prod.fst false]; norm_num [finDistMap_prob, FinDist.uniform_prob, Fin.sum_univ_three, blackwellOut]
    have hY1t : (finDistMap Q (fun ω => ω.2.1)).prob true = 1 / 3 := by
      rw [hy_marg Prod.fst true]; norm_num [finDistMap_prob, FinDist.uniform_prob, Fin.sum_univ_three, blackwellOut]
    have hY2f : (finDistMap Q (fun ω => ω.2.2)).prob false = 2 / 3 := by
      rw [hy_marg Prod.snd false]; norm_num [finDistMap_prob, FinDist.uniform_prob, Fin.sum_univ_three, blackwellOut]
    have hY2t : (finDistMap Q (fun ω => ω.2.2)).prob true = 1 / 3 := by
      rw [hy_marg Prod.snd true]; norm_num [finDistMap_prob, FinDist.uniform_prob, Fin.sum_univ_three, blackwellOut]
    have hY21tf : (finDistMap Q (fun ω => (ω.2.2, ω.2.1))).prob (true, false) = 1 / 3 := by
      rw [hy_marg (fun y => (y.2, y.1)) (true, false)]
      norm_num [finDistMap_prob, FinDist.uniform_prob, Fin.sum_univ_three, blackwellOut]
    have hY12tf : (finDistMap Q (fun ω => (ω.2.1, ω.2.2))).prob (true, false) = 1 / 3 := by
      rw [hy_marg (fun y => (y.1, y.2)) (true, false)]
      norm_num [finDistMap_prob, FinDist.uniform_prob, Fin.sum_univ_three, blackwellOut]
    have hP1_eq : ∀ u₁, P₁ u₁ = 2 * m₁ u₁ 1 + m₁ u₁ 2 := fun u₁ => by
      have hc := (rvCondMutualInfo_eq_zero_iff Q _ _ _).mp hci1 u₁ true false
      have e1 : (finDistMap Q (fun ω => (ω.1.1.1, ω.2.2, ω.2.1))).prob (u₁, true, false) = m₁ u₁ 1 := by
        simpa using hu1_marg (fun y => (y.2, y.1)) u₁ (true, false)
      have e3 : (finDistMap Q (fun ω => (ω.1.1.1, ω.2.1))).prob (u₁, false) = m₁ u₁ 0 + m₁ u₁ 1 := by
        simpa using hu1_marg Prod.fst u₁ false
      have eP : P₁ u₁ = m₁ u₁ 0 + m₁ u₁ 1 + m₁ u₁ 2 := by
        have h0 := hu1_marg (fun _ => ()) u₁ (); simp only [↓reduceIte] at h0
        have hp : (finDistMap Q (fun ω => (ω.1.1.1, ()))).prob (u₁, ()) = P₁ u₁ := by simp [P₁, finDistMap_prob]
        linarith
      rw [e1, hY1f, e3, hY21tf] at hc; linarith
    have hP2_eq : ∀ u₂, P₂ u₂ = 2 * m₂ u₂ 2 + m₂ u₂ 1 := fun u₂ => by
      have hc := (rvCondMutualInfo_eq_zero_iff Q _ _ _).mp hci3 u₂ true false
      have e1 : (finDistMap Q (fun ω => (ω.1.1.2, ω.2.1, ω.2.2))).prob (u₂, true, false) = m₂ u₂ 2 := by
        simpa using hu2_marg (fun y => (y.1, y.2)) u₂ (true, false)
      have e3 : (finDistMap Q (fun ω => (ω.1.1.2, ω.2.2))).prob (u₂, false) = m₂ u₂ 0 + m₂ u₂ 2 := by
        simpa using hu2_marg Prod.snd u₂ false
      have eP : P₂ u₂ = m₂ u₂ 0 + m₂ u₂ 1 + m₂ u₂ 2 := by
        have h0 := hu2_marg (fun _ => ()) u₂ (); simp only [↓reduceIte] at h0
        have hp : (finDistMap Q (fun ω => (ω.1.1.2, ()))).prob (u₂, ()) = P₂ u₂ := by simp [P₂, finDistMap_prob]
        linarith
      rw [e1, hY2f, e3, hY12tf] at hc; linarith
    have hp1_eq : ∀ u₁ u₂, p u₁ u₂ 1 = 3 * m₁ u₁ 1 * m₂ u₂ 1 := fun u₁ u₂ => by
      have hc := (rvCondMutualInfo_eq_zero_iff Q _ _ _).mp hci2 u₂ (u₁, false) true
      have e1 : (finDistMap Q (fun ω => (ω.1.1.2, (ω.1.1.1, ω.2.1), ω.2.2))).prob (u₂, (u₁, false), true) =
          p u₁ u₂ 1 := by
        have hrw : (finDistMap Q (fun ω => (ω.1.1.2, (ω.1.1.1, ω.2.1), ω.2.2))).prob (u₂, (u₁, false), true) =
            (finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2, ω.2))).prob (u₁, u₂, (false, true)) :=
          Finset.sum_congr rfl fun ω _ => if_congr (by simp [Prod.ext_iff]; tauto) rfl rfl
        rw [hrw]; simpa using hu12_marg id u₁ u₂ (false, true)
      have e3 : (finDistMap Q (fun ω => (ω.1.1.2, ω.2.2))).prob (u₂, true) = m₂ u₂ 1 := by
        simpa using hu2_marg Prod.snd u₂ true
      have e4 : (finDistMap Q (fun ω => ((ω.1.1.1, ω.2.1), ω.2.2))).prob ((u₁, false), true) = m₁ u₁ 1 := by
        have hrw : (finDistMap Q (fun ω => ((ω.1.1.1, ω.2.1), ω.2.2))).prob ((u₁, false), true) =
            (finDistMap Q (fun ω => (ω.1.1.1, ω.2))).prob (u₁, (false, true)) :=
          Finset.sum_congr rfl fun ω _ => if_congr (by simp [Prod.ext_iff]; tauto) rfl rfl
        rw [hrw]; simpa using hu1_marg id u₁ (false, true)
      rw [e1, hY2t, e3, e4] at hc; linarith
    have hp2_eq : ∀ u₁ u₂, p u₁ u₂ 2 = 3 * m₁ u₁ 2 * m₂ u₂ 2 := fun u₁ u₂ => by
      have hc := (rvCondMutualInfo_eq_zero_iff Q _ _ _).mp hci4 u₁ (u₂, false) true
      have e1 : (finDistMap Q (fun ω => (ω.1.1.1, (ω.1.1.2, ω.2.2), ω.2.1))).prob (u₁, (u₂, false), true) =
          p u₁ u₂ 2 := by
        have hrw : (finDistMap Q (fun ω => (ω.1.1.1, (ω.1.1.2, ω.2.2), ω.2.1))).prob (u₁, (u₂, false), true) =
            (finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2, ω.2))).prob (u₁, u₂, (true, false)) :=
          Finset.sum_congr rfl fun ω _ => if_congr (by simp [Prod.ext_iff]; tauto) rfl rfl
        rw [hrw]; simpa using hu12_marg id u₁ u₂ (true, false)
      have e3 : (finDistMap Q (fun ω => (ω.1.1.1, ω.2.1))).prob (u₁, true) = m₁ u₁ 2 := by
        simpa using hu1_marg Prod.fst u₁ true
      have e4 : (finDistMap Q (fun ω => ((ω.1.1.2, ω.2.2), ω.2.1))).prob ((u₂, false), true) = m₂ u₂ 2 := by
        have hrw : (finDistMap Q (fun ω => ((ω.1.1.2, ω.2.2), ω.2.1))).prob ((u₂, false), true) =
            (finDistMap Q (fun ω => (ω.1.1.2, ω.2))).prob (u₂, (true, false)) :=
          Finset.sum_congr rfl fun ω _ => if_congr (by simp [Prod.ext_iff]; tauto) rfl rfl
        rw [hrw]; simpa using hu2_marg id u₂ (true, false)
      rw [e1, hY1t, e3, e4] at hc; linarith
    -- Step 6: Extract positive support witnesses and derive the `3 = 6` polynomial contradiction
    rcases exists_pos_of_sum_eq_third (fun u₁ => m₁ u₁ 1) (hsum_m1 1) with ⟨u₁_a, hu1a⟩
    rcases exists_pos_of_sum_eq_third (fun u₁ => m₁ u₁ 2) (hsum_m1 2) with ⟨u₁_b, hu1b⟩
    rcases exists_pos_of_sum_eq_third (fun u₂ => m₂ u₂ 1) (hsum_m2 1) with ⟨u₂_a, hu2a⟩
    rcases exists_pos_of_sum_eq_third (fun u₂ => m₂ u₂ 2) (hsum_m2 2) with ⟨u₂_b, hu2b⟩
    exact blackwell_poly_contradiction p m₁ m₂ P₁ P₂ hm2_nn hprod0 hdich1 hdich2
      hP1_eq hP2_eq hp1_eq hp2_eq u₁_a u₁_b u₂_a u₂_b hu1a hu1b hu2a hu2b
  refine ⟨hmain, fun P₁ P₂ enc => hmain (finDistBind (finDistProd P₁ P₂) enc) ?_⟩
  let Q := auxBcJoint blackwellBC (finDistBind (finDistProd P₁ P₂) enc)
  have hm12 : finDistMap Q (fun ω => (ω.1.1.1, ω.1.1.2)) = finDistProd P₁ P₂ := by
    dsimp only [Q, auxBcJoint]
    rw [show (fun ω : (((U₁ × U₂) × Fin 3) × (Bool × Bool)) => (ω.1.1.1, ω.1.1.2)) =
      Prod.fst ∘ Prod.fst from rfl, ← finDistMap_comp, finDistMap_bind_fst, finDistMap_bind_fst]
  have hm1 : finDistMap Q (fun ω => ω.1.1.1) = P₁ := by
    rw [show (fun ω : (((U₁ × U₂) × Fin 3) × (Bool × Bool)) => ω.1.1.1) =
      Prod.fst ∘ (fun ω => (ω.1.1.1, ω.1.1.2)) from rfl, ← finDistMap_comp, hm12, finDistMap_prod_fst]
  have hm2 : finDistMap Q (fun ω => ω.1.1.2) = P₂ := by
    rw [show (fun ω : (((U₁ × U₂) × Fin 3) × (Bool × Bool)) => ω.1.1.2) =
      Prod.snd ∘ (fun ω => (ω.1.1.1, ω.1.1.2)) from rfl, ← finDistMap_comp, hm12, finDistMap_prod_snd]
  unfold rvMutualInfo rvEntropy; dsimp only [Q] at hm12 hm1 hm2; rw [hm1, hm2, hm12, shannonEntropy_prod]; ring
end BlackwellBroadcastSeparation
end PNP.Marton79BroadcastInnerOuterCore
