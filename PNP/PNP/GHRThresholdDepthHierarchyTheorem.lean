/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GHRWeightedToUnweightedMajCore

/-!
# Depth-`d` Threshold Collapse (`LT_d ⊆ \widehat{LT}_{d+1}`), `TC^0` Weight-Invariance, and `IP_2` Bounds

This module proves the main constant-depth threshold circuit hierarchy theorem of Goldmann, Håstad,
and Razborov (Comput. Complexity 2(4):277–300, 1992), establishes exact weight-invariance of `TC^0`
against the published `PNP.ThresholdAndNaturalProofsFrontier.InTC0` circuit model, and derives the
general weighted-majority discriminator lemma together with exponential `MAJ ∘ AND` lower bounds for
the binary inner product function `IP_2`:

1. **Parallel DAG Merging & Wire Lifting (`Section 1`):**
   - Defines projection gates (`projRealLTF`, `projLTFGate`) and injective wire-lifting
     (`liftLTFGate`) preserving semantics and maximum weight.
   - Constructs layer-preserving pairwise and `Fin K`-indexed DAG merging
     (`mergeTwoLayeredIntTC`, `mergeFamilyLayeredIntTC`) with additive gate count and non-increasing
     maximum weight.
2. **Top-Down Depth Collapse & GHR Main Theorem (`Section 2`):**
   - Proves by top-down induction on depth `d` (`ghr_top_down_collapse_poly`) that any integer
     threshold gate fed by a depth-`d` arbitrary-real-weight `LayeredRealTC` DAG collapses to an
     exact-depth `IntThreshCircuit n d` of polynomial size and polynomial weight.
   - Deduces the **GHR Main Theorem (`ghr_realThreshCircuit_collapse` and
     `lt_d_subset_hat_lt_d_succ`)**: for every constant depth `d`, every language in `LT_{d+1}`
     belongs to both `\widehat{LT}_{d+2}` and depth-`(d + 2)` pure unweighted majority circuits
     (`InLTd d L → InHatLTd (d + 1) L ∧ InUnweightedMajDepth (d + 1) L`).
3. **Exact `TC^0` Weight-Invariance (`Section 3`):**
   - Establishes fixed-depth equivalence `InHatLTd d L ↔ InUnweightedMajDepth d L`
     (`inHatLTd_iff_inUnweightedMajDepth`) via exact compilation of `UnweightedMajCircuit` into
     `IntThreshCircuit`.
   - Compiles `IntThreshCircuit n d` directly into well-formed `TC0Circuit` (`inHatTC0_implies_inTC0`)
     and compiles arbitrary well-formed `TC0Circuit` (with arbitrary `.neg` chains, source
     multiplicities, and thresholds) into `RealThreshCircuit n D` (`inTC0_implies_inRealTC0`).
   - Closes the exact four-way equivalence (`tc0_weight_invariance_iff`):
     `InRealTC0 L ↔ InHatTC0 L ↔ InUnweightedMajTC0 L ↔ InTC0 L`.
4. **General Discriminator Lemma & Exponential `MAJ ∘ AND` Lower Bound for `IP_2` (`Section 4`):**
   - Proves the general weighted-majority discriminator lemma (`weighted_maj_discriminator_lemma`)
     and its unweighted-majority specialization (`unweighted_maj_discriminator_lemma`) for arbitrary
     probability distributions `μPos`, `μNeg` supported on `f⁻¹(true)` and `f⁻¹(false)`.
   - Defines literal-conjunction gates (`ANDLitGate`, `ANDkGate`), proves rectangle factorization on
     concatenated words (`andLitGate_rectangle_factor`), and combines the discriminator lemma with
     Lindsey's lemma (`PNP.ThresholdAndNaturalProofsFrontier.lindsey_lemma_ip2_bool`) to prove the
     exponential lower bounds `2 ^ (n / 2) ≤ 8 * top.weightSum` (`ip2_maj_and_weight_exp_lb`) and
     `2 ^ (n / 2) ≤ 8 * u.wires.length` (`ip2_unweighted_maj_and_exp_lb`,
     `ip2_unweighted_maj_andk_exp_lb`), contrasting directly with `ip2_in_TC0_depth3`.

## References

- Mikael Goldmann, Johan Håstad, and Alexander Razborov, *Majority gates vs. general weighted
  threshold gates*, Comput. Complexity 2(4):277–300, 1992, `doi:10.1007/bf01200426`.
- András Hajnal, Wolfgang Maass, Pavel Pudlák, Mario Szegedy, and György Turán, *Threshold circuits
  of bounded depth*, J. Comput. Syst. Sci. 46(2):129–154, 1993.
-/

namespace PNP.GHRThresholdDepthHierarchyTheorem

open scoped BigOperators
open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length wordAssignment)
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.GHRWeightBoundMurogaCore
open PNP.GHRWeightedToUnweightedMajCore

/-! ## Section 1: Projection, Wire Lifting, and Parallel DAG Merging -/

/-- A single-wire projection gate in `RealLTF tw` outputting wire `i`. -/
def projRealLTF (tw : Nat) (i : Fin tw) : RealLTF tw where
  weights j := if j = i then 1 else 0
  threshold := 1

/-- Exact semantics of `projRealLTF`: outputs wire `i`. -/
theorem projRealLTF_eval {tw : Nat} (i : Fin tw) (v : BoolVec tw) :
    (projRealLTF tw i).eval v = v i := by
  apply Bool.eq_iff_iff.mpr
  rw [RealLTF.eval_eq_true_iff]
  unfold RealLTF.fires RealLTF.weightedSum projRealLTF
  simp only
  have hsum : (∑ j : Fin tw, (if j = i then (1 : ℝ) else 0) * bitReal (v j)) = bitReal (v i) := by
    have hpt : ∀ j : Fin tw,
        (if j = i then (1 : ℝ) else 0) * bitReal (v j) = if j = i then bitReal (v j) else 0 := by
      intro j; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => hpt j)]
    simp
  rw [hsum]
  cases v i <;> norm_num [bitReal]

/-- A single-wire projection gate in `LTFGate tw` outputting wire `i`. -/
def projLTFGate (tw : Nat) (i : Fin tw) : LTFGate tw where
  weights j := if j = i then 1 else 0
  threshold := 1

/-- Exact semantics of `projLTFGate`: outputs wire `i`. -/
theorem projLTFGate_eval {tw : Nat} (i : Fin tw) (v : BoolVec tw) :
    (projLTFGate tw i).eval v = v i := by
  unfold LTFGate.eval
  rw [ltfGate_weightedSum_eq_sum]
  unfold projLTFGate
  simp only
  have hsum : (∑ j : Fin tw, (if j = i then (1 : Int) else 0) * bitInt (v j)) = bitInt (v i) := by
    have hpt : ∀ j : Fin tw,
        (if j = i then (1 : Int) else 0) * bitInt (v j) = if j = i then bitInt (v j) else 0 := by
      intro j; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => hpt j)]
    simp
  rw [hsum]
  cases v i <;> simp [bitInt]

/-- Maximum weight of `projLTFGate` is `1`. -/
theorem projLTFGate_maxWeight {tw : Nat} (i : Fin tw) :
    ltfMaxWeight (projLTFGate tw i) = 1 := by
  apply le_antisymm
  · rw [ltfMaxWeight_le_iff]
    refine ⟨fun j => ?_, by simp [projLTFGate]⟩
    unfold projLTFGate; dsimp only; split_ifs <;> decide
  · exact ltf_threshold_natAbs_le_maxWeight (projLTFGate tw i)

/-- Lift an integer threshold gate `g : LTFGate tw₁` along a wire embedding `emb : Fin tw₁ → Fin tw₂`
by placing `g.weights i` on wire `emb i`. -/
def liftLTFGate {tw₁ tw₂ : Nat} (emb : Fin tw₁ → Fin tw₂) (g : LTFGate tw₁) : LTFGate tw₂ where
  weights j := ∑ i : Fin tw₁, if emb i = j then g.weights i else 0
  threshold := g.threshold

/-- Lifting an `LTFGate` preserves its weighted sum on any compatible wire assignment. -/
theorem liftLTFGate_weightedSum {tw₁ tw₂ : Nat} (emb : Fin tw₁ → Fin tw₂) (g : LTFGate tw₁)
    (v₁ : BoolVec tw₁) (v₂ : BoolVec tw₂) (hcompat : ∀ i, v₂ (emb i) = v₁ i) :
    (liftLTFGate emb g).weightedSum v₂ = g.weightedSum v₁ := by
  rw [ltfGate_weightedSum_eq_sum, ltfGate_weightedSum_eq_sum]
  unfold liftLTFGate
  simp only
  calc ∑ j : Fin tw₂, (∑ i : Fin tw₁, if emb i = j then g.weights i else 0) * bitInt (v₂ j)
      = ∑ j : Fin tw₂, ∑ i : Fin tw₁, (if emb i = j then g.weights i * bitInt (v₂ j) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
    _ = ∑ i : Fin tw₁, ∑ j : Fin tw₂, (if emb i = j then g.weights i * bitInt (v₂ j) else 0) :=
          Finset.sum_comm
    _ = ∑ i : Fin tw₁, g.weights i * bitInt (v₂ (emb i)) := by
          refine Finset.sum_congr rfl fun i _ => by simp
    _ = ∑ i : Fin tw₁, g.weights i * bitInt (v₁ i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hcompat i]

/-- Lifting an `LTFGate` preserves exact Boolean evaluation on compatible wire assignments. -/
theorem liftLTFGate_eval {tw₁ tw₂ : Nat} (emb : Fin tw₁ → Fin tw₂) (g : LTFGate tw₁)
    (v₁ : BoolVec tw₁) (v₂ : BoolVec tw₂) (hcompat : ∀ i, v₂ (emb i) = v₁ i) :
    (liftLTFGate emb g).eval v₂ = g.eval v₁ := by
  unfold LTFGate.eval
  rw [liftLTFGate_weightedSum emb g v₁ v₂ hcompat]
  rfl

/-- Lifting an `LTFGate` along an injective wire embedding does not increase `ltfMaxWeight`. -/
theorem liftLTFGate_maxWeight_le {tw₁ tw₂ : Nat} {emb : Fin tw₁ → Fin tw₂}
    (hemb : Function.Injective emb) (g : LTFGate tw₁) :
    ltfMaxWeight (liftLTFGate emb g) ≤ ltfMaxWeight g := by
  rw [ltfMaxWeight_le_iff]
  refine ⟨fun j => ?_, ltf_threshold_natAbs_le_maxWeight g⟩
  unfold liftLTFGate; dsimp only
  by_cases hex : ∃ i : Fin tw₁, emb i = j
  · rcases hex with ⟨i₀, hi₀⟩
    have hsum : (∑ i : Fin tw₁, if emb i = j then g.weights i else 0) = g.weights i₀ := by
      have hpt : ∀ i : Fin tw₁,
          (if emb i = j then g.weights i else 0) = if i = i₀ then g.weights i else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · have hne : emb i ≠ j := fun h => hi (hemb (h.trans hi₀.symm))
          simp [hi, hne]
      rw [Finset.sum_congr rfl (fun i _ => hpt i)]
      simp
    rw [hsum]
    exact ltf_weight_natAbs_le_maxWeight g i₀
  · have hzero : (∑ i : Fin tw₁, if emb i = j then g.weights i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : emb i ≠ j := fun h => hex ⟨i, h⟩
      simp [hne]
    rw [hzero]
    simp

/-- A width-`0` `LayeredIntTC n d n` carrying only the `n` input wires across `d` empty layers. -/
def emptyLayeredIntTC (n : Nat) : (d : Nat) → LayeredIntTC n d n
  | 0 => .inputs
  | d + 1 => .addLayer (emptyLayeredIntTC n d) 0 (fun j => Fin.elim0 j)

/-- Gate count of `emptyLayeredIntTC` is `0`. -/
theorem emptyLayeredIntTC_gateCount (n d : Nat) : (emptyLayeredIntTC n d).gateCount = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [emptyLayeredIntTC, LayeredIntTC.gateCount, ih]

/-- Maximum weight of `emptyLayeredIntTC` is `0`. -/
theorem emptyLayeredIntTC_maxWeight (n d : Nat) : (emptyLayeredIntTC n d).maxWeight = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [emptyLayeredIntTC, LayeredIntTC.maxWeight, ih]

/-- Packed result of merging two depth-`d` `LayeredIntTC` DAGs into a single depth-`d` DAG. -/
structure MergedTwoLayeredIntTC (n d twA twB : Nat)
    (A : LayeredIntTC n d twA) (B : LayeredIntTC n d twB) where
  -- Total wire count of the merged DAG.
  totalWires : Nat
  -- Merged depth-`d` integer threshold DAG.
  merged : LayeredIntTC n d totalWires
  -- Wire embedding for `A`.
  embA : Fin twA → Fin totalWires
  -- Wire embedding for `B`.
  embB : Fin twB → Fin totalWires
  -- Injectivity of `embA`.
  embA_inj : Function.Injective embA
  -- Injectivity of `embB`.
  embB_inj : Function.Injective embB
  -- Semantic preservation on all wires of `A`.
  evalA : ∀ (x : BoolVec n) (i : Fin twA), merged.evalWires x (embA i) = A.evalWires x i
  -- Semantic preservation on all wires of `B`.
  evalB : ∀ (x : BoolVec n) (j : Fin twB), merged.evalWires x (embB j) = B.evalWires x j
  -- Exact additive gate count.
  gateCount_eq : merged.gateCount = A.gateCount + B.gateCount
  -- Maximum weight does not exceed `max A.maxWeight B.maxWeight`.
  maxWeight_le : merged.maxWeight ≤ max A.maxWeight B.maxWeight

/-- Merge two depth-`d` `LayeredIntTC` DAGs layer-by-layer with exact additive gate count and
non-increasing maximum weight. -/
def mergeTwoLayeredIntTC {n d twA twB : Nat}
    (A : LayeredIntTC n d twA) (B : LayeredIntTC n d twB) :
    MergedTwoLayeredIntTC n d twA twB A B := by
  induction d generalizing twA twB with
  | zero =>
    cases A with
    | inputs =>
      cases B with
      | inputs =>
        exact
          { totalWires := n
            merged := .inputs
            embA := id
            embB := id
            embA_inj := Function.injective_id
            embB_inj := Function.injective_id
            evalA := fun _ _ => rfl
            evalB := fun _ _ => rfl
            gateCount_eq := rfl
            maxWeight_le := le_refl 0 }
  | succ d ih =>
    cases A with
    | addLayer prevA wA gatesA =>
      rename_i twPrevA
      cases B with
      | addLayer prevB wB gatesB =>
        rename_i twPrevB
        let recM := ih prevA prevB
        let newGates : Fin (wA + wB) → LTFGate recM.totalWires := fun k =>
          if h : k.val < wA then liftLTFGate recM.embA (gatesA ⟨k.val, h⟩)
          else liftLTFGate recM.embB (gatesB ⟨k.val - wA, by omega⟩)
        let merged' : LayeredIntTC n (d + 1) (recM.totalWires + (wA + wB)) :=
          .addLayer recM.merged (wA + wB) newGates
        let embA' : Fin (twPrevA + wA) → Fin (recM.totalWires + (wA + wB)) := fun i =>
          if h : i.val < twPrevA then
            Fin.castAdd (wA + wB) (recM.embA ⟨i.val, h⟩)
          else
            Fin.natAdd recM.totalWires ⟨i.val - twPrevA, by omega⟩
        let embB' : Fin (twPrevB + wB) → Fin (recM.totalWires + (wA + wB)) := fun j =>
          if h : j.val < twPrevB then
            Fin.castAdd (wA + wB) (recM.embB ⟨j.val, h⟩)
          else
            Fin.natAdd recM.totalWires ⟨wA + (j.val - twPrevB), by omega⟩
        have hembA_inj : Function.Injective embA' := by
          intro i₁ i₂ heq
          dsimp only [embA'] at heq
          split_ifs at heq with h1 h2 h2
          · have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd] at hv
            have hfi : recM.embA ⟨i₁.val, h1⟩ = recM.embA ⟨i₂.val, h2⟩ := Fin.ext hv
            have hsub := recM.embA_inj hfi
            have hv' : i₁.val = i₂.val := congrArg (fun x : Fin twPrevA => x.val) hsub
            exact Fin.ext hv'
          · have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := (recM.embA ⟨i₁.val, h1⟩).isLt
            omega
          · have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := (recM.embA ⟨i₂.val, h2⟩).isLt
            omega
          · have hv := congrArg Fin.val heq
            simp only [Fin.val_natAdd] at hv
            exact Fin.ext (by omega)
        have hembB_inj : Function.Injective embB' := by
          intro j₁ j₂ heq
          dsimp only [embB'] at heq
          split_ifs at heq with h1 h2 h2
          · have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd] at hv
            have hfj : recM.embB ⟨j₁.val, h1⟩ = recM.embB ⟨j₂.val, h2⟩ := Fin.ext hv
            have hsub := recM.embB_inj hfj
            have hv' : j₁.val = j₂.val := congrArg (fun x : Fin twPrevB => x.val) hsub
            exact Fin.ext hv'
          · have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := (recM.embB ⟨j₁.val, h1⟩).isLt
            omega
          · have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := (recM.embB ⟨j₂.val, h2⟩).isLt
            omega
          · have hv := congrArg Fin.val heq
            simp only [Fin.val_natAdd] at hv
            exact Fin.ext (by omega)
        have hevalA : ∀ (x : BoolVec n) (i : Fin (twPrevA + wA)),
            merged'.evalWires x (embA' i) = (LayeredIntTC.addLayer prevA wA gatesA).evalWires x i := by
          intro x i
          by_cases hi : i.val < twPrevA
          · have hemb : embA' i = Fin.castAdd (wA + wB) (recM.embA ⟨i.val, hi⟩) := by
              simp [embA', hi]
            rw [hemb]
            have hlt : (Fin.castAdd (wA + wB) (recM.embA ⟨i.val, hi⟩)).val < recM.totalWires :=
              (recM.embA ⟨i.val, hi⟩).isLt
            simp only [merged', LayeredIntTC.evalWires, appendBoolVec, hi, hlt, ↓reduceDIte]
            exact recM.evalA x ⟨i.val, hi⟩
          · have hemb : embA' i = Fin.natAdd recM.totalWires ⟨i.val - twPrevA, by omega⟩ := by
              simp [embA', hi]
            rw [hemb]
            have hge : ¬ (recM.totalWires + (i.val - twPrevA) < recM.totalWires) := by omega
            have hsub : recM.totalWires + (i.val - twPrevA) - recM.totalWires = i.val - twPrevA := by
              omega
            have hltwA : i.val - twPrevA < wA := by omega
            simp only [merged', LayeredIntTC.evalWires, appendBoolVec, Fin.val_natAdd, hi, hge,
              ↓reduceDIte, hsub, newGates, hltwA]
            exact liftLTFGate_eval recM.embA (gatesA ⟨i.val - twPrevA, hltwA⟩)
              (prevA.evalWires x) (recM.merged.evalWires x) (recM.evalA x)
        have hevalB : ∀ (x : BoolVec n) (j : Fin (twPrevB + wB)),
            merged'.evalWires x (embB' j) = (LayeredIntTC.addLayer prevB wB gatesB).evalWires x j := by
          intro x j
          by_cases hj : j.val < twPrevB
          · have hemb : embB' j = Fin.castAdd (wA + wB) (recM.embB ⟨j.val, hj⟩) := by
              simp [embB', hj]
            rw [hemb]
            have hlt : (Fin.castAdd (wA + wB) (recM.embB ⟨j.val, hj⟩)).val < recM.totalWires :=
              (recM.embB ⟨j.val, hj⟩).isLt
            simp only [merged', LayeredIntTC.evalWires, appendBoolVec, hj, hlt, ↓reduceDIte]
            exact recM.evalB x ⟨j.val, hj⟩
          · have hemb : embB' j =
                Fin.natAdd recM.totalWires ⟨wA + (j.val - twPrevB), by omega⟩ := by
              simp [embB', hj]
            rw [hemb]
            have hge : ¬ (recM.totalWires + (wA + (j.val - twPrevB)) < recM.totalWires) := by omega
            have hsub :
                recM.totalWires + (wA + (j.val - twPrevB)) - recM.totalWires =
                  wA + (j.val - twPrevB) := by omega
            have hgewA : ¬ (wA + (j.val - twPrevB) < wA) := by omega
            have hsubwA : wA + (j.val - twPrevB) - wA = j.val - twPrevB := by omega
            simp only [merged', LayeredIntTC.evalWires, appendBoolVec, Fin.val_natAdd, hj, hge,
              ↓reduceDIte, hsub, newGates, hgewA, hsubwA]
            exact liftLTFGate_eval recM.embB (gatesB ⟨j.val - twPrevB, by omega⟩)
              (prevB.evalWires x) (recM.merged.evalWires x) (recM.evalB x)
        have hgc : merged'.gateCount =
            (LayeredIntTC.addLayer prevA wA gatesA).gateCount +
              (LayeredIntTC.addLayer prevB wB gatesB).gateCount := by
          simp only [merged', LayeredIntTC.gateCount, recM.gateCount_eq]
          omega
        have hmw : merged'.maxWeight ≤
            max (LayeredIntTC.addLayer prevA wA gatesA).maxWeight
              (LayeredIntTC.addLayer prevB wB gatesB).maxWeight := by
          simp only [merged', LayeredIntTC.maxWeight]
          apply max_le
          · refine le_trans recM.maxWeight_le ?_
            exact max_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
              (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          · refine Finset.sup_le fun k _ => ?_
            dsimp only [newGates]
            split_ifs with hk
            · refine le_trans (liftLTFGate_maxWeight_le recM.embA_inj (gatesA ⟨k.val, hk⟩)) ?_
              have h1 := Finset.le_sup (f := fun a => ltfMaxWeight (gatesA a))
                (Finset.mem_univ (⟨k.val, hk⟩ : Fin wA))
              exact le_trans h1 (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
            · refine le_trans (liftLTFGate_maxWeight_le recM.embB_inj
                (gatesB ⟨k.val - wA, by omega⟩)) ?_
              have h1 := Finset.le_sup (f := fun b => ltfMaxWeight (gatesB b))
                (Finset.mem_univ (⟨k.val - wA, by omega⟩ : Fin wB))
              exact le_trans h1 (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        exact
          { totalWires := recM.totalWires + (wA + wB)
            merged := merged'
            embA := embA'
            embB := embB'
            embA_inj := hembA_inj
            embB_inj := hembB_inj
            evalA := hevalA
            evalB := hevalB
            gateCount_eq := hgc
            maxWeight_le := hmw }

/-- Packed result of merging a `Fin K`-indexed family of depth-`d` `LayeredIntTC` DAGs. -/
structure MergedFamilyLayeredIntTC (n d K : Nat) (tws : Fin K → Nat)
    (Bs : ∀ k : Fin K, LayeredIntTC n d (tws k)) where
  -- Total wire count of the merged DAG.
  totalWires : Nat
  -- Merged depth-`d` integer threshold DAG.
  merged : LayeredIntTC n d totalWires
  -- Wire embedding for each family member `k`.
  emb : ∀ k : Fin K, Fin (tws k) → Fin totalWires
  -- Every embedding `emb k` is injective.
  emb_inj : ∀ k : Fin K, Function.Injective (emb k)
  -- Semantic preservation for every family member `k` and wire `i`.
  eval_eq : ∀ (k : Fin K) (x : BoolVec n) (i : Fin (tws k)),
    merged.evalWires x (emb k i) = (Bs k).evalWires x i
  -- Exact sum gate count across the family.
  gateCount_eq : merged.gateCount = ∑ k : Fin K, (Bs k).gateCount
  -- Maximum weight bounded by the supremum across the family.
  maxWeight_le : merged.maxWeight ≤ Finset.univ.sup fun k : Fin K => (Bs k).maxWeight

/-- Merge a `Fin K`-indexed family of depth-`d` `LayeredIntTC` DAGs by folding
`mergeTwoLayeredIntTC`. -/
def mergeFamilyLayeredIntTC (n d : Nat) :
    ∀ (K : Nat) (tws : Fin K → Nat) (Bs : ∀ k : Fin K, LayeredIntTC n d (tws k)),
      MergedFamilyLayeredIntTC n d K tws Bs
  | 0, _, _ =>
      { totalWires := n
        merged := emptyLayeredIntTC n d
        emb := fun k => Fin.elim0 k
        emb_inj := fun k => Fin.elim0 k
        eval_eq := fun k => Fin.elim0 k
        gateCount_eq := by simp [emptyLayeredIntTC_gateCount]
        maxWeight_le := by simp [emptyLayeredIntTC_maxWeight] }
  | K + 1, tws, Bs =>
      let prev := mergeFamilyLayeredIntTC n d K (fun k => tws k.castSucc) (fun k => Bs k.castSucc)
      let comb := mergeTwoLayeredIntTC prev.merged (Bs (Fin.last K))
      { totalWires := comb.totalWires
        merged := comb.merged
        emb := fun k =>
          Fin.lastCases comb.embB (fun k' => comb.embA ∘ prev.emb k') k
        emb_inj := fun k => by
          refine Fin.lastCases ?_ ?_ k
          · simp only [Fin.lastCases_last]
            exact comb.embB_inj
          · intro k'
            simp only [Fin.lastCases_castSucc]
            exact comb.embA_inj.comp (prev.emb_inj k')
        eval_eq := fun k x i => by
          refine Fin.lastCases (motive := fun k => ∀ i : Fin (tws k),
            comb.merged.evalWires x (Fin.lastCases comb.embB (fun k' => comb.embA ∘ prev.emb k') k i) =
              (Bs k).evalWires x i) ?_ ?_ k i
          · intro i
            simp only [Fin.lastCases_last]
            exact comb.evalB x i
          · intro k' i
            simp only [Fin.lastCases_castSucc, Function.comp_apply]
            rw [comb.evalA, prev.eval_eq]
        gateCount_eq := by
          rw [comb.gateCount_eq, prev.gateCount_eq, Fin.sum_univ_castSucc]
        maxWeight_le := by
          refine le_trans comb.maxWeight_le ?_
          apply max_le
          · refine le_trans prev.maxWeight_le (Finset.sup_le fun k' _ => ?_)
            exact Finset.le_sup (f := fun k : Fin (K + 1) => (Bs k).maxWeight)
              (Finset.mem_univ k'.castSucc)
          · exact Finset.le_sup (f := fun k : Fin (K + 1) => (Bs k).maxWeight)
              (Finset.mem_univ (Fin.last K)) }

/-! ## Section 2: Top-Down Collapse Induction and GHR Main Theorem (`LT_d ⊆ \widehat{LT}_{d+1}`) -/

/-- Lift an integer threshold gate `top2 : LTFGate tw2` to read only the last `tw2` wires of a
`mergedTW + tw2` wire bundle. -/
private def tailLTFGate (mergedTW tw2 : Nat) (top2 : LTFGate tw2) : LTFGate (mergedTW + tw2) where
  weights wire :=
    if h : wire.val < mergedTW then 0
    else top2.weights ⟨wire.val - mergedTW, by omega⟩
  threshold := top2.threshold

private theorem tailLTFGate_eval {mergedTW tw2 : Nat} (top2 : LTFGate tw2)
    (u : BoolVec mergedTW) (v : BoolVec tw2) :
    (tailLTFGate mergedTW tw2 top2).eval (appendBoolVec u v) = top2.eval v := by
  unfold LTFGate.eval
  have hsum : (tailLTFGate mergedTW tw2 top2).weightedSum (appendBoolVec u v) = top2.weightedSum v := by
    rw [ltfGate_weightedSum_eq_sum, ltfGate_weightedSum_eq_sum, Fin.sum_univ_add]
    have hzero : (∑ i : Fin mergedTW,
        (tailLTFGate mergedTW tw2 top2).weights (Fin.castAdd tw2 i) *
          bitInt (appendBoolVec u v (Fin.castAdd tw2 i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [tailLTFGate, i.isLt]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : ¬ (mergedTW + j.val < mergedTW) := by omega
    have hsub : mergedTW + j.val - mergedTW = j.val := by omega
    simp [tailLTFGate, appendBoolVec, hge, hsub]
  rw [hsum]
  rfl

private theorem tailLTFGate_maxWeight_le (mergedTW tw2 : Nat) (top2 : LTFGate tw2) :
    ltfMaxWeight (tailLTFGate mergedTW tw2 top2) ≤ ltfMaxWeight top2 := by
  rw [ltfMaxWeight_le_iff]
  refine ⟨fun wire => ?_, ltf_threshold_natAbs_le_maxWeight top2⟩
  unfold tailLTFGate; dsimp only
  split_ifs with h
  · simp
  · exact ltf_weight_natAbs_le_maxWeight top2 ⟨wire.val - mergedTW, by omega⟩

/-- Helper combining a depth-`d` `LayeredRealTC n d tw` with a depth-2 `IntThreshCircuit tw 1`
on top, given a depth-`d` polynomial top-down collapse hypothesis `ih`. -/
private theorem composeDepth2OnLayeredRealTC {n d tw A e : Nat}
    (ih : ∀ (B : LayeredRealTC n d tw) (top : LTFGate tw),
      ∃ C : IntThreshCircuit n d,
        (∀ x : BoolVec n, C.eval x = top.eval (B.evalWires x)) ∧
        C.size ≤ A * (n + tw + ltfMaxWeight top + 2) ^ e ∧
        C.maxWeight ≤ A * (n + tw + ltfMaxWeight top + 2) ^ e)
    (B : LayeredRealTC n d tw) (C2 : IntThreshCircuit tw 1) :
    ∃ C : IntThreshCircuit n (d + 1),
      (∀ x : BoolVec n, C.eval x = C2.eval (B.evalWires x)) ∧
      C.size ≤ (tw + C2.size) * (A * (n + tw + max 1 C2.maxWeight + 2) ^ e) + 1 ∧
      C.maxWeight ≤ max (A * (n + tw + max 1 C2.maxWeight + 2) ^ e) C2.maxWeight := by
  classical
  rcases C2 with ⟨tw2, base2, top2⟩
  cases base2 with
  | addLayer prev2 w2 gates2 =>
    cases prev2 with
    | inputs =>
      let C2' : IntThreshCircuit tw 1 :=
        ⟨tw + w2, LayeredIntTC.addLayer LayeredIntTC.inputs w2 gates2, top2⟩
      let midGates : Fin (tw + w2) → LTFGate tw := fun j =>
        if h : j.val < tw then projLTFGate tw ⟨j.val, h⟩
        else gates2 ⟨j.val - tw, by omega⟩
      have hmid_eval : ∀ (v : BoolVec tw) (j : Fin (tw + w2)),
          (midGates j).eval v =
            (LayeredIntTC.addLayer LayeredIntTC.inputs w2 gates2).evalWires v j := by
        intro v j
        dsimp only [midGates, LayeredIntTC.evalWires, appendBoolVec]
        split_ifs with hj
        · exact projLTFGate_eval ⟨j.val, hj⟩ v
        · rfl
      have hmid_W : ∀ j : Fin (tw + w2), ltfMaxWeight (midGates j) ≤ max 1 C2'.maxWeight := by
        intro j
        dsimp only [midGates]
        split_ifs with hj
        · rw [projLTFGate_maxWeight]; exact Nat.le_max_left _ _
        · have h1 := Finset.le_sup (f := fun k => ltfMaxWeight (gates2 k))
            (Finset.mem_univ (⟨j.val - tw, by omega⟩ : Fin w2))
          have h2 : (LayeredIntTC.addLayer LayeredIntTC.inputs w2 gates2).maxWeight ≤ C2'.maxWeight :=
            Nat.le_max_left _ _
          simp only [LayeredIntTC.maxWeight, Nat.zero_max] at h2
          exact le_trans (le_trans h1 h2) (Nat.le_max_right _ _)
      let subC : Fin (tw + w2) → IntThreshCircuit n d :=
        fun j => Classical.choose (ih B (midGates j))
      have hsub_spec : ∀ j : Fin (tw + w2),
          (∀ x : BoolVec n, (subC j).eval x = (midGates j).eval (B.evalWires x)) ∧
          (subC j).size ≤ A * (n + tw + ltfMaxWeight (midGates j) + 2) ^ e ∧
          (subC j).maxWeight ≤ A * (n + tw + ltfMaxWeight (midGates j) + 2) ^ e :=
        fun j => Classical.choose_spec (ih B (midGates j))
      let mf := mergeFamilyLayeredIntTC n d (tw + w2)
        (fun j => (subC j).totalWires) (fun j => (subC j).base)
      let topLayer : Fin (tw + w2) → LTFGate mf.totalWires :=
        fun j => liftLTFGate (mf.emb j) (subC j).top
      let newBase : LayeredIntTC n (d + 1) (mf.totalWires + (tw + w2)) :=
        .addLayer mf.merged (tw + w2) topLayer
      let newTop : LTFGate (mf.totalWires + (tw + w2)) := tailLTFGate mf.totalWires (tw + w2) top2
      let C : IntThreshCircuit n (d + 1) := ⟨mf.totalWires + (tw + w2), newBase, newTop⟩
      have hsub_bound : ∀ j : Fin (tw + w2),
          A * (n + tw + ltfMaxWeight (midGates j) + 2) ^ e ≤
            A * (n + tw + max 1 C2'.maxWeight + 2) ^ e := by
        intro j
        exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by have := hmid_W j; omega) e)
      refine ⟨C, ?_, ?_, ?_⟩
      · intro x
        unfold IntThreshCircuit.eval
        dsimp only [C, newBase, newTop, LayeredIntTC.evalWires]
        rw [tailLTFGate_eval]
        have hvec : (fun j : Fin (tw + w2) => (topLayer j).eval (mf.merged.evalWires x)) =
            (LayeredIntTC.addLayer LayeredIntTC.inputs w2 gates2).evalWires (B.evalWires x) := by
          funext j
          dsimp only [topLayer]
          rw [liftLTFGate_eval (mf.emb j) (subC j).top ((subC j).base.evalWires x)
            (mf.merged.evalWires x) (mf.eval_eq j x)]
          change (subC j).eval x = _
          rw [(hsub_spec j).1 x, hmid_eval]
        rw [hvec]
        rfl
      · have hsz_eq : C.size = (∑ j : Fin (tw + w2), (subC j).size) + 1 := by
          simp only [C, IntThreshCircuit.size, newBase, LayeredIntTC.gateCount, mf.gateCount_eq]
          have hadd : (∑ j : Fin (tw + w2), ((subC j).base.gateCount + 1)) =
              (∑ j : Fin (tw + w2), (subC j).base.gateCount) + (tw + w2) := by
            rw [Finset.sum_add_distrib]; simp
          omega
        have hC2sz : C2'.size = w2 + 1 := by simp [C2', IntThreshCircuit.size, LayeredIntTC.gateCount]
        have hsum_le : (∑ j : Fin (tw + w2), (subC j).size) ≤
            (tw + w2) * (A * (n + tw + max 1 C2'.maxWeight + 2) ^ e) := by
          calc ∑ j : Fin (tw + w2), (subC j).size
              ≤ ∑ _j : Fin (tw + w2), (A * (n + tw + max 1 C2'.maxWeight + 2) ^ e) :=
                Finset.sum_le_sum fun j _ => le_trans (hsub_spec j).2.1 (hsub_bound j)
            _ = (tw + w2) * (A * (n + tw + max 1 C2'.maxWeight + 2) ^ e) := by simp
        rw [hsz_eq]
        have htw2 : tw + w2 ≤ tw + C2'.size := by omega
        exact Nat.add_le_add_right (le_trans hsum_le (Nat.mul_le_mul_right _ htw2)) 1
      · unfold IntThreshCircuit.maxWeight
        dsimp only [C, newBase, newTop, LayeredIntTC.maxWeight]
        apply max_le
        · apply max_le
          · refine le_trans mf.maxWeight_le (Finset.sup_le fun j _ => ?_)
            have h1 : (subC j).base.maxWeight ≤ (subC j).maxWeight := Nat.le_max_left _ _
            exact le_trans (le_trans h1 (le_trans (hsub_spec j).2.2 (hsub_bound j)))
              (Nat.le_max_left _ _)
          · refine Finset.sup_le fun j _ => ?_
            dsimp only [topLayer]
            have h1 := liftLTFGate_maxWeight_le (mf.emb_inj j) (subC j).top
            have h2 : ltfMaxWeight (subC j).top ≤ (subC j).maxWeight := Nat.le_max_right _ _
            exact le_trans (le_trans h1 (le_trans h2 (le_trans (hsub_spec j).2.2 (hsub_bound j))))
              (Nat.le_max_left _ _)
        · refine le_trans (tailLTFGate_maxWeight_le mf.totalWires (tw + w2) top2) ?_
          have htop : ltfMaxWeight top2 ≤ C2'.maxWeight := Nat.le_max_right _ _
          exact le_trans htop (Nat.le_max_right _ _)

/-- **Top-Down Collapse Induction (`ghr_top_down_collapse_poly`):**
for every constant depth `d`, there exist polynomial parameters `(A, e)` such that any integer
threshold gate `top : LTFGate tw` fed by a depth-`d` arbitrary-real-weight `LayeredRealTC n d tw`
DAG is computed identically by an exact-depth `IntThreshCircuit n d` whose size and maximum weight
are both bounded by `A * (n + tw + ltfMaxWeight top + 2) ^ e`. -/
theorem ghr_top_down_collapse_poly (d : Nat) :
    ∃ (A e : Nat), 1 ≤ A ∧
      ∀ (n tw : Nat) (B : LayeredRealTC n d tw) (top : LTFGate tw),
        ∃ C : IntThreshCircuit n d,
          (∀ x : BoolVec n, C.eval x = top.eval (B.evalWires x)) ∧
          C.size ≤ A * (n + tw + ltfMaxWeight top + 2) ^ e ∧
          C.maxWeight ≤ A * (n + tw + ltfMaxWeight top + 2) ^ e := by
  induction d with
  | zero =>
    refine ⟨1, 1, le_refl 1, fun n tw B top => ?_⟩
    cases B with
    | inputs =>
      refine ⟨⟨n, .inputs, top⟩, fun _ => rfl, ?_, ?_⟩
      · simp only [IntThreshCircuit.size, LayeredIntTC.gateCount, zero_add, Nat.one_mul, Nat.pow_one]
        omega
      · simp only [IntThreshCircuit.maxWeight, LayeredIntTC.maxWeight, Nat.zero_max, Nat.one_mul,
          Nat.pow_one]
        omega
  | succ d ih =>
    rcases ih with ⟨A, e, hA1, hIH⟩
    let A' : Nat := 2 * A * 1000001 ^ (e + 1)
    let e' : Nat := 16 * e + 16
    have hA'1 : 1 ≤ A' := by
      dsimp only [A']
      exact Nat.mul_pos (Nat.mul_pos (by decide) hA1) (Nat.pow_pos (by decide))
    refine ⟨A', e', hA'1, fun n tw B top => ?_⟩
    cases B with
    | addLayer prev w gates =>
      rename_i twPrev
      set M : Nat := n + (twPrev + w) + ltfMaxWeight top + 2 with hMdef
      have hM2 : 2 ≤ M := by omega
      have hMpos : 1 ≤ M := by omega
      have hM16 : 1 ≤ M ^ 16 := Nat.one_le_pow _ _ hMpos
      let allGates : Fin (twPrev + w) → RealLTF twPrev := fun i =>
        if h : i.val < twPrev then projRealLTF twPrev ⟨i.val, h⟩
        else gates ⟨i.val - twPrev, by omega⟩
      have hall_eval : ∀ (v : BoolVec twPrev),
          (fun i : Fin (twPrev + w) => (allGates i).eval v) =
            appendBoolVec v (fun j => (gates j).eval v) := by
        intro v
        funext i
        dsimp only [allGates, appendBoolVec]
        split_ifs with hi
        · exact projRealLTF_eval ⟨i.val, hi⟩ v
        · rfl
      obtain ⟨C2, hC2ev, hC2sz, hC2W⟩ := ghr_theorem4_circuit top allGates
      have hC2sz_M : C2.size ≤ 1000000 * M ^ 16 := by
        have h1 := le_trans hC2sz (ghrCollapseSizeBound_le twPrev (twPrev + w) (ltfMaxWeight top))
        have ha : (twPrev + w + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hb : ltfMaxWeight top + 1 ≤ M := by omega
        have hc : (twPrev + 2) ^ 9 ≤ M ^ 9 := Nat.pow_le_pow_left (by omega) 9
        have hd : M ^ 12 ≤ M ^ 16 := Nat.pow_le_pow_right hMpos (by decide)
        have hpow12 : 2000 * M ^ 2 * M * M ^ 9 = 2000 * M ^ 12 := by
          have : ∀ m : Nat, 2000 * m ^ 2 * m * m ^ 9 = 2000 * m ^ 12 := fun m => by ring
          exact this M
        calc C2.size
            ≤ 2000 * (twPrev + w + 1) ^ 2 * (ltfMaxWeight top + 1) * (twPrev + 2) ^ 9 := h1
          _ ≤ 2000 * M ^ 2 * M * M ^ 9 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2000 ha) hb) hc
          _ = 2000 * M ^ 12 := hpow12
          _ ≤ 1000000 * M ^ 16 := Nat.mul_le_mul (by decide) hd
      have hC2W_M : C2.maxWeight ≤ 1000000 * M ^ 16 := by
        have h1 := le_trans hC2W (ghrCollapseWeightBound_le twPrev (twPrev + w) (ltfMaxWeight top))
        have ha : (twPrev + w + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hb : (ltfMaxWeight top + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hc : (twPrev + 2) ^ 12 ≤ M ^ 12 := Nat.pow_le_pow_left (by omega) 12
        have hpow16 : 1000000 * M ^ 2 * M ^ 2 * M ^ 12 = 1000000 * M ^ 16 := by
          have : ∀ m : Nat, 1000000 * m ^ 2 * m ^ 2 * m ^ 12 = 1000000 * m ^ 16 := fun m => by ring
          exact this M
        calc C2.maxWeight
            ≤ 1000000 * (twPrev + w + 1) ^ 2 * (ltfMaxWeight top + 1) ^ 2 * (twPrev + 2) ^ 12 := h1
          _ ≤ 1000000 * M ^ 2 * M ^ 2 * M ^ 12 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1000000 ha) hb) hc
          _ = 1000000 * M ^ 16 := hpow16
      obtain ⟨C, hCev, hCsz, hCW⟩ :=
        composeDepth2OnLayeredRealTC (hIH n twPrev) prev C2
      have hMle16 : M ≤ M ^ 16 := by
        calc M = M ^ 1 := (Nat.pow_one M).symm
          _ ≤ M ^ 16 := Nat.pow_le_pow_right hMpos (by decide)
      have hmaxW : max 1 C2.maxWeight ≤ 1000000 * M ^ 16 := by
        exact max_le (by omega) hC2W_M
      have hbase_le : n + twPrev + max 1 C2.maxWeight + 2 ≤ 1000001 * M ^ 16 := by
        have h1 : n + twPrev + 2 ≤ M := by omega
        omega
      have hpow_le : (n + twPrev + max 1 C2.maxWeight + 2) ^ e ≤
          1000001 ^ e * M ^ (16 * e) := by
        calc (n + twPrev + max 1 C2.maxWeight + 2) ^ e
            ≤ (1000001 * M ^ 16) ^ e := Nat.pow_le_pow_left hbase_le e
          _ = 1000001 ^ e * (M ^ 16) ^ e := Nat.mul_pow _ _ _
          _ = 1000001 ^ e * M ^ (16 * e) := by rw [← Nat.pow_mul]
      have htwC2 : twPrev + C2.size ≤ 1000001 * M ^ 16 := by
        have h1 : twPrev ≤ M := by omega
        omega
      have hterm_pos : 1 ≤ A * 1000001 ^ (e + 1) * M ^ e' :=
        Nat.mul_pos (Nat.mul_pos hA1 (Nat.pow_pos (by decide))) (Nat.pow_pos hMpos)
      have hprod_le :
          (twPrev + C2.size) * (A * (n + twPrev + max 1 C2.maxWeight + 2) ^ e) ≤
            A * 1000001 ^ (e + 1) * M ^ e' := by
        have h1 := Nat.mul_le_mul htwC2 (Nat.mul_le_mul_left A hpow_le)
        have hEq :
            (1000001 * M ^ 16) * (A * (1000001 ^ e * M ^ (16 * e))) =
              A * 1000001 ^ (e + 1) * M ^ e' := by
          dsimp only [e']
          rw [Nat.pow_succ 1000001 e, Nat.pow_add M (16 * e) 16]
          have hmul : ∀ (K a b c d : Nat), (K * a) * (b * (c * d)) = b * (c * K) * (d * a) :=
            fun _ _ _ _ _ => by ring
          exact hmul 1000001 (M ^ 16) A (1000001 ^ e) (M ^ (16 * e))
        exact le_trans h1 (le_of_eq hEq)
      refine ⟨C, ?_, ?_, ?_⟩
      · intro x
        rw [hCev x, hC2ev (prev.evalWires x), hall_eval (prev.evalWires x)]
        rfl
      · have hdouble :
            A * 1000001 ^ (e + 1) * M ^ e' + A * 1000001 ^ (e + 1) * M ^ e' = A' * M ^ e' := by
          have hd : ∀ (a b c : Nat), a * b * c + a * b * c = (2 * a * b) * c := fun _ _ _ => by ring
          exact hd A (1000001 ^ (e + 1)) (M ^ e')
        calc C.size
            ≤ (twPrev + C2.size) * (A * (n + twPrev + max 1 C2.maxWeight + 2) ^ e) + 1 := hCsz
          _ ≤ A * 1000001 ^ (e + 1) * M ^ e' + A * 1000001 ^ (e + 1) * M ^ e' :=
              Nat.add_le_add hprod_le hterm_pos
          _ = A' * M ^ e' := hdouble
      · refine le_trans hCW (max_le ?_ ?_)
        · have h1 : A * (n + twPrev + max 1 C2.maxWeight + 2) ^ e ≤
              A * 1000001 ^ (e + 1) * M ^ e' := by
            have hpow1 : 1000001 ^ e ≤ 1000001 ^ (e + 1) :=
              Nat.pow_le_pow_right (by decide) (Nat.le_succ e)
            have hpowM : M ^ (16 * e) ≤ M ^ e' :=
              Nat.pow_le_pow_right hMpos (by dsimp only [e']; omega)
            calc A * (n + twPrev + max 1 C2.maxWeight + 2) ^ e
                ≤ A * (1000001 ^ e * M ^ (16 * e)) := Nat.mul_le_mul_left A hpow_le
              _ = A * 1000001 ^ e * M ^ (16 * e) := by ring
              _ ≤ A * 1000001 ^ (e + 1) * M ^ e' :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left A hpow1) hpowM
          calc A * (n + twPrev + max 1 C2.maxWeight + 2) ^ e
              ≤ A * 1000001 ^ (e + 1) * M ^ e' := h1
            _ ≤ A' * M ^ e' := by
                have hA'ge : A * 1000001 ^ (e + 1) ≤ A' := by
                  have h12 : ∀ a b : Nat, a * b ≤ 2 * a * b := fun a b => by
                    calc a * b = 1 * (a * b) := (Nat.one_mul _).symm
                      _ ≤ 2 * (a * b) := Nat.mul_le_mul_right _ (by decide)
                      _ = 2 * a * b := by ring
                  exact h12 A (1000001 ^ (e + 1))
                exact Nat.mul_le_mul_right _ hA'ge
        · have h1 : 1000000 ≤ A' := by
            have hp : 1000001 ≤ 1000001 ^ (e + 1) := by
              calc 1000001 = 1000001 ^ 1 := (Nat.pow_one _).symm
                _ ≤ 1000001 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 * 1 * 1000001 ≤ 2 * A * 1000001 ^ (e + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA1) hp
            exact le_trans (by decide : 1000000 ≤ 2 * 1 * 1000001) h2
          have h2 : M ^ 16 ≤ M ^ e' := Nat.pow_le_pow_right hMpos (by dsimp only [e']; omega)
          exact le_trans hC2W_M (Nat.mul_le_mul h1 h2)

/-- **GHR Main Circuit Collapse (`ghr_realThreshCircuit_collapse`):**
for every constant depth `d`, there exist polynomial parameters `(A, e)` such that every
depth-`(d + 1)` real-weighted threshold circuit `C : RealThreshCircuit n d` collapses to a
depth-`(d + 2)` integer-weighted threshold circuit `C' : IntThreshCircuit n (d + 1)` computing the
exact same Boolean function with `C'.size ≤ A * (n + C.size + 2) ^ e` and
`C'.maxWeight ≤ A * (n + C.size + 2) ^ e`. -/
theorem ghr_realThreshCircuit_collapse (d : Nat) :
    ∃ (A e : Nat), 1 ≤ A ∧
      ∀ (n : Nat) (C : RealThreshCircuit n d),
        ∃ C' : IntThreshCircuit n (d + 1),
          (∀ x : BoolVec n, C'.eval x = C.eval x) ∧
          C'.size ≤ A * (n + C.size + 2) ^ e ∧
          C'.maxWeight ≤ A * (n + C.size + 2) ^ e := by
  obtain ⟨A, e, hA1, hIH⟩ := ghr_top_down_collapse_poly d
  let K0 : Nat := 16000003
  let A' : Nat := 2 * A * K0 ^ (e + 1)
  let e' : Nat := 12 * e + 12
  have hA'1 : 1 ≤ A' :=
    Nat.mul_pos (Nat.mul_pos (by decide) hA1) (Nat.pow_pos (by decide))
  refine ⟨A', e', hA'1, fun n C => ?_⟩
  set M : Nat := n + C.size + 2 with hMdef
  have hMpos : 1 ≤ M := by omega
  have htw_eq : C.totalWires = n + C.base.gateCount := C.base.totalWires_eq
  have hsz_eq : C.size = C.base.gateCount + 1 := rfl
  have htw_le : C.totalWires + 2 ≤ M := by omega
  obtain ⟨C2, hC2ev, hC2sz, hC2W⟩ := ghr_theorem3_circuit C.top
  have hC2sz_M : C2.size ≤ 16000000 * M ^ 12 := by
    have h1 := le_trans hC2sz (ghrCollapseSizeBound_le C.totalWires 1 1)
    have h2 : (C.totalWires + 2) ^ 9 ≤ M ^ 9 := Nat.pow_le_pow_left htw_le 9
    have h3 : M ^ 9 ≤ M ^ 12 := Nat.pow_le_pow_right hMpos (by decide)
    calc C2.size
        ≤ 2000 * (1 + 1) ^ 2 * (1 + 1) * (C.totalWires + 2) ^ 9 := h1
      _ = 16000 * (C.totalWires + 2) ^ 9 := by ring
      _ ≤ 16000000 * M ^ 12 := Nat.mul_le_mul (by decide) (le_trans h2 h3)
  have hC2W_M : C2.maxWeight ≤ 16000000 * M ^ 12 := by
    have h1 := le_trans hC2W (ghrCollapseWeightBound_le C.totalWires 1 1)
    have h2 : (C.totalWires + 2) ^ 12 ≤ M ^ 12 := Nat.pow_le_pow_left htw_le 12
    calc C2.maxWeight
        ≤ 1000000 * (1 + 1) ^ 2 * (1 + 1) ^ 2 * (C.totalWires + 2) ^ 12 := h1
      _ = 16000000 * (C.totalWires + 2) ^ 12 := by ring
      _ ≤ 16000000 * M ^ 12 := Nat.mul_le_mul_left 16000000 h2
  obtain ⟨C', hC'ev, hC'sz, hC'W⟩ :=
    composeDepth2OnLayeredRealTC (hIH n C.totalWires) C.base C2
  have hMle12 : M ≤ M ^ 12 := by
    calc M = M ^ 1 := (Nat.pow_one M).symm
      _ ≤ M ^ 12 := Nat.pow_le_pow_right hMpos (by decide)
  have hM12pos : 1 ≤ M ^ 12 := Nat.one_le_pow _ _ hMpos
  have hmaxW : max 1 C2.maxWeight ≤ 16000000 * M ^ 12 := max_le (by omega) hC2W_M
  have hbase_le : n + C.totalWires + max 1 C2.maxWeight + 2 ≤ K0 * M ^ 12 := by
    have hntw : n + C.totalWires + 2 ≤ 2 * M := by omega
    dsimp only [K0]
    omega
  have hpow_le : (n + C.totalWires + max 1 C2.maxWeight + 2) ^ e ≤ K0 ^ e * M ^ (12 * e) := by
    calc (n + C.totalWires + max 1 C2.maxWeight + 2) ^ e
        ≤ (K0 * M ^ 12) ^ e := Nat.pow_le_pow_left hbase_le e
      _ = K0 ^ e * (M ^ 12) ^ e := Nat.mul_pow _ _ _
      _ = K0 ^ e * M ^ (12 * e) := by rw [← Nat.pow_mul]
  have htwC2 : C.totalWires + C2.size ≤ K0 * M ^ 12 := by
    dsimp only [K0]
    omega
  have hterm_pos : 1 ≤ A * K0 ^ (e + 1) * M ^ e' :=
    Nat.mul_pos (Nat.mul_pos hA1 (Nat.pow_pos (by decide))) (Nat.pow_pos hMpos)
  have hprod_le :
      (C.totalWires + C2.size) * (A * (n + C.totalWires + max 1 C2.maxWeight + 2) ^ e) ≤
        A * K0 ^ (e + 1) * M ^ e' := by
    have h1 := Nat.mul_le_mul htwC2 (Nat.mul_le_mul_left A hpow_le)
    have hEq : (K0 * M ^ 12) * (A * (K0 ^ e * M ^ (12 * e))) = A * K0 ^ (e + 1) * M ^ e' := by
      dsimp only [e']
      rw [Nat.pow_succ, Nat.pow_add]
      ring
    exact hEq ▸ h1
  refine ⟨C', ?_, ?_, ?_⟩
  · intro x
    rw [hC'ev x, hC2ev (C.base.evalWires x)]
    rfl
  · calc C'.size
        ≤ (C.totalWires + C2.size) * (A * (n + C.totalWires + max 1 C2.maxWeight + 2) ^ e) + 1 :=
            hC'sz
      _ ≤ A * K0 ^ (e + 1) * M ^ e' + A * K0 ^ (e + 1) * M ^ e' :=
            Nat.add_le_add hprod_le hterm_pos
      _ = A' * M ^ e' := by dsimp only [A']; ring
  · refine le_trans hC'W (max_le ?_ ?_)
    · have h1 : A * (n + C.totalWires + max 1 C2.maxWeight + 2) ^ e ≤
          A * K0 ^ (e + 1) * M ^ e' := by
        have hp1 : K0 ^ e ≤ K0 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ e)
        have hpM : M ^ (12 * e) ≤ M ^ e' := Nat.pow_le_pow_right hMpos (by dsimp only [e']; omega)
        calc A * (n + C.totalWires + max 1 C2.maxWeight + 2) ^ e
            ≤ A * (K0 ^ e * M ^ (12 * e)) := Nat.mul_le_mul_left A hpow_le
          _ = A * K0 ^ e * M ^ (12 * e) := by ring
          _ ≤ A * K0 ^ (e + 1) * M ^ e' := Nat.mul_le_mul (Nat.mul_le_mul_left A hp1) hpM
      calc A * (n + C.totalWires + max 1 C2.maxWeight + 2) ^ e
          ≤ A * K0 ^ (e + 1) * M ^ e' := h1
        _ ≤ A' * M ^ e' := by
            have : A * K0 ^ (e + 1) ≤ A' := by
              dsimp only [A']
              calc A * K0 ^ (e + 1) = 1 * (A * K0 ^ (e + 1)) := (Nat.one_mul _).symm
                _ ≤ 2 * (A * K0 ^ (e + 1)) := Nat.mul_le_mul_right _ (by decide)
                _ = 2 * A * K0 ^ (e + 1) := by ring
            exact Nat.mul_le_mul_right _ this
    · have h1 : 16000000 ≤ A' := by
        have hp : K0 ≤ K0 ^ (e + 1) := by
          calc K0 = K0 ^ 1 := (Nat.pow_one _).symm
            _ ≤ K0 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 * 1 * K0 ≤ 2 * A * K0 ^ (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA1) hp
        change 16000000 ≤ 2 * A * K0 ^ (e + 1)
        have h3 : 16000000 ≤ 2 * 1 * K0 := by decide
        exact le_trans h3 h2
      have h2 : M ^ 12 ≤ M ^ e' := Nat.pow_le_pow_right hMpos (by dsimp only [e']; omega)
      exact le_trans hC2W_M (Nat.mul_le_mul h1 h2)

/-- **GHR Main Theorem (Goldmann–Håstad–Razborov 1992, Theorem 1: `LT_{d+1} ⊆ \widehat{LT}_{d+2}`):**
for every constant depth `d : Nat`, every language computable by polynomial-size depth-`(d + 1)`
arbitrary-real-weight threshold circuits (`InLTd d`) is computable by polynomial-size,
polynomial-weight depth-`(d + 2)` integer threshold circuits (`InHatLTd (d + 1)`) and by
polynomial-size depth-`(d + 2)` pure unweighted majority circuits (`InUnweightedMajDepth (d + 1)`). -/
theorem lt_d_subset_hat_lt_d_succ {d : Nat} {L : Word → Bool} (h : InLTd d L) :
    InHatLTd (d + 1) L ∧ InUnweightedMajDepth (d + 1) L := by
  obtain ⟨B, k, hC⟩ := h
  obtain ⟨A, e, _, hcol⟩ := ghr_realThreshCircuit_collapse d
  have hhat : InHatLTd (d + 1) L := by
    refine ⟨A * (B + 2) ^ e, (k + 1) * e, fun n => ?_⟩
    obtain ⟨C, hCsz, hCev⟩ := hC n
    obtain ⟨C', hC'ev, hC'sz, hC'W⟩ := hcol n C
    have hM : n + C.size + 2 ≤ (B + 2) * (n + 2) ^ (k + 1) := by
      have hpow1 : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
      have hlin : n + 2 ≤ (n + 2) ^ (k + 1) := by
        calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hB : B * (n + 2) ^ k ≤ B * (n + 2) ^ (k + 1) := Nat.mul_le_mul_left B hpow1
      calc n + C.size + 2
          = (n + 2) + C.size := by omega
        _ ≤ (n + 2) ^ (k + 1) + B * (n + 2) ^ (k + 1) := Nat.add_le_add hlin (le_trans hCsz hB)
        _ = (B + 1) * (n + 2) ^ (k + 1) := by ring
        _ ≤ (B + 2) * (n + 2) ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
    have hpow : (n + C.size + 2) ^ e ≤ (B + 2) ^ e * (n + 2) ^ ((k + 1) * e) := by
      calc (n + C.size + 2) ^ e
          ≤ ((B + 2) * (n + 2) ^ (k + 1)) ^ e := Nat.pow_le_pow_left hM e
        _ = (B + 2) ^ e * ((n + 2) ^ (k + 1)) ^ e := Nat.mul_pow _ _ _
        _ = (B + 2) ^ e * (n + 2) ^ ((k + 1) * e) := by rw [← Nat.pow_mul]
    have hbound : A * (n + C.size + 2) ^ e ≤ A * (B + 2) ^ e * (n + 2) ^ ((k + 1) * e) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left A hpow
    exact ⟨C', le_trans hC'sz hbound, le_trans hC'W hbound,
      fun x hx => by rw [hC'ev, hCev x hx]⟩
  exact ⟨hhat, inHatLTd_implies_inUnweightedMajDepth hhat⟩

/-! ## Section 3: Fixed-Depth Majority Equivalence and Exact `TC^0` Weight-Invariance -/

/-- Compile a `LayeredMajTC n d tw` into an exact-depth `LayeredIntTC n d tw` by replacing each
unweighted majority gate `u` with `u.toLTFGate`. -/
def layeredMajToInt {n d tw : Nat} : LayeredMajTC n d tw → LayeredIntTC n d tw
  | .inputs => .inputs
  | .addLayer prev w gates => .addLayer (layeredMajToInt prev) w (fun j => (gates j).toLTFGate)

/-- Gate count preservation of `layeredMajToInt`. -/
theorem layeredMajToInt_gateCount {n d tw : Nat} (C : LayeredMajTC n d tw) :
    (layeredMajToInt C).gateCount = C.gateCount := by
  induction C with
  | inputs => rfl
  | addLayer prev w _ ih =>
    simp [layeredMajToInt, LayeredIntTC.gateCount, LayeredMajTC.gateCount, ih]

/-- Wire evaluation preservation of `layeredMajToInt`. -/
theorem layeredMajToInt_evalWires {n d tw : Nat} (C : LayeredMajTC n d tw) (x : BoolVec n) :
    (layeredMajToInt C).evalWires x = C.evalWires x := by
  induction C with
  | inputs => rfl
  | addLayer prev w gates ih =>
    funext i
    simp only [layeredMajToInt, LayeredIntTC.evalWires, LayeredMajTC.evalWires, appendBoolVec]
    split_ifs with hi
    · exact congrFun ih ⟨i.val, hi⟩
    · rw [ih, unweightedMaj_to_ltfGate]

/-- Maximum weight bound for `layeredMajToInt`: bounded by `C.wireCount + 1`. -/
theorem layeredMajToInt_maxWeight_le {n d tw : Nat} (C : LayeredMajTC n d tw) :
    (layeredMajToInt C).maxWeight ≤ C.wireCount + 1 := by
  induction C with
  | inputs => simp [layeredMajToInt, LayeredIntTC.maxWeight, LayeredMajTC.wireCount]
  | addLayer prev w gates ih =>
    simp only [layeredMajToInt, LayeredIntTC.maxWeight, LayeredMajTC.wireCount]
    apply max_le
    · omega
    · refine Finset.sup_le fun j _ => ?_
      have h1 := (unweightedMaj_to_ltfGate_weights (gates j)).2
      have h2 := Finset.single_le_sum (f := fun k => (gates k).wires.length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega

/-- Compile an `UnweightedMajCircuit n d` into an exact-depth `IntThreshCircuit n d`. -/
def unweightedMajCircuitToInt {n d : Nat} (C : UnweightedMajCircuit n d) :
    IntThreshCircuit n d where
  totalWires := C.totalWires
  base := layeredMajToInt C.base
  top := C.top.toLTFGate

/-- Exact semantic preservation of `unweightedMajCircuitToInt`. -/
theorem unweightedMajCircuitToInt_eval {n d : Nat} (C : UnweightedMajCircuit n d)
    (x : BoolVec n) : (unweightedMajCircuitToInt C).eval x = C.eval x := by
  unfold IntThreshCircuit.eval unweightedMajCircuitToInt UnweightedMajCircuit.eval
  dsimp only
  rw [layeredMajToInt_evalWires, unweightedMaj_to_ltfGate]

/-- Size and weight bounds for `unweightedMajCircuitToInt`. -/
theorem unweightedMajCircuitToInt_bounds {n d : Nat} (C : UnweightedMajCircuit n d) :
    (unweightedMajCircuitToInt C).size = C.size ∧
      (unweightedMajCircuitToInt C).maxWeight ≤ C.wireCount + 1 := by
  refine ⟨by simp [IntThreshCircuit.size, unweightedMajCircuitToInt, UnweightedMajCircuit.size,
      layeredMajToInt_gateCount], ?_⟩
  unfold IntThreshCircuit.maxWeight unweightedMajCircuitToInt UnweightedMajCircuit.wireCount
  dsimp only
  apply max_le
  · have := layeredMajToInt_maxWeight_le C.base; omega
  · have := (unweightedMaj_to_ltfGate_weights C.top).2; omega

/-- **Exact Fixed-Depth Equivalence (`\widehat{LT}_{d+1} = \mathrm{MAJ}_{d+1}`):**
for every constant depth `d : Nat`, polynomial-weight integer threshold circuits of depth `d + 1`
compute the exact same languages as polynomial-size unweighted majority circuits of depth `d + 1`. -/
theorem inHatLTd_iff_inUnweightedMajDepth (d : Nat) (L : Word → Bool) :
    InHatLTd d L ↔ InUnweightedMajDepth d L := by
  constructor
  · exact inHatLTd_implies_inUnweightedMajDepth
  · rintro ⟨A, k, h⟩
    refine ⟨A + 1, k, fun n => ?_⟩
    obtain ⟨C, hsz, hwire, hev⟩ := h n
    have hpow : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    refine ⟨unweightedMajCircuitToInt C, ?_, ?_,
      fun x hx => by rw [unweightedMajCircuitToInt_eval, hev x hx]⟩
    · rw [(unweightedMajCircuitToInt_bounds C).1]
      exact le_trans hsz (Nat.mul_le_mul_right _ (Nat.le_succ A))
    · have h1 := (unweightedMajCircuitToInt_bounds C).2
      calc (unweightedMajCircuitToInt C).maxWeight ≤ C.wireCount + 1 := h1
        _ ≤ A * (n + 2) ^ k + (n + 2) ^ k := Nat.add_le_add hwire hpow
        _ = (A + 1) * (n + 2) ^ k := by ring

/-- Constant-depth real-weighted threshold class `LT = ⋃_d LT_{d+1}`. -/
def InRealTC0 (L : Word → Bool) : Prop :=
  ∃ d : Nat, InLTd d L

/-- Constant-depth polynomial-weight integer threshold class `\widehat{LT} = ⋃_d \widehat{LT}_{d+1}`. -/
def InHatTC0 (L : Word → Bool) : Prop :=
  ∃ d : Nat, InHatLTd d L

/-- Constant-depth pure unweighted majority circuit class `⋃_d \mathrm{MAJ}_{d+1}`. -/
def InUnweightedMajTC0 (L : Word → Bool) : Prop :=
  ∃ d : Nat, InUnweightedMajDepth d L

/-- Equivalence `InRealTC0 L ↔ InHatTC0 L` directly from GHR Theorem 1. -/
theorem inRealTC0_iff_inHatTC0 (L : Word → Bool) :
    InRealTC0 L ↔ InHatTC0 L := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d + 1, (lt_d_subset_hat_lt_d_succ hd).1⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, inHatLTd_subset_inLTd hd⟩

/-- Equivalence `InHatTC0 L ↔ InUnweightedMajTC0 L`. -/
theorem inHatTC0_iff_inUnweightedMajTC0 (L : Word → Bool) :
    InHatTC0 L ↔ InUnweightedMajTC0 L := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, (inHatLTd_iff_inUnweightedMajDepth d L).mp hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, (inHatLTd_iff_inUnweightedMajDepth d L).mpr hd⟩

/-! ### Compiling `IntThreshCircuit` to `TC0Circuit` (`InHatTC0 → InTC0`) -/

/-- Translate an `LTFGate tw` into a `TC0GateOp.ltf` reading wires `0, …, tw - 1`. -/
def ltfToTC0Op {tw : Nat} (g : LTFGate tw) : TC0GateOp :=
  .ltf (List.range tw) ((List.finRange tw).map g.weights) g.threshold

/-- Compile a `LayeredIntTC n d tw` into a topologically ordered list of `tw` `TC0GateOp` gates
whose first `n` entries are the input gates `.input 0, …, .input (n - 1)`. -/
def layeredIntToTC0Ops {n d tw : Nat} : LayeredIntTC n d tw → List TC0GateOp
  | .inputs => (List.range n).map TC0GateOp.input
  | .addLayer prev w gates =>
      layeredIntToTC0Ops prev ++ (List.finRange w).map (fun j => ltfToTC0Op (gates j))

private theorem layeredIntToTC0Ops_length {n d tw : Nat} (B : LayeredIntTC n d tw) :
    (layeredIntToTC0Ops B).length = tw := by
  induction B with
  | inputs => simp [layeredIntToTC0Ops]
  | addLayer prev w _ ih =>
    simp [layeredIntToTC0Ops, ih]

private theorem tc0EvalGates_append_eq (x : Word) (gs₁ gs₂ : List TC0GateOp) (prev : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ prev) :=
  List.foldl_append

private theorem tc0EvalGates_length (x : Word) (gs : List TC0GateOp) (prev : List Bool) :
    (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [tc0EvalGates]
  | cons g rest ih =>
    simp only [tc0EvalGates, List.foldl_cons]
    change (tc0EvalGates x rest (prev ++ [g.eval x prev])).length = _
    rw [ih]
    simp; omega

private theorem tc0EvalGates_prefix (x : Word) (gs : List TC0GateOp) (prev : List Bool)
    (i : Nat) (hi : i < prev.length) :
    OracleCircuit.lookup (tc0EvalGates x gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g rest ih =>
    simp only [tc0EvalGates, List.foldl_cons]
    change OracleCircuit.lookup (tc0EvalGates x rest (prev ++ [g.eval x prev])) i = _
    have hi' : i < (prev ++ [g.eval x prev]).length := by simp; omega
    rw [ih (prev ++ [g.eval x prev]) hi']
    unfold OracleCircuit.lookup
    rw [List.getElem?_append_left hi]

private theorem ltfToTC0Op_eval {tw : Nat} (g : LTFGate tw) (x : Word) (acc : List Bool)
    (prevVal : BoolVec tw)
    (hacc : ∀ i : Fin tw, OracleCircuit.lookup acc i.val = prevVal i) :
    (ltfToTC0Op g).eval x acc = g.eval prevVal := by
  simp only [ltfToTC0Op, TC0GateOp.eval, LTFGate.eval, ltfWireSum, LTFGate.weightedSum]
  congr 1
  have hzip : (List.range tw).zip ((List.finRange tw).map g.weights) =
      (List.finRange tw).map (fun i => (i.val, g.weights i)) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp
  rw [hzip]
  have hmap : ∀ (m : List (Fin tw)),
      intSum (m.map (fun i => (i.val, g.weights i)))
        (fun pr => if OracleCircuit.lookup acc pr.1 then pr.2 else 0) =
      intSum m (fun i => if prevVal i then g.weights i else 0) := by
    intro m
    induction m with
    | nil => rfl
    | cons a r ihm =>
      simp only [List.map_cons, intSum_cons, ihm, hacc a]
  rw [hmap]

private theorem tc0EvalGates_eval_map_ltf (x : Word) {tw w : Nat}
    (gates : Fin w → LTFGate tw) (prev : List Bool) (prevVal : BoolVec tw)
    (hlen : prev.length = tw)
    (hprev : ∀ i : Fin tw, OracleCircuit.lookup prev i.val = prevVal i) :
    tc0EvalGates x ((List.finRange w).map (fun j => ltfToTC0Op (gates j))) prev =
      prev ++ (List.finRange w).map (fun j => (gates j).eval prevVal) := by
  have hgen : ∀ (l : List (Fin w)) (acc : List Bool),
      tw ≤ acc.length →
      (∀ i : Fin tw, OracleCircuit.lookup acc i.val = prevVal i) →
      tc0EvalGates x (l.map (fun j => ltfToTC0Op (gates j))) acc =
        acc ++ l.map (fun j => (gates j).eval prevVal) := by
    intro l
    induction l with
    | nil =>
      intro acc _ _; simp [tc0EvalGates]
    | cons j rest ih =>
      intro acc hlenAcc hacc
      simp only [List.map_cons, tc0EvalGates, List.foldl_cons]
      change tc0EvalGates x (rest.map (fun j => ltfToTC0Op (gates j)))
        (acc ++ [(ltfToTC0Op (gates j)).eval x acc]) = _
      rw [ltfToTC0Op_eval (gates j) x acc prevVal hacc]
      have hlen' : tw ≤ (acc ++ [(gates j).eval prevVal]).length := by simp; omega
      have hacc' : ∀ i : Fin tw,
          OracleCircuit.lookup (acc ++ [(gates j).eval prevVal]) i.val = prevVal i := by
        intro i
        have hi : i.val < acc.length := lt_of_lt_of_le i.isLt hlenAcc
        unfold OracleCircuit.lookup
        rw [List.getElem?_append_left hi]
        exact hacc i
      rw [ih (acc ++ [(gates j).eval prevVal]) hlen' hacc']
      simp [List.append_assoc]
  exact hgen (List.finRange w) prev (le_of_eq hlen.symm) hprev

private theorem tc0EvalGates_layeredInt {n d tw : Nat} (B : LayeredIntTC n d tw) (x : Word) :
    tc0EvalGates x (layeredIntToTC0Ops B) [] =
      (List.finRange tw).map (B.evalWires (wordAssignment x)) := by
  induction B with
  | inputs =>
    have hgen : ∀ m : Nat,
        tc0EvalGates x ((List.range m).map TC0GateOp.input) [] =
          (List.finRange m).map (fun i => OracleCircuit.lookup x i.val) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0EvalGates_append_eq, ih]
        simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil, TC0GateOp.eval]
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton] at h1
          by_cases hlt : idx < m
          · rw [List.getElem_append_left (by simp [hlt])]
            simp
          · have heq : idx = m := by omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp
    exact hgen n
  | addLayer prev w gates ih =>
    rename_i d' tw'
    simp only [layeredIntToTC0Ops]
    rw [tc0EvalGates_append_eq, ih]
    have hlen : ((List.finRange tw').map (prev.evalWires (wordAssignment x))).length = tw' := by
      simp
    have hprev : ∀ i : Fin tw',
        OracleCircuit.lookup ((List.finRange tw').map (prev.evalWires (wordAssignment x))) i.val =
          prev.evalWires (wordAssignment x) i := by
      intro i
      unfold OracleCircuit.lookup
      have hlt : i.val < ((List.finRange tw').map (prev.evalWires (wordAssignment x))).length := by
        simp [i.isLt]
      rw [List.getElem?_eq_getElem hlt]
      simp
    rw [tc0EvalGates_eval_map_ltf x gates _ (prev.evalWires (wordAssignment x)) hlen hprev]
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.length_append, List.length_map, List.length_finRange] at h1
      by_cases hlt : idx < tw'
      · rw [List.getElem_append_left (by simp [hlt])]
        simp [LayeredIntTC.evalWires, appendBoolVec, hlt]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [LayeredIntTC.evalWires, appendBoolVec, hlt]

private theorem tc0Depths_append (gs₁ gs₂ : List TC0GateOp) :
    tc0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths gs₁) :=
  List.foldl_append

private theorem tc0Depths_length_aux (gs : List TC0GateOp) (init : List Nat) :
    (gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp; omega

private theorem tc0_foldl_max_le_iff (l : List Nat) (init B : Nat) :
    l.foldl max init ≤ B ↔ init ≤ B ∧ ∀ a ∈ l, a ≤ B := by
  induction l generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨le_trans (Nat.le_max_left _ _) h1, fun a ha => ?_⟩
      rcases ha with rfl | ha
      · exact le_trans (Nat.le_max_right _ _) h1
      · exact h2 a ha
    · rintro ⟨hi, hall⟩
      exact ⟨max_le hi (hall x (Or.inl rfl)), fun a ha => hall a (Or.inr ha)⟩

private theorem getD_le_of_forall_le (ds : List Nat) (B : Nat) (h : ∀ a ∈ ds, a ≤ B) (s : Nat) :
    ds.getD s 0 ≤ B := by
  unfold List.getD
  cases hs : ds[s]? with
  | none => exact Nat.zero_le B
  | some v =>
    exact h v (List.mem_of_getElem? hs)

private theorem tc0GateDepth_ltf_le (ds : List Nat) (srcs : List Nat) (ws : List Int) (th : Int)
    (B : Nat) (hds : ∀ a ∈ ds, a ≤ B) :
    tc0GateDepth ds (.ltf srcs ws th) ≤ B + 1 := by
  simp only [tc0GateDepth]
  have hfold : srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ B := by
    have hgen : ∀ (l : List Nat) (init : Nat), init ≤ B →
        l.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ B := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons s rest ih =>
        intro init hi
        simp only [List.foldl_cons]
        exact ih (max init (ds.getD s 0)) (max_le hi (getD_le_of_forall_le ds B hds s))
    exact hgen srcs 0 (Nat.zero_le B)
  omega

private theorem tc0Depths_layeredInt_le {n d tw : Nat} (B : LayeredIntTC n d tw) :
    ∀ a ∈ tc0Depths (layeredIntToTC0Ops B), a ≤ d := by
  induction B with
  | inputs =>
    have hgen : ∀ (l : List Nat) (init : List Nat),
        (∀ a ∈ init, a ≤ 0) →
        ∀ a ∈ (l.map TC0GateOp.input).foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init, a ≤ 0 := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons idx rest ih =>
        intro init hi
        simp only [List.map_cons, List.foldl_cons]
        refine ih (init ++ [tc0GateDepth init (.input idx)]) ?_
        intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hi a ha
        · simp [tc0GateDepth]
    exact hgen (List.range n) [] (by simp)
  | addLayer prev w gates ih =>
    rename_i d' tw'
    simp only [layeredIntToTC0Ops]
    rw [tc0Depths_append]
    have hgen : ∀ (l : List (Fin w)) (init : List Nat),
        (∀ a ∈ init, a ≤ d' + 1) →
        (∀ i : Fin tw', init.getD i.val 0 ≤ d') →
        tw' ≤ init.length →
        ∀ a ∈ (l.map (fun j => ltfToTC0Op (gates j))).foldl
            (fun ds g => ds ++ [tc0GateDepth ds g]) init, a ≤ d' + 1 := by
      intro l
      induction l with
      | nil => intro init hi _ _; exact hi
      | cons j rest ihr =>
        intro init hi hpref hlen
        simp only [List.map_cons, List.foldl_cons]
        have hd_j : tc0GateDepth init (ltfToTC0Op (gates j)) ≤ d' + 1 := by
          simp only [ltfToTC0Op, tc0GateDepth]
          have hfold : (List.range tw').foldl (fun acc s => max acc (init.getD s 0)) 0 ≤ d' := by
            have hf : ∀ (m : List Nat) (acc : Nat), acc ≤ d' → (∀ s ∈ m, s < tw') →
                m.foldl (fun acc s => max acc (init.getD s 0)) acc ≤ d' := by
              intro m
              induction m with
              | nil => intro acc hacc _; exact hacc
              | cons s rs ihm =>
                intro acc hacc hlt
                simp only [List.foldl_cons]
                have hs : s < tw' := hlt s (List.mem_cons_self ..)
                exact ihm (max acc (init.getD s 0)) (max_le hacc (hpref ⟨s, hs⟩))
                  (fun t ht => hlt t (List.mem_cons_of_mem _ ht))
            exact hf (List.range tw') 0 (Nat.zero_le d') (fun s hs => List.mem_range.mp hs)
          omega
        refine ihr (init ++ [tc0GateDepth init (ltfToTC0Op (gates j))]) ?_ ?_ (by simp; omega)
        · intro a ha
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact hi a ha
          · exact hd_j
        · intro i
          have hilt : i.val < init.length := lt_of_lt_of_le i.isLt hlen
          have hget : (init ++ [tc0GateDepth init (ltfToTC0Op (gates j))]).getD i.val 0 =
              init.getD i.val 0 := by
            unfold List.getD
            rw [List.getElem?_append_left hilt]
          rw [hget]
          exact hpref i
    have hlen : (tc0Depths (layeredIntToTC0Ops prev)).length = tw' := by
      unfold tc0Depths
      rw [tc0Depths_length_aux, layeredIntToTC0Ops_length]
      simp
    exact hgen (List.finRange w) (tc0Depths (layeredIntToTC0Ops prev))
      (fun a ha => le_trans (ih a ha) (Nat.le_succ d'))
      (fun i => getD_le_of_forall_le _ d' ih i.val)
      (le_of_eq hlen.symm)

private theorem layeredIntToTC0Ops_valid {n d tw : Nat} (B : LayeredIntTC n d tw) :
    ∀ (i : Nat) (hi : i < (layeredIntToTC0Ops B).length),
      ((layeredIntToTC0Ops B).get ⟨i, hi⟩).valid n i = true := by
  induction B with
  | inputs =>
    intro i hi
    have hi' : i < n := by
      simp [layeredIntToTC0Ops] at hi
      exact hi
    simp [layeredIntToTC0Ops, TC0GateOp.valid, hi']
  | addLayer prev w gates ih =>
    rename_i d' tw'
    intro i hi
    have hplen : (layeredIntToTC0Ops prev).length = tw' := layeredIntToTC0Ops_length prev
    by_cases hlt : i < tw'
    · have hi' : i < (layeredIntToTC0Ops prev).length := by omega
      have hget : (layeredIntToTC0Ops (LayeredIntTC.addLayer prev w gates)).get ⟨i, hi⟩ =
          (layeredIntToTC0Ops prev).get ⟨i, hi'⟩ := by
        simp only [layeredIntToTC0Ops, List.get_eq_getElem]
        exact List.getElem_append_left hi'
      rw [hget]
      exact ih i hi'
    · have hge : (layeredIntToTC0Ops prev).length ≤ i := by omega
      have hsubLt : i - tw' < ((List.finRange w).map (fun j => ltfToTC0Op (gates j))).length := by
        simp only [layeredIntToTC0Ops, List.length_append, hplen, List.length_map,
          List.length_finRange] at hi ⊢
        omega
      have hget : (layeredIntToTC0Ops (LayeredIntTC.addLayer prev w gates)).get ⟨i, hi⟩ =
          ((List.finRange w).map (fun j => ltfToTC0Op (gates j))).get ⟨i - tw', hsubLt⟩ := by
        simp only [layeredIntToTC0Ops, List.get_eq_getElem]
        rw [List.getElem_append_right hge]
        congr 1
        rw [hplen]
      rw [hget]
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, ltfToTC0Op,
        TC0GateOp.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_range,
        List.length_map, List.length_finRange, List.mem_range]
      refine ⟨trivial, fun s hs => by omega⟩

private theorem foldl_max_natAbs_le (ws : List Int) (init B : Nat)
    (hi : init ≤ B) (hws : ∀ w ∈ ws, w.natAbs ≤ B) :
    ws.foldl (fun m w => max m w.natAbs) init ≤ B := by
  induction ws generalizing init with
  | nil => exact hi
  | cons w rest ih =>
    simp only [List.foldl_cons]
    exact ih (max init w.natAbs) (max_le hi (hws w (List.mem_cons_self ..)))
      (fun u hu => hws u (List.mem_cons_of_mem _ hu))

private theorem maxAbsWeight_foldl_le (gs : List TC0GateOp) (init B : Nat)
    (hi : init ≤ B)
    (hgs : ∀ g ∈ gs, match g with
      | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ B
      | _ => True) :
    gs.foldl (fun acc g => match g with
      | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
      | _ => acc) init ≤ B := by
  induction gs generalizing init with
  | nil => exact hi
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hg := hgs g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, match g' with
        | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ B
        | _ => True := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    cases g with
    | const _ | input _ | neg _ | maj _ => exact ih init hi hrest
    | ltf srcs ws th =>
      exact ih (max init (ws.foldl (fun m w => max m w.natAbs) 0))
        (max_le hi (foldl_max_natAbs_le ws 0 B (Nat.zero_le B) hg)) hrest

private theorem layeredIntToTC0Ops_weights_le {n d tw : Nat} (B : LayeredIntTC n d tw) :
    ∀ g ∈ layeredIntToTC0Ops B, match g with
      | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ B.maxWeight
      | _ => True := by
  induction B with
  | inputs =>
    intro g hg
    simp only [layeredIntToTC0Ops, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩
    trivial
  | addLayer prev w gates ih =>
    intro g hg
    simp only [layeredIntToTC0Ops, List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨j, _, rfl⟩
    · have h1 := ih g hg
      cases g with
      | const _ | input _ | neg _ | maj _ => trivial
      | ltf srcs ws th =>
        intro u hu
        exact le_trans (h1 u hu) (Nat.le_max_left _ _)
    · dsimp only [ltfToTC0Op]
      intro u hu
      simp only [List.mem_map] at hu
      rcases hu with ⟨i, _, rfl⟩
      have h1 := ltf_weight_natAbs_le_maxWeight (gates j) i
      have h2 := Finset.le_sup (f := fun k => ltfMaxWeight (gates k)) (Finset.mem_univ j)
      exact le_trans (le_trans h1 h2) (Nat.le_max_right _ _)

/-- Compile an `IntThreshCircuit n d` into an exact-semantics `TC0Circuit` of depth `≤ d + 1`,
gate count `n + C.size`, and `maxAbsWeight ≤ C.maxWeight`. -/
def intThreshCircuitToTC0 {n d : Nat} (C : IntThreshCircuit n d) : TC0Circuit where
  varCount := n
  gates := layeredIntToTC0Ops C.base ++ [ltfToTC0Op C.top]
  output := C.totalWires

/-- Properties of `intThreshCircuitToTC0`: well-formedness, depth, size, weight, and exact
evaluation. -/
theorem intThreshCircuitToTC0_spec {n d : Nat} (C : IntThreshCircuit n d) :
    (intThreshCircuitToTC0 C).WellFormed ∧
    (intThreshCircuitToTC0 C).varCount = n ∧
    (intThreshCircuitToTC0 C).depth ≤ d + 1 ∧
    (intThreshCircuitToTC0 C).gates.length = n + C.size ∧
    (intThreshCircuitToTC0 C).maxAbsWeight ≤ C.maxWeight ∧
    (∀ x : Word, (intThreshCircuitToTC0 C).eval x = C.eval (wordAssignment x)) := by
  have hblen : (layeredIntToTC0Ops C.base).length = C.totalWires :=
    layeredIntToTC0Ops_length C.base
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [intThreshCircuitToTC0, hblen], fun i => ?_⟩
    by_cases hlt : i.val < C.totalWires
    · have hi' : i.val < (layeredIntToTC0Ops C.base).length := by omega
      have hget : (intThreshCircuitToTC0 C).gates[i.val] =
          (layeredIntToTC0Ops C.base).get ⟨i.val, hi'⟩ := by
        simp only [intThreshCircuitToTC0, List.get_eq_getElem]
        exact List.getElem_append_left hi'
      rw [hget]
      exact layeredIntToTC0Ops_valid C.base i.val hi'
    · have heq : i.val = C.totalWires := by
        have := i.isLt
        simp only [intThreshCircuitToTC0, List.length_append, hblen, List.length_singleton] at this
        omega
      have hget : (intThreshCircuitToTC0 C).gates[i.val] = ltfToTC0Op C.top := by
        simp only [intThreshCircuitToTC0]
        rw [List.getElem_append_right (by omega)]
        simp [hblen, heq]
      rw [hget]
      simp only [ltfToTC0Op, TC0GateOp.valid, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.length_range, List.length_map, List.length_finRange, List.mem_range]
      refine ⟨trivial, fun s hs => by omega⟩
  · unfold TC0Circuit.depth
    dsimp only [intThreshCircuitToTC0]
    rw [tc0Depths_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [tc0_foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun a ha => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact le_trans (tc0Depths_layeredInt_le C.base a ha) (Nat.le_succ d)
    · exact tc0GateDepth_ltf_le _ _ _ _ d (tc0Depths_layeredInt_le C.base)
  · simp only [intThreshCircuitToTC0, List.length_append, hblen, List.length_singleton,
      IntThreshCircuit.size]
    have htw := C.base.totalWires_eq
    omega
  · unfold TC0Circuit.maxAbsWeight
    dsimp only [intThreshCircuitToTC0]
    refine maxAbsWeight_foldl_le _ 0 C.maxWeight (Nat.zero_le _) fun g hg => ?_
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · have h1 := layeredIntToTC0Ops_weights_le C.base g hg
      cases g with
      | const _ | input _ | neg _ | maj _ => trivial
      | ltf srcs ws th =>
        intro w hw
        exact le_trans (h1 w hw) (Nat.le_max_left _ _)
    · dsimp only [ltfToTC0Op]
      intro w hw
      simp only [List.mem_map] at hw
      rcases hw with ⟨i, _, rfl⟩
      exact le_trans (ltf_weight_natAbs_le_maxWeight C.top i) (Nat.le_max_right _ _)
  · intro x
    unfold TC0Circuit.eval IntThreshCircuit.eval
    dsimp only [intThreshCircuitToTC0]
    rw [tc0EvalGates_append_eq, tc0EvalGates_layeredInt]
    simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil]
    have hacc : ∀ i : Fin C.totalWires,
        OracleCircuit.lookup
          ((List.finRange C.totalWires).map (C.base.evalWires (wordAssignment x))) i.val =
        C.base.evalWires (wordAssignment x) i := by
      intro i
      unfold OracleCircuit.lookup
      have hlt : i.val <
          ((List.finRange C.totalWires).map (C.base.evalWires (wordAssignment x))).length := by
        simp [i.isLt]
      rw [List.getElem?_eq_getElem hlt]
      simp
    rw [ltfToTC0Op_eval C.top x _ (C.base.evalWires (wordAssignment x)) hacc]
    unfold OracleCircuit.lookup
    rw [List.getElem?_append_right (by simp)]
    simp

/-- Every language in `InHatTC0` belongs to `PNP.ThresholdAndNaturalProofsFrontier.InTC0`. -/
theorem inHatTC0_implies_inTC0 {L : Word → Bool} (h : InHatTC0 L) : InTC0 L := by
  rcases h with ⟨d, A, k, hC⟩
  classical
  let Cfam : ∀ n : Nat, IntThreshCircuit n d := fun n => Classical.choose (hC n)
  have hspec : ∀ n, (Cfam n).size ≤ A * (n + 2) ^ k ∧ (Cfam n).maxWeight ≤ A * (n + 2) ^ k ∧
      ∀ x ∈ wordsOfLen n, (Cfam n).eval (wordAssignment x) = L x :=
    fun n => Classical.choose_spec (hC n)
  refine ⟨d + 1, A + 1, k + 1, fun n => intThreshCircuitToTC0 (Cfam n),
    fun n => (intThreshCircuitToTC0_spec (Cfam n)).1,
    fun n => (intThreshCircuitToTC0_spec (Cfam n)).2.1,
    fun n => (intThreshCircuitToTC0_spec (Cfam n)).2.2.1,
    fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · rw [(intThreshCircuitToTC0_spec (Cfam n)).2.2.2.1]
    have hpow : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hlin : n ≤ (n + 2) ^ (k + 1) := by
      calc n ≤ n + 2 := by omega
        _ = (n + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc n + (Cfam n).size
        ≤ (n + 2) ^ (k + 1) + A * (n + 2) ^ (k + 1) :=
          Nat.add_le_add hlin (le_trans (hspec n).1 (Nat.mul_le_mul_left A hpow))
      _ = (A + 1) * (n + 2) ^ (k + 1) := by ring
  · have hpow : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    calc (intThreshCircuitToTC0 (Cfam n)).maxAbsWeight
        ≤ (Cfam n).maxWeight := (intThreshCircuitToTC0_spec (Cfam n)).2.2.2.2.1
      _ ≤ A * (n + 2) ^ k := (hspec n).2.1
      _ ≤ (A + 1) * (n + 2) ^ (k + 1) := Nat.mul_le_mul (Nat.le_succ A) hpow
  · rw [(intThreshCircuitToTC0_spec (Cfam n)).2.2.2.2.2 x, (hspec n).2.2 x hx]

/-! ### Compiling `TC0Circuit` to `RealThreshCircuit` (`InTC0 → InRealTC0`) -/

/-- Exact value of wire `i` in `tc0EvalGates x gs []` when `i < gs.length`. -/
private theorem tc0EvalGates_getElem (x : Word) (gs : List TC0GateOp) (i : Nat) (hi : i < gs.length) :
    OracleCircuit.lookup (tc0EvalGates x gs []) i =
      (gs[i]'hi).eval x (tc0EvalGates x (gs.take i) []) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    calc gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      _ = gs.take i ++ (gs[i]'hi :: gs.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
      _ = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by simp
  conv_lhs => rw [hsplit]
  rw [tc0EvalGates_append_eq, tc0EvalGates_append_eq]
  have hlen1 : (tc0EvalGates x (gs.take i) []).length = i := by
    rw [tc0EvalGates_length, List.length_nil, zero_add, List.length_take]
    omega
  have hi_mid : i < (tc0EvalGates x [gs[i]'hi] (tc0EvalGates x (gs.take i) [])).length := by
    rw [tc0EvalGates_length, hlen1]; simp
  rw [tc0EvalGates_prefix x (gs.drop (i + 1)) _ i hi_mid]
  change OracleCircuit.lookup
    (tc0EvalGates x (gs.take i) [] ++ [(gs[i]'hi).eval x (tc0EvalGates x (gs.take i) [])]) i = _
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_right (by omega)]
  simp [hlen1]

/-- Exact depth entry `i` in `tc0Depths gs` when `i < gs.length`. -/
private theorem tc0Depths_getD (gs : List TC0GateOp) (i : Nat) (hi : i < gs.length) :
    (tc0Depths gs).getD i 0 = tc0GateDepth (tc0Depths (gs.take i)) (gs[i]'hi) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    calc gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      _ = gs.take i ++ (gs[i]'hi :: gs.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
      _ = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by simp
  have hpref : ∀ (rest : List TC0GateOp) (init : List Nat), i < init.length →
      (rest.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init).getD i 0 = init.getD i 0 := by
    intro rest
    induction rest with
    | nil => intro init _; rfl
    | cons g rs ih =>
      intro init hilt
      simp only [List.foldl_cons]
      rw [ih (init ++ [tc0GateDepth init g]) (by simp; omega)]
      unfold List.getD
      rw [List.getElem?_append_left hilt]
  conv_lhs => rw [hsplit]
  rw [tc0Depths_append, tc0Depths_append]
  have hlen1 : (tc0Depths (gs.take i)).length = i := by
    unfold tc0Depths
    rw [tc0Depths_length_aux, List.length_nil, zero_add, List.length_take]
    omega
  have hi_mid : i < (( [gs[i]'hi].foldl (fun ds g => ds ++ [tc0GateDepth ds g])
      (tc0Depths (gs.take i)))).length := by
    rw [tc0Depths_length_aux, hlen1]; simp
  rw [hpref (gs.drop (i + 1)) _ hi_mid]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold List.getD
  rw [List.getElem?_append_right (by omega)]
  simp [hlen1]

/-- Prefix stability of `tc0Depths`: for `s < i ≤ gs.length`, `(tc0Depths (gs.take i)).getD s 0`
equals `(tc0Depths gs).getD s 0`. -/
private theorem tc0Depths_take_getD (gs : List TC0GateOp) {s i : Nat} (hsi : s < i)
    (hi : i ≤ gs.length) :
    (tc0Depths (gs.take i)).getD s 0 = (tc0Depths gs).getD s 0 := by
  have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
  have hlen1 : (tc0Depths (gs.take i)).length = i := by
    unfold tc0Depths
    rw [tc0Depths_length_aux, List.length_nil, zero_add, List.length_take]
    omega
  have hpref : ∀ (rest : List TC0GateOp) (init : List Nat), s < init.length →
      (rest.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init).getD s 0 = init.getD s 0 := by
    intro rest
    induction rest with
    | nil => intro init _; rfl
    | cons g rs ih =>
      intro init hslt
      simp only [List.foldl_cons]
      rw [ih (init ++ [tc0GateDepth init g]) (by simp; omega)]
      unfold List.getD
      rw [List.getElem?_append_left hslt]
  conv_rhs => rw [hsplit]
  rw [tc0Depths_append, hpref (gs.drop i) _ (by omega)]

/-- Every gate depth entry in `tc0Depths C.gates` is bounded by `C.depth`. -/
private theorem tc0Depths_getD_le_depth (C : TC0Circuit) (i : Nat) :
    (tc0Depths C.gates).getD i 0 ≤ C.depth := by
  have hall : ∀ a ∈ tc0Depths C.gates, a ≤ C.depth := by
    have hle : (tc0Depths C.gates).foldl max 0 ≤ C.depth := le_refl C.depth
    exact ((tc0_foldl_max_le_iff _ 0 C.depth).mp hle).2
  exact getD_le_of_forall_le _ C.depth hall i

/-- Strip a chain of `.neg` operations in a well-formed `TC0Circuit` down to the underlying
non-`.neg` gate `j ≤ i` and parity bit `flip : Bool`. -/
private def stripNeg (C : TC0Circuit) (hwf : C.WellFormed) :
    (i : Nat) → i < C.gates.length → Nat × Bool
  | i, hi =>
      match hgate : C.gates[i]'hi with
      | .neg s =>
          have hs_lt : s < i := by
            have hv := hwf.2 ⟨i, hi⟩
            simp only [hgate, TC0GateOp.valid, decide_eq_true_eq] at hv
            exact hv
          let res := stripNeg C hwf s (lt_trans hs_lt hi)
          (res.1, !res.2)
      | _ => (i, false)
termination_by i => i

/-- Specification of `stripNeg`: the stripped target gate `j` has `j < C.gates.length`, is not
`.neg`, has the same `tc0Depths` value as `i`, and satisfies `eval(i) = xor flip (eval(j))`. -/
private theorem stripNeg_spec (C : TC0Circuit) (hwf : C.WellFormed) :
    ∀ (i : Nat) (hi : i < C.gates.length),
      let res := stripNeg C hwf i hi
      res.1 < C.gates.length ∧
      (match C.gates[res.1]? with | some (.neg _) => False | _ => True) ∧
      (tc0Depths C.gates).getD res.1 0 = (tc0Depths C.gates).getD i 0 ∧
      (∀ x : Word, OracleCircuit.lookup (tc0EvalGates x C.gates []) i =
        xor res.2 (OracleCircuit.lookup (tc0EvalGates x C.gates []) res.1)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hunfold : stripNeg C hwf i hi =
        match hgate : C.gates[i]'hi with
        | .neg s =>
            have hs_lt : s < i := by
              have hv := hwf.2 ⟨i, hi⟩
              simp only [hgate, TC0GateOp.valid, decide_eq_true_eq] at hv
              exact hv
            let res := stripNeg C hwf s (lt_trans hs_lt hi)
            (res.1, !res.2)
        | _ => (i, false) := by
      conv_lhs => unfold stripNeg
    dsimp only
    rw [hunfold]
    split
    · rename_i s hgate
      have hs_lt : s < i := by
        have hv := hwf.2 ⟨i, hi⟩
        simp only [hgate, TC0GateOp.valid, decide_eq_true_eq] at hv
        exact hv
      have hs_len : s < C.gates.length := lt_trans hs_lt hi
      have hrec := ih s hs_lt hs_len
      dsimp only at hrec ⊢
      refine ⟨hrec.1, hrec.2.1, ?_, fun x => ?_⟩
      · rw [hrec.2.2.1, tc0Depths_getD C.gates i hi, hgate]
        simp only [tc0GateDepth]
        exact (tc0Depths_take_getD C.gates hs_lt (le_of_lt hi)).symm
      · have hge := tc0EvalGates_getElem x C.gates i hi
        rw [hgate] at hge
        rw [hge]
        simp only [TC0GateOp.eval]
        have hpref : OracleCircuit.lookup (tc0EvalGates x (C.gates.take i) []) s =
            OracleCircuit.lookup (tc0EvalGates x C.gates []) s := by
          have hsplit : C.gates = C.gates.take i ++ C.gates.drop i :=
            (List.take_append_drop i C.gates).symm
          have hlen1 : (tc0EvalGates x (C.gates.take i) []).length = i := by
            rw [tc0EvalGates_length, List.length_nil, zero_add, List.length_take]; omega
          conv_rhs => rw [hsplit]
          rw [tc0EvalGates_append_eq]
          exact (tc0EvalGates_prefix x (C.gates.drop i) _ s (by omega)).symm
        rw [hpref, hrec.2.2.2 x]
        cases (stripNeg C hwf s hs_len).2 <;>
          cases OracleCircuit.lookup (tc0EvalGates x C.gates []) (stripNeg C hwf s hs_len).1 <;> rfl
    · rename_i hne
      dsimp only
      refine ⟨hi, ?_, rfl, fun x => ?_⟩
      · rw [List.getElem?_eq_getElem hi]
        cases hg : C.gates[i]'hi with
        | neg s => exact absurd hg (hne s)
        | const _ | input _ | maj _ | ltf _ _ _ => trivial
      · cases OracleCircuit.lookup (tc0EvalGates x C.gates []) i <;> rfl

/-- Resolve a wire index `s < C.gates.length` of depth `≤ k` into either a constant Boolean or a
possibly-negated wire index in `Fin (n + k * G)`. -/
private inductive ResolvedWire (tw : Nat) : Type where
  | const (b : Bool)
  | wire (idx : Fin tw) (flip : Bool)

/-- Evaluate a `ResolvedWire tw` on a wire vector `v : BoolVec tw`. -/
private def ResolvedWire.eval {tw : Nat} (v : BoolVec tw) : ResolvedWire tw → Bool
  | .const b => b
  | .wire idx flip => xor flip (v idx)

/-- Resolve wire `s < C.gates.length` into a `ResolvedWire (n + k * C.gates.length)` assuming its
depth is `≤ k`. -/
private def resolveTC0Wire {n : Nat} (C : TC0Circuit) (hwf : C.WellFormed) (_hn : C.varCount = n)
    (k : Nat) (s : Nat) (hs : s < C.gates.length) :
    ResolvedWire (n + k * C.gates.length) :=
  let res := stripNeg C hwf s hs
  let j := res.1
  let flip := res.2
  have hj : j < C.gates.length := (stripNeg_spec C hwf s hs).1
  match hgate : C.gates[j]'hj with
  | .const b => .const (xor flip b)
  | .input idx =>
      if hidx : idx < n then
        .wire ⟨idx, by omega⟩ flip
      else
        .const false
  | .maj _ | .ltf _ _ _ =>
      let dj := (tc0Depths C.gates).getD j 0
      if hdj : 1 ≤ dj ∧ dj ≤ k then
        .wire ⟨n + (dj - 1) * C.gates.length + j, by
          have h1 : (dj - 1) * C.gates.length + j < k * C.gates.length := by
            have hle : dj - 1 + 1 ≤ k := by omega
            calc (dj - 1) * C.gates.length + j
                < (dj - 1) * C.gates.length + C.gates.length := Nat.add_lt_add_left hj _
              _ = (dj - 1 + 1) * C.gates.length := by ring
              _ ≤ k * C.gates.length := Nat.mul_le_mul_right _ hle
          omega⟩ flip
      else
        .const false
  | .neg _ => .const false

/-- Build a `RealLTF tw` computing `threshold ≤ ∑_{(rw, wt) ∈ pairs} wt * bitReal (rw.eval v)`. -/
private def realLTFFromResolvedPairs {tw : Nat} (pairs : List (ResolvedWire tw × ℝ))
    (threshold : ℝ) : RealLTF tw where
  weights i :=
    (pairs.map fun pr => match pr.1 with
      | .const _ => 0
      | .wire idx flip => if idx = i then (if flip then -pr.2 else pr.2) else 0).sum
  threshold :=
    threshold -
      (pairs.map fun pr => match pr.1 with
        | .const b => pr.2 * bitReal b
        | .wire _ flip => if flip then pr.2 else 0).sum

private theorem realLTFFromResolvedPairs_single {tw : Nat} (rw : ResolvedWire tw) (wt : ℝ)
    (v : BoolVec tw) :
    (∑ i : Fin tw, (match rw with
      | .const _ => (0 : ℝ)
      | .wire idx flip => if idx = i then (if flip then -wt else wt) else 0) * bitReal (v i)) +
    (match rw with
      | .const b => wt * bitReal b
      | .wire _ flip => if flip then wt else 0) =
    wt * bitReal (rw.eval v) := by
  cases rw with
  | const b => simp [ResolvedWire.eval]
  | wire idx flip =>
    have hpt : ∀ i : Fin tw,
        (if idx = i then (if flip then -wt else wt) else 0) * bitReal (v i) =
        if i = idx then (if flip then -wt else wt) * bitReal (v i) else 0 := by
      intro i
      by_cases hi : i = idx
      · subst hi; simp
      · have hne : idx ≠ i := Ne.symm hi
        simp [hi, hne]
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ResolvedWire.eval]
    cases flip <;> cases v idx <;> simp [bitReal]

private theorem realLTFFromResolvedPairs_fires {tw : Nat}
    (pairs : List (ResolvedWire tw × ℝ)) (threshold : ℝ) (v : BoolVec tw) :
    (realLTFFromResolvedPairs pairs threshold).fires v ↔
      threshold ≤ (pairs.map fun pr => pr.2 * bitReal (pr.1.eval v)).sum := by
  have hsum :
      (realLTFFromResolvedPairs pairs threshold).weightedSum v +
        (pairs.map fun pr => match pr.1 with
          | .const b => pr.2 * bitReal b
          | .wire _ flip => if flip then pr.2 else 0).sum =
      (pairs.map fun pr => pr.2 * bitReal (pr.1.eval v)).sum := by
    induction pairs with
    | nil =>
      simp [realLTFFromResolvedPairs, RealLTF.weightedSum]
    | cons pr rest ih =>
      rcases pr with ⟨rw, wt⟩
      have hws :
          (realLTFFromResolvedPairs ((rw, wt) :: rest) threshold).weightedSum v =
            (∑ i : Fin tw, (match rw with
              | .const _ => (0 : ℝ)
              | .wire idx flip => if idx = i then (if flip then -wt else wt) else 0) * bitReal (v i)) +
            (realLTFFromResolvedPairs rest threshold).weightedSum v := by
        unfold RealLTF.weightedSum realLTFFromResolvedPairs
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      have hsingle := realLTFFromResolvedPairs_single rw wt v
      rw [hws]
      simp only [List.map_cons, List.sum_cons]
      linarith
  have hth : (realLTFFromResolvedPairs pairs threshold).threshold =
      threshold - (pairs.map fun pr => match pr.1 with
        | .const b => pr.2 * bitReal b
        | .wire _ flip => if flip then pr.2 else 0).sum := rfl
  unfold RealLTF.fires
  rw [hth]
  constructor <;> intro h <;> linarith

/-- Single gate `i` at layer `k + 1` of `compileTC0Layers`. -/
private def compileTC0LayerGate {n : Nat} (C : TC0Circuit) (hwf : C.WellFormed)
    (hn : C.varCount = n) (k : Nat) (i : Fin C.gates.length) :
    RealLTF (n + k * C.gates.length) :=
  match C.gates[i.val]'i.isLt with
  | .maj srcs =>
      let rws := srcs.map fun s =>
        if hlt : s < C.gates.length then
          (resolveTC0Wire C hwf hn k s hlt, (2 : ℝ))
        else
          (.const false, (2 : ℝ))
      realLTFFromResolvedPairs rws ((srcs.length + 1 : Nat) : ℝ)
  | .ltf srcs ws th =>
      let rws := (srcs.zip ws).map fun pr =>
        if hlt : pr.1 < C.gates.length then
          (resolveTC0Wire C hwf hn k pr.1 hlt, (pr.2 : ℝ))
        else
          (.const false, (pr.2 : ℝ))
      realLTFFromResolvedPairs rws (th : ℝ)
  | _ => ⟨fun _ => 0, 1⟩

/-- Compile the first `k` threshold layers of a well-formed `TC0Circuit` into a
`LayeredRealTC n k (n + k * C.gates.length)` where every gate `i` of depth `1 ≤ d_i ≤ k` sits at
wire `n + (d_i - 1) * C.gates.length + i`. -/
private def compileTC0Layers {n : Nat} (C : TC0Circuit) (hwf : C.WellFormed)
    (hn : C.varCount = n) :
    (k : Nat) → LayeredRealTC n k (n + k * C.gates.length)
  | 0 =>
      have heq0 : n = n + 0 * C.gates.length := by simp
      heq0 ▸ LayeredRealTC.inputs
  | k + 1 =>
      have heq : n + k * C.gates.length + C.gates.length = n + (k + 1) * C.gates.length := by ring
      heq ▸ LayeredRealTC.addLayer (compileTC0Layers C hwf hn k) C.gates.length
        (compileTC0LayerGate C hwf hn k)

private theorem compileTC0Layers_gateCount {n : Nat} (C : TC0Circuit) (hwf : C.WellFormed)
    (hn : C.varCount = n) (k : Nat) :
    (compileTC0Layers C hwf hn k).gateCount = k * C.gates.length := by
  have htw := (compileTC0Layers C hwf hn k).totalWires_eq
  omega

/-- Semantic invariant of `compileTC0Layers`: every non-`.neg` gate `j` with `1 ≤ depth(j) ≤ k`
evaluates identically at wire `n + (depth(j) - 1) * G + j`, and every input wire `i < n` carries
`wordAssignment x i`. -/
private theorem compileTC0Layers_eval_invariant {n : Nat} (C : TC0Circuit) (hwf : C.WellFormed)
    (hn : C.varCount = n) (x : Word) :
    ∀ k : Nat,
      (∀ (j : Fin C.gates.length),
        (match C.gates[j.val]? with | some (.neg _) => False | _ => True) →
        let dj := (tc0Depths C.gates).getD j.val 0
        1 ≤ dj → dj ≤ k →
        (∃ hwire : n + (dj - 1) * C.gates.length + j.val < n + k * C.gates.length,
          (compileTC0Layers C hwf hn k).evalWires (wordAssignment x)
            ⟨n + (dj - 1) * C.gates.length + j.val, hwire⟩ =
          OracleCircuit.lookup (tc0EvalGates x C.gates []) j.val)) ∧
      (∀ (i : Fin n),
        (compileTC0Layers C hwf hn k).evalWires (wordAssignment x) ⟨i.val, by omega⟩ =
          wordAssignment (m := n) x i) := by
  have hcast_eval : ∀ (d tw1 tw2 : Nat) (h : tw1 = tw2) (B : LayeredRealTC n d tw1)
      (idx : Nat) (hlt : idx < tw2),
      (h ▸ B).evalWires (wordAssignment x) ⟨idx, hlt⟩ =
        B.evalWires (wordAssignment x) ⟨idx, h ▸ hlt⟩ := by
    intro d tw1 tw2 h
    subst h
    intro B idx hlt
    rfl
  intro k
  induction k with
  | zero =>
    refine ⟨fun j _ h1 h0 => by omega, fun i => ?_⟩
    unfold compileTC0Layers
    have heq0 : n = n + 0 * C.gates.length := by simp
    rw [hcast_eval 0 n (n + 0 * C.gates.length) heq0 LayeredRealTC.inputs i.val (by omega)]
    rfl
  | succ k ih =>
    have hresolve : ∀ (s : Nat) (hs : s < C.gates.length),
        (tc0Depths C.gates).getD s 0 ≤ k →
        (resolveTC0Wire C hwf hn k s hs).eval
          ((compileTC0Layers C hwf hn k).evalWires (wordAssignment x)) =
        OracleCircuit.lookup (tc0EvalGates x C.gates []) s := by
      intro s hs hds
      have hsp := stripNeg_spec C hwf s hs
      set res := stripNeg C hwf s hs
      set j := res.1
      set flip := res.2
      have hj : j < C.gates.length := hsp.1
      have hdj_eq : (tc0Depths C.gates).getD j 0 = (tc0Depths C.gates).getD s 0 := hsp.2.2.1
      have hev_s : OracleCircuit.lookup (tc0EvalGates x C.gates []) s =
          xor flip (OracleCircuit.lookup (tc0EvalGates x C.gates []) j) := hsp.2.2.2 x
      rw [hev_s]
      unfold resolveTC0Wire
      dsimp only [res, j, flip]
      split
      · rename_i b hgate
        simp only [ResolvedWire.eval]
        rw [tc0EvalGates_getElem x C.gates j hj, hgate]
        rfl
      · rename_i idx hgate
        have hidx : idx < n := by
          have hv := hwf.2 ⟨j, hj⟩
          dsimp only at hv
          rw [hgate] at hv
          simp only [TC0GateOp.valid, decide_eq_true_eq, hn] at hv
          exact hv
        simp only [hidx, ↓reduceDIte, ResolvedWire.eval]
        rw [ih.2 ⟨idx, hidx⟩, tc0EvalGates_getElem x C.gates j hj, hgate]
        rfl
      · rename_i srcs hgate
        have hdj1 : 1 ≤ (tc0Depths C.gates).getD j 0 := by
          rw [tc0Depths_getD C.gates j hj, hgate]
          simp [tc0GateDepth]
        have hdjle : (tc0Depths C.gates).getD j 0 ≤ k := by omega
        have hcond : 1 ≤ (tc0Depths C.gates).getD j 0 ∧ (tc0Depths C.gates).getD j 0 ≤ k :=
          ⟨hdj1, hdjle⟩
        split_ifs with hdj_ok
        · simp only [ResolvedWire.eval]
          obtain ⟨_, hval⟩ := ih.1 ⟨j, hj⟩ hsp.2.1 hdj1 hdjle
          dsimp only at hval
          rw [hval]
        · exact absurd hcond hdj_ok
      · rename_i srcs ws th hgate
        have hdj1 : 1 ≤ (tc0Depths C.gates).getD j 0 := by
          rw [tc0Depths_getD C.gates j hj, hgate]
          simp [tc0GateDepth]
        have hdjle : (tc0Depths C.gates).getD j 0 ≤ k := by omega
        have hcond : 1 ≤ (tc0Depths C.gates).getD j 0 ∧ (tc0Depths C.gates).getD j 0 ≤ k :=
          ⟨hdj1, hdjle⟩
        split_ifs with hdj_ok
        · simp only [ResolvedWire.eval]
          obtain ⟨_, hval⟩ := ih.1 ⟨j, hj⟩ hsp.2.1 hdj1 hdjle
          dsimp only at hval
          rw [hval]
        · exact absurd hcond hdj_ok
      · rename_i s' hgate
        have hnot := hsp.2.1
        rw [List.getElem?_eq_getElem hj, hgate] at hnot
        exact False.elim hnot
    have heq : n + k * C.gates.length + C.gates.length = n + (k + 1) * C.gates.length := by ring
    refine ⟨fun j hnotNeg hdj1 hdjle => ?_, fun i => ?_⟩
    · set dj := (tc0Depths C.gates).getD j.val 0 with hdjdef
      have hwire : n + (dj - 1) * C.gates.length + j.val < n + (k + 1) * C.gates.length := by
        have hle : dj - 1 + 1 ≤ k + 1 := by omega
        have h1 : (dj - 1) * C.gates.length + j.val < (k + 1) * C.gates.length := by
          calc (dj - 1) * C.gates.length + j.val
              < (dj - 1) * C.gates.length + C.gates.length := Nat.add_lt_add_left j.isLt _
            _ = (dj - 1 + 1) * C.gates.length := by ring
            _ ≤ (k + 1) * C.gates.length := Nat.mul_le_mul_right _ hle
        omega
      refine ⟨hwire, ?_⟩
      unfold compileTC0Layers
      rw [hcast_eval (k + 1) _ _ heq]
      simp only [LayeredRealTC.evalWires, appendBoolVec]
      by_cases hprev : dj ≤ k
      · have hlt_prev : n + (dj - 1) * C.gates.length + j.val < n + k * C.gates.length := by
          have hle : dj - 1 + 1 ≤ k := by omega
          have h1 : (dj - 1) * C.gates.length + j.val < k * C.gates.length := by
            calc (dj - 1) * C.gates.length + j.val
                < (dj - 1) * C.gates.length + C.gates.length := Nat.add_lt_add_left j.isLt _
              _ = (dj - 1 + 1) * C.gates.length := by ring
              _ ≤ k * C.gates.length := Nat.mul_le_mul_right _ hle
          omega
        simp only [hlt_prev, ↓reduceDIte]
        obtain ⟨_, hval⟩ := ih.1 j hnotNeg hdj1 hprev
        exact hval
      · have hdj_eq : dj = k + 1 := by omega
        have hnot_lt : ¬ (n + (dj - 1) * C.gates.length + j.val < n + k * C.gates.length) := by
          rw [hdj_eq]; simp
        have hsub : n + (dj - 1) * C.gates.length + j.val - (n + k * C.gates.length) = j.val := by
          rw [hdj_eq]
          simp only [Nat.add_sub_cancel]
          exact Nat.add_sub_cancel_left (n + k * C.gates.length) j.val
        simp only [hnot_lt, ↓reduceDIte]
        have hfin : (⟨n + (dj - 1) * C.gates.length + j.val - (n + k * C.gates.length),
            by omega⟩ : Fin C.gates.length) = j := Fin.ext hsub
        rw [hfin, tc0EvalGates_getElem x C.gates j.val j.isLt]
        have hpref_eval : ∀ s, s < j.val →
            OracleCircuit.lookup (tc0EvalGates x (C.gates.take j.val) []) s =
            OracleCircuit.lookup (tc0EvalGates x C.gates []) s := by
          intro s hs
          have hsplit : C.gates = C.gates.take j.val ++ C.gates.drop j.val :=
            (List.take_append_drop j.val C.gates).symm
          have hlen1 : (tc0EvalGates x (C.gates.take j.val) []).length = j.val := by
            rw [tc0EvalGates_length, List.length_nil, zero_add, List.length_take]; omega
          conv_rhs => rw [hsplit]
          rw [tc0EvalGates_append_eq]
          exact (tc0EvalGates_prefix x (C.gates.drop j.val) _ s (by omega)).symm
        have hsrcs_depth : ∀ (srcs : List Nat),
            (∀ s ∈ srcs, s < j.val) →
            srcs.foldl (fun acc s => max acc ((tc0Depths (C.gates.take j.val)).getD s 0)) 0 ≤ k →
            ∀ s ∈ srcs, (tc0Depths C.gates).getD s 0 ≤ k := by
          intro srcs hlt hfold s hs
          have hmem_le : ∀ (l : List Nat) (init : Nat),
              l.foldl (fun acc t => max acc ((tc0Depths (C.gates.take j.val)).getD t 0)) init ≤ k →
              ∀ t ∈ l, (tc0Depths (C.gates.take j.val)).getD t 0 ≤ k := by
            intro l
            induction l with
            | nil => intro init _ t ht; cases ht
            | cons a rs ihl =>
              intro init hf t ht
              simp only [List.foldl_cons] at hf
              have hacc_le : ∀ (m : List Nat) (acc : Nat),
                  acc ≤ m.foldl (fun a b => max a ((tc0Depths (C.gates.take j.val)).getD b 0)) acc := by
                intro m
                induction m with
                | nil => intro acc; exact le_refl acc
                | cons b bs ihm =>
                  intro acc; simp only [List.foldl_cons]
                  exact le_trans (Nat.le_max_left _ _) (ihm _)
              simp only [List.mem_cons] at ht
              rcases ht with rfl | ht
              · exact le_trans (Nat.le_max_right _ _) (le_trans (hacc_le rs _) hf)
              · exact ihl _ hf t ht
          have h1 := hmem_le srcs 0 hfold s hs
          rw [tc0Depths_take_getD C.gates (hlt s hs) (le_of_lt j.isLt)] at h1
          exact h1
        unfold compileTC0LayerGate
        cases hgate : C.gates[j.val]'j.isLt with
        | const b =>
          have hd0 : dj = 0 := by
            rw [hdjdef, tc0Depths_getD C.gates j.val j.isLt, hgate]; rfl
          omega
        | input idx =>
          have hd0 : dj = 0 := by
            rw [hdjdef, tc0Depths_getD C.gates j.val j.isLt, hgate]; rfl
          omega
        | neg s =>
          rw [List.getElem?_eq_getElem j.isLt, hgate] at hnotNeg
          exact False.elim hnotNeg
        | maj srcs =>
          have hv := hwf.2 j
          rw [hgate] at hv
          simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
          have hfold_k :
              srcs.foldl (fun acc s => max acc ((tc0Depths (C.gates.take j.val)).getD s 0)) 0 ≤ k := by
            have hd1 : dj = 1 + srcs.foldl
                (fun acc s => max acc ((tc0Depths (C.gates.take j.val)).getD s 0)) 0 := by
              rw [hdjdef, tc0Depths_getD C.gates j.val j.isLt, hgate]; rfl
            omega
          have hds := hsrcs_depth srcs hv hfold_k
          apply Bool.eq_iff_iff.mpr
          rw [RealLTF.eval_eq_true_iff, realLTFFromResolvedPairs_fires]
          simp only [TC0GateOp.eval, decide_eq_true_eq]
          have hsum_maj :
              ((srcs.map fun s =>
                if hlt : s < C.gates.length then
                  (resolveTC0Wire C hwf hn k s hlt, (2 : ℝ))
                else
                  (.const false, (2 : ℝ))).map fun pr =>
                pr.2 * bitReal (pr.1.eval
                  ((compileTC0Layers C hwf hn k).evalWires (wordAssignment x)))).sum =
              ((2 * (srcs.filter
                (OracleCircuit.lookup (tc0EvalGates x (C.gates.take j.val) []))).length : Nat) : ℝ) := by
            have hgen : ∀ (l : List Nat),
                (∀ s ∈ l, s < j.val) →
                (∀ s ∈ l, (tc0Depths C.gates).getD s 0 ≤ k) →
                ((l.map fun s =>
                  if hlt : s < C.gates.length then
                    (resolveTC0Wire C hwf hn k s hlt, (2 : ℝ))
                  else
                    (.const false, (2 : ℝ))).map fun pr =>
                  pr.2 * bitReal (pr.1.eval
                    ((compileTC0Layers C hwf hn k).evalWires (wordAssignment x)))).sum =
                ((2 * (l.filter
                  (OracleCircuit.lookup (tc0EvalGates x (C.gates.take j.val) []))).length : Nat) : ℝ) := by
              intro l
              induction l with
              | nil => intro _ _; simp
              | cons s rest ihl =>
                intro hlt hdl
                have hsj : s < j.val := hlt s (List.mem_cons_self ..)
                have hslen : s < C.gates.length := lt_trans hsj j.isLt
                have hsd : (tc0Depths C.gates).getD s 0 ≤ k := hdl s (List.mem_cons_self ..)
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                rw [ihl (fun t ht => hlt t (List.mem_cons_of_mem _ ht))
                  (fun t ht => hdl t (List.mem_cons_of_mem _ ht))]
                simp only [hslen, ↓reduceDIte, hresolve s hslen hsd, ← hpref_eval s hsj]
                cases OracleCircuit.lookup (tc0EvalGates x (C.gates.take j.val) []) s
                · simp [bitReal]
                · simp [bitReal]; ring
            exact hgen srcs hv hds
          rw [hsum_maj]
          exact_mod_cast Iff.rfl
        | ltf srcs ws th =>
          have hv := hwf.2 j
          rw [hgate] at hv
          simp only [TC0GateOp.valid, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true] at hv
          have hfold_k :
              srcs.foldl (fun acc s => max acc ((tc0Depths (C.gates.take j.val)).getD s 0)) 0 ≤ k := by
            have hd1 : dj = 1 + srcs.foldl
                (fun acc s => max acc ((tc0Depths (C.gates.take j.val)).getD s 0)) 0 := by
              rw [hdjdef, tc0Depths_getD C.gates j.val j.isLt, hgate]; rfl
            omega
          have hds := hsrcs_depth srcs hv.2 hfold_k
          apply Bool.eq_iff_iff.mpr
          rw [RealLTF.eval_eq_true_iff, realLTFFromResolvedPairs_fires]
          simp only [TC0GateOp.eval, decide_eq_true_eq]
          have hsum_ltf :
              (((srcs.zip ws).map fun pr =>
                if hlt : pr.1 < C.gates.length then
                  (resolveTC0Wire C hwf hn k pr.1 hlt, (pr.2 : ℝ))
                else
                  (.const false, (pr.2 : ℝ))).map fun pr =>
                pr.2 * bitReal (pr.1.eval
                  ((compileTC0Layers C hwf hn k).evalWires (wordAssignment x)))).sum =
              ((ltfWireSum (tc0EvalGates x (C.gates.take j.val) []) srcs ws : Int) : ℝ) := by
            have hgen : ∀ (l : List (Nat × Int)),
                (∀ pr ∈ l, pr.1 < j.val) →
                (∀ pr ∈ l, (tc0Depths C.gates).getD pr.1 0 ≤ k) →
                ((l.map fun pr =>
                  if hlt : pr.1 < C.gates.length then
                    (resolveTC0Wire C hwf hn k pr.1 hlt, (pr.2 : ℝ))
                  else
                    (.const false, (pr.2 : ℝ))).map fun pr =>
                  pr.2 * bitReal (pr.1.eval
                    ((compileTC0Layers C hwf hn k).evalWires (wordAssignment x)))).sum =
                ((intSum l (fun pr =>
                  if OracleCircuit.lookup (tc0EvalGates x (C.gates.take j.val) []) pr.1
                  then pr.2 else 0) : Int) : ℝ) := by
              intro l
              induction l with
              | nil => intro _ _; simp [intSum_nil]
              | cons pr rest ihl =>
                intro hlt hdl
                have hprj : pr.1 < j.val := hlt pr (List.mem_cons_self ..)
                have hprlen : pr.1 < C.gates.length := lt_trans hprj j.isLt
                have hprd : (tc0Depths C.gates).getD pr.1 0 ≤ k := hdl pr (List.mem_cons_self ..)
                simp only [List.map_cons, List.sum_cons, intSum_cons, Int.cast_add]
                rw [ihl (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
                  (fun q hq => hdl q (List.mem_cons_of_mem _ hq))]
                simp only [hprlen, ↓reduceDIte, hresolve pr.1 hprlen hprd, ← hpref_eval pr.1 hprj]
                cases OracleCircuit.lookup (tc0EvalGates x (C.gates.take j.val) []) pr.1 <;>
                  simp [bitReal]
            unfold ltfWireSum
            exact hgen (srcs.zip ws)
              (fun pr hpr => hv.2 pr.1 (List.of_mem_zip hpr).1)
              (fun pr hpr => hds pr.1 (List.of_mem_zip hpr).1)
          rw [hsum_ltf]
          exact_mod_cast Iff.rfl
    · unfold compileTC0Layers
      rw [hcast_eval (k + 1) _ _ heq]
      simp only [LayeredRealTC.evalWires, appendBoolVec]
      have hilt : i.val < n + k * C.gates.length := by omega
      simp only [hilt, ↓reduceDIte]
      exact ih.2 i

/-- Compile a well-formed `TC0Circuit` of depth `≤ D` and `varCount = n` into a
`RealThreshCircuit n D` of size `D * C.gates.length + 1` preserving exact Boolean semantics on
every word `x`. -/
def tc0CircuitToReal (C : TC0Circuit) (hwf : C.WellFormed) (n D : Nat)
    (hn : C.varCount = n) : RealThreshCircuit n D where
  totalWires := n + D * C.gates.length
  base := compileTC0Layers C hwf hn D
  top := realLTFFromResolvedPairs [(resolveTC0Wire C hwf hn D C.output hwf.1, (1 : ℝ))] 1

/-- Exact size and semantics of `tc0CircuitToReal`. -/
theorem tc0CircuitToReal_spec (C : TC0Circuit) (hwf : C.WellFormed) (n D : Nat)
    (hn : C.varCount = n) (hD : C.depth ≤ D) :
    (tc0CircuitToReal C hwf n D hn).size = D * C.gates.length + 1 ∧
    (∀ x : Word, (tc0CircuitToReal C hwf n D hn).eval (wordAssignment x) = C.eval x) := by
  refine ⟨by simp [tc0CircuitToReal, RealThreshCircuit.size, compileTC0Layers_gateCount], fun x => ?_⟩
  have hinv := compileTC0Layers_eval_invariant C hwf hn x D
  have hsp := stripNeg_spec C hwf C.output hwf.1
  set res := stripNeg C hwf C.output hwf.1
  set j := res.1
  set flip := res.2
  have hj : j < C.gates.length := hsp.1
  have hdj_eq : (tc0Depths C.gates).getD j 0 = (tc0Depths C.gates).getD C.output 0 := hsp.2.2.1
  have hdj_le : (tc0Depths C.gates).getD j 0 ≤ D :=
    le_trans (hdj_eq ▸ tc0Depths_getD_le_depth C C.output) hD
  have hres_eval :
      (resolveTC0Wire C hwf hn D C.output hwf.1).eval
        ((compileTC0Layers C hwf hn D).evalWires (wordAssignment x)) = C.eval x := by
    unfold TC0Circuit.eval
    rw [hsp.2.2.2 x]
    unfold resolveTC0Wire
    dsimp only [res, j, flip]
    split
    · rename_i b hgate
      simp only [ResolvedWire.eval]
      rw [tc0EvalGates_getElem x C.gates j hj, hgate]
      rfl
    · rename_i idx hgate
      have hidx : idx < n := by
        have hv := hwf.2 ⟨j, hj⟩
        dsimp only at hv
        rw [hgate] at hv
        simp only [TC0GateOp.valid, decide_eq_true_eq, hn] at hv
        exact hv
      simp only [hidx, ↓reduceDIte, ResolvedWire.eval]
      rw [hinv.2 ⟨idx, hidx⟩, tc0EvalGates_getElem x C.gates j hj, hgate]
      rfl
    · rename_i srcs hgate
      have hdj1 : 1 ≤ (tc0Depths C.gates).getD j 0 := by
        rw [tc0Depths_getD C.gates j hj, hgate]
        simp [tc0GateDepth]
      have hcond : 1 ≤ (tc0Depths C.gates).getD j 0 ∧ (tc0Depths C.gates).getD j 0 ≤ D :=
        ⟨hdj1, hdj_le⟩
      split_ifs with hdj_ok
      · simp only [ResolvedWire.eval]
        obtain ⟨_, hval⟩ := hinv.1 ⟨j, hj⟩ hsp.2.1 hdj1 hdj_le
        dsimp only at hval
        rw [hval]
      · exact absurd hcond hdj_ok
    · rename_i srcs ws th hgate
      have hdj1 : 1 ≤ (tc0Depths C.gates).getD j 0 := by
        rw [tc0Depths_getD C.gates j hj, hgate]
        simp [tc0GateDepth]
      have hcond : 1 ≤ (tc0Depths C.gates).getD j 0 ∧ (tc0Depths C.gates).getD j 0 ≤ D :=
        ⟨hdj1, hdj_le⟩
      split_ifs with hdj_ok
      · simp only [ResolvedWire.eval]
        obtain ⟨_, hval⟩ := hinv.1 ⟨j, hj⟩ hsp.2.1 hdj1 hdj_le
        dsimp only at hval
        rw [hval]
      · exact absurd hcond hdj_ok
    · rename_i s' hgate
      have hnot := hsp.2.1
      rw [List.getElem?_eq_getElem hj, hgate] at hnot
      exact False.elim hnot
  apply Bool.eq_iff_iff.mpr
  unfold RealThreshCircuit.eval tc0CircuitToReal
  dsimp only
  rw [RealLTF.eval_eq_true_iff, realLTFFromResolvedPairs_fires]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero, hres_eval]
  cases C.eval x <;> norm_num [bitReal]

/-- Every language in `PNP.ThresholdAndNaturalProofsFrontier.InTC0` belongs to `InRealTC0`. -/
theorem inTC0_implies_inRealTC0 {L : Word → Bool} (h : InTC0 L) : InRealTC0 L := by
  rcases h with ⟨D, A, k, C, hwf, hvc, hdep, hlen, _, hev⟩
  refine ⟨D, D * A + 1, k, fun n => ?_⟩
  let R := tc0CircuitToReal (C n) (hwf n) n D (hvc n)
  have hsp := tc0CircuitToReal_spec (C n) (hwf n) n D (hvc n) (hdep n)
  have hpow : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  refine ⟨R, ?_, fun x hx => by rw [hsp.2 x, hev n x hx]⟩
  rw [hsp.1]
  calc D * (C n).gates.length + 1
      ≤ D * (A * (n + 2) ^ k) + (n + 2) ^ k :=
        Nat.add_le_add (Nat.mul_le_mul_left D (hlen n)) hpow
    _ = (D * A + 1) * (n + 2) ^ k := by ring

/-- **Exact `TC^0` Weight-Invariance Theorem (`tc0_weight_invariance_iff`):**
constant-depth real-weighted threshold circuits (`InRealTC0`), polynomial-weight integer threshold
circuits (`InHatTC0`), pure unweighted majority circuits (`InUnweightedMajTC0`), and the published
`PNP.ThresholdAndNaturalProofsFrontier.InTC0` circuit class all compute the exact same languages. -/
theorem tc0_weight_invariance_iff (L : Word → Bool) :
    (InRealTC0 L ↔ InHatTC0 L) ∧
    (InHatTC0 L ↔ InUnweightedMajTC0 L) ∧
    (InHatTC0 L ↔ InTC0 L) := by
  refine ⟨inRealTC0_iff_inHatTC0 L, inHatTC0_iff_inUnweightedMajTC0 L, ?_⟩
  constructor
  · exact inHatTC0_implies_inTC0
  · intro h
    exact (inRealTC0_iff_inHatTC0 L).mp (inTC0_implies_inRealTC0 h)

/-! ## Section 4: General Discriminator Lemma and `IP_2` Exponential `MAJ ∘ AND` Lower Bound -/

/-- **General Weighted-Majority Discriminator Lemma (HMPST / GHR Lemma 1):**
if an integer threshold gate `top : LTFGate s` over subfunctions `gs : Fin s → BoolVec n → Bool`
computes `f : BoolVec n → Bool`, and `μPos`, `μNeg` are arbitrary probability distributions
supported on `f⁻¹(true)` and `f⁻¹(false)` respectively, then `0 < top.weightSum` and some
subfunction `gs j` achieves distinguishing advantage at least `1 / top.weightSum` between `μPos`
and `μNeg`. -/
theorem weighted_maj_discriminator_lemma {n s : Nat}
    (top : LTFGate s) (gs : Fin s → BoolVec n → Bool) (f : BoolVec n → Bool)
    (hcomp : ∀ x : BoolVec n, top.eval (fun j => gs j x) = f x)
    (μPos μNeg : BoolVec n → ℝ)
    (hPosNN : ∀ x, 0 ≤ μPos x) (hNegNN : ∀ x, 0 ≤ μNeg x)
    (hPosSum : ∑ x : BoolVec n, μPos x = 1) (hNegSum : ∑ x : BoolVec n, μNeg x = 1)
    (hPosSupp : ∀ x, μPos x ≠ 0 → f x = true)
    (hNegSupp : ∀ x, μNeg x ≠ 0 → f x = false) :
    0 < top.weightSum ∧
    ∃ j : Fin s,
      (1 : ℝ) / (top.weightSum : ℝ) ≤
        |(∑ x : BoolVec n, μPos x * bitReal (gs j x)) -
         (∑ x : BoolVec n, μNeg x * bitReal (gs j x))| := by
  have hpos_pt : ∀ x : BoolVec n,
      μPos x * (top.threshold : ℝ) ≤
        μPos x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x)) := by
    intro x
    by_cases hx0 : μPos x = 0
    · simp [hx0]
    · have hfx : f x = true := hPosSupp x hx0
      have hev : top.eval (fun j => gs j x) = true := by rw [hcomp x, hfx]
      unfold LTFGate.eval at hev
      have hle : top.threshold ≤ top.weightedSum (fun j => gs j x) := decide_eq_true_eq.mp hev
      rw [ltfGate_weightedSum_eq_sum] at hle
      have hleR : (top.threshold : ℝ) ≤ ∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x) := by
        have hc : (top.threshold : ℝ) ≤
            ((∑ j : Fin s, top.weights j * bitInt (gs j x) : Int) : ℝ) := by exact_mod_cast hle
        simpa [bitInt_cast_real] using hc
      exact mul_le_mul_of_nonneg_left hleR (hPosNN x)
  have hneg_pt : ∀ x : BoolVec n,
      μNeg x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x)) ≤
        μNeg x * ((top.threshold : ℝ) - 1) := by
    intro x
    by_cases hx0 : μNeg x = 0
    · simp [hx0]
    · have hfx : f x = false := hNegSupp x hx0
      have hev : top.eval (fun j => gs j x) = false := by rw [hcomp x, hfx]
      unfold LTFGate.eval at hev
      have hlt : ¬ (top.threshold ≤ top.weightedSum (fun j => gs j x)) :=
        decide_eq_false_iff_not.mp hev
      have hle : top.weightedSum (fun j => gs j x) ≤ top.threshold - 1 := by omega
      rw [ltfGate_weightedSum_eq_sum] at hle
      have hleR : (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x)) ≤
          (top.threshold : ℝ) - 1 := by
        have hc : ((∑ j : Fin s, top.weights j * bitInt (gs j x) : Int) : ℝ) ≤
            ((top.threshold - 1 : Int) : ℝ) := by exact_mod_cast hle
        simpa [bitInt_cast_real] using hc
      exact mul_le_mul_of_nonneg_left hleR (hNegNN x)
  have hEpos : (top.threshold : ℝ) ≤
      ∑ x : BoolVec n, μPos x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x)) := by
    calc (top.threshold : ℝ)
        = (∑ x : BoolVec n, μPos x) * (top.threshold : ℝ) := by rw [hPosSum, one_mul]
      _ = ∑ x : BoolVec n, μPos x * (top.threshold : ℝ) := Finset.sum_mul ..
      _ ≤ ∑ x : BoolVec n, μPos x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x)) :=
          Finset.sum_le_sum fun x _ => hpos_pt x
  have hEneg : (∑ x : BoolVec n, μNeg x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x))) ≤
      (top.threshold : ℝ) - 1 := by
    calc (∑ x : BoolVec n, μNeg x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x)))
        ≤ ∑ x : BoolVec n, μNeg x * ((top.threshold : ℝ) - 1) :=
          Finset.sum_le_sum fun x _ => hneg_pt x
      _ = (∑ x : BoolVec n, μNeg x) * ((top.threshold : ℝ) - 1) := (Finset.sum_mul ..).symm
      _ = (top.threshold : ℝ) - 1 := by rw [hNegSum, one_mul]
  let Δ : Fin s → ℝ := fun j =>
    (∑ x : BoolVec n, μPos x * bitReal (gs j x)) - (∑ x : BoolVec n, μNeg x * bitReal (gs j x))
  have hswap : ∀ μ : BoolVec n → ℝ,
      (∑ x : BoolVec n, μ x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x))) =
      ∑ j : Fin s, (top.weights j : ℝ) * (∑ x : BoolVec n, μ x * bitReal (gs j x)) := by
    intro μ
    calc ∑ x : BoolVec n, μ x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x))
        = ∑ x : BoolVec n, ∑ j : Fin s, μ x * ((top.weights j : ℝ) * bitReal (gs j x)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
      _ = ∑ j : Fin s, ∑ x : BoolVec n, μ x * ((top.weights j : ℝ) * bitReal (gs j x)) :=
            Finset.sum_comm
      _ = ∑ j : Fin s, (top.weights j : ℝ) * (∑ x : BoolVec n, μ x * bitReal (gs j x)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
  have hgap : (1 : ℝ) ≤ ∑ j : Fin s, ((top.weights j).natAbs : ℝ) * |Δ j| := by
    have hdiff : (1 : ℝ) ≤ ∑ j : Fin s, (top.weights j : ℝ) * Δ j := by
      have h1 : (1 : ℝ) ≤
          (∑ x : BoolVec n, μPos x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x))) -
          (∑ x : BoolVec n, μNeg x * (∑ j : Fin s, (top.weights j : ℝ) * bitReal (gs j x))) := by
        linarith
      rw [hswap μPos, hswap μNeg, ← Finset.sum_sub_distrib] at h1
      have hrew : (∑ j : Fin s,
          ((top.weights j : ℝ) * (∑ x : BoolVec n, μPos x * bitReal (gs j x)) -
           (top.weights j : ℝ) * (∑ x : BoolVec n, μNeg x * bitReal (gs j x)))) =
          ∑ j : Fin s, (top.weights j : ℝ) * Δ j := by
        refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
      rwa [hrew] at h1
    refine le_trans hdiff (Finset.sum_le_sum fun j _ => ?_)
    have habs : |(top.weights j : ℝ)| = ((top.weights j).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    calc (top.weights j : ℝ) * Δ j
        ≤ |(top.weights j : ℝ) * Δ j| := le_abs_self _
      _ = |(top.weights j : ℝ)| * |Δ j| := abs_mul _ _
      _ = ((top.weights j).natAbs : ℝ) * |Δ j| := by rw [habs]
  have hWpos : 0 < top.weightSum := by
    by_contra h0
    have hW0 : top.weightSum = 0 := by omega
    rw [ltfGate_weightSum_eq_sum] at hW0
    have hall0 : ∀ j : Fin s, (top.weights j).natAbs = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff.mp hW0) j (Finset.mem_univ j)
      exact this
    have hsum0 : (∑ j : Fin s, ((top.weights j).natAbs : ℝ) * |Δ j|) = 0 := by
      refine Finset.sum_eq_zero fun j _ => by simp [hall0 j]
    linarith
  refine ⟨hWpos, ?_⟩
  by_contra hnone
  push Not at hnone
  have hWposR : (0 : ℝ) < (top.weightSum : ℝ) := by exact_mod_cast hWpos
  have hex : ∃ j₀ : Fin s, 0 < (top.weights j₀).natAbs := by
    by_contra hall
    push Not at hall
    have hW0 : top.weightSum = 0 := by
      rw [ltfGate_weightSum_eq_sum]
      refine Finset.sum_eq_zero fun j _ => by have := hall j; omega
    omega
  rcases hex with ⟨j₀, hj₀⟩
  have hstrict :
      (∑ j : Fin s, ((top.weights j).natAbs : ℝ) * |Δ j|) <
      ∑ j : Fin s, ((top.weights j).natAbs : ℝ) * ((1 : ℝ) / (top.weightSum : ℝ)) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hnone j)) (Nat.cast_nonneg _)
    · exact mul_lt_mul_of_pos_left (hnone j₀) (by exact_mod_cast hj₀)
  have hsumW :
      (∑ j : Fin s, ((top.weights j).natAbs : ℝ) * ((1 : ℝ) / (top.weightSum : ℝ))) = 1 := by
    rw [← Finset.sum_mul]
    have hcast : (∑ j : Fin s, ((top.weights j).natAbs : ℝ)) = (top.weightSum : ℝ) := by
      rw [ltfGate_weightSum_eq_sum]
      push_cast
      rfl
    rw [hcast]
    field_simp [ne_of_gt hWposR]
  linarith

/-- Specialization of the discriminator lemma to an unweighted majority gate `u : UnweightedMajGate s`. -/
theorem unweighted_maj_discriminator_lemma {n s : Nat}
    (u : UnweightedMajGate s) (gs : Fin s → BoolVec n → Bool) (f : BoolVec n → Bool)
    (hcomp : ∀ x : BoolVec n, u.eval (fun j => gs j x) = f x)
    (μPos μNeg : BoolVec n → ℝ)
    (hPosNN : ∀ x, 0 ≤ μPos x) (hNegNN : ∀ x, 0 ≤ μNeg x)
    (hPosSum : ∑ x : BoolVec n, μPos x = 1) (hNegSum : ∑ x : BoolVec n, μNeg x = 1)
    (hPosSupp : ∀ x, μPos x ≠ 0 → f x = true)
    (hNegSupp : ∀ x, μNeg x ≠ 0 → f x = false) :
    0 < u.wires.length ∧
    ∃ j : Fin s,
      (1 : ℝ) / (u.wires.length : ℝ) ≤
        |(∑ x : BoolVec n, μPos x * bitReal (gs j x)) -
         (∑ x : BoolVec n, μNeg x * bitReal (gs j x))| := by
  have hcomp' : ∀ x : BoolVec n, u.toLTFGate.eval (fun j => gs j x) = f x := fun x => by
    rw [unweightedMaj_to_ltfGate, hcomp x]
  obtain ⟨hWpos, j, hj⟩ :=
    weighted_maj_discriminator_lemma u.toLTFGate gs f hcomp' μPos μNeg
      hPosNN hNegNN hPosSum hNegSum hPosSupp hNegSupp
  have hWle : u.toLTFGate.weightSum ≤ u.wires.length := (unweightedMaj_to_ltfGate_weights u).1
  have hlenPos : 0 < u.wires.length := lt_of_lt_of_le hWpos hWle
  refine ⟨hlenPos, j, le_trans ?_ hj⟩
  have hWposR : (0 : ℝ) < (u.toLTFGate.weightSum : ℝ) := by exact_mod_cast hWpos
  have hWleR : (u.toLTFGate.weightSum : ℝ) ≤ (u.wires.length : ℝ) := by exact_mod_cast hWle
  exact one_div_le_one_div_of_le hWposR hWleR

/-- An unbounded-fan-in conjunction (`AND`) gate over signed input literals and constants. -/
structure ANDLitGate (n : Nat) where
  -- Conjoined literals and constants.
  lits : List (MajLit n)

/-- Evaluate an `ANDLitGate n` on `x`: returns `true` iff every literal evaluates to `true`. -/
def ANDLitGate.eval {n : Nat} (g : ANDLitGate n) (x : BoolVec n) : Bool :=
  g.lits.all (fun l => l.eval x)

/-- A fan-in-`≤ k` conjunction gate (`AND_k`). -/
structure ANDkGate (n k : Nat) where
  -- Underlying literal conjunction.
  gate : ANDLitGate n
  -- Fan-in bound `≤ k`.
  fanin_le : gate.lits.length ≤ k

/-- Evaluate an `ANDkGate n k` on `x`. -/
def ANDkGate.eval {n k : Nat} (g : ANDkGate n k) (x : BoolVec n) : Bool :=
  g.gate.eval x

/-- Every `ANDLitGate (2 * n)` factors as a combinatorial rectangle `A x && B y` on concatenated
words `x ++ y` of length `n + n`. -/
theorem andLitGate_rectangle_factor {n : Nat} (g : ANDLitGate (2 * n)) :
    ∃ (A B : Word → Bool), ∀ (x y : Word), x.length = n → y.length = n →
      g.eval (wordAssignment (m := 2 * n) (x ++ y)) = (A x && B y) := by
  let litLeft : MajLit (2 * n) → Word → Bool
    | .const b, _ => b
    | .pos i, x => if i.val < n then OracleCircuit.lookup x i.val else true
    | .neg i, x => if i.val < n then !(OracleCircuit.lookup x i.val) else true
  let litRight : MajLit (2 * n) → Word → Bool
    | .const _, _ => true
    | .pos i, y => if i.val < n then true else OracleCircuit.lookup y (i.val - n)
    | .neg i, y => if i.val < n then true else !(OracleCircuit.lookup y (i.val - n))
  refine ⟨fun x => g.lits.all (fun l => litLeft l x),
    fun y => g.lits.all (fun l => litRight l y), fun x y hx _ => ?_⟩
  unfold ANDLitGate.eval
  have hsingle : ∀ l : MajLit (2 * n),
      l.eval (wordAssignment (m := 2 * n) (x ++ y)) = (litLeft l x && litRight l y) := by
    intro l
    cases l with
    | const b => simp [MajLit.eval, litLeft, litRight]
    | pos i =>
      simp only [MajLit.eval, litLeft, litRight, wordAssignment, OracleCircuit.lookup]
      by_cases hlt : i.val < n
      · simp only [hlt, ↓reduceIte, Bool.and_true]
        rw [List.getElem?_append_left (by omega)]
      · simp only [hlt, ↓reduceIte, Bool.true_and]
        rw [List.getElem?_append_right (by omega), hx]
    | neg i =>
      simp only [MajLit.eval, litLeft, litRight, wordAssignment, OracleCircuit.lookup]
      by_cases hlt : i.val < n
      · simp only [hlt, ↓reduceIte, Bool.and_true]
        rw [List.getElem?_append_left (by omega)]
      · simp only [hlt, ↓reduceIte, Bool.true_and]
        rw [List.getElem?_append_right (by omega), hx]
  have hall : ∀ l : List (MajLit (2 * n)),
      l.all (fun a => a.eval (wordAssignment (m := 2 * n) (x ++ y))) =
        (l.all (fun a => litLeft a x) && l.all (fun a => litRight a y)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.all_cons, hsingle a, ih]
      cases litLeft a x <;> cases litRight a y <;>
        cases rest.all (fun a => litLeft a x) <;> cases rest.all (fun a => litRight a y) <;> rfl
  exact hall g.lits

/-- Binary inner product mod 2 on `BoolVec (2 * n)`, agreeing with `ip2 x y` on `x ++ y`. -/
def ip2Vec (n : Nat) (z : BoolVec (2 * n)) : Bool :=
  ip2 (List.ofFn fun i : Fin n => z ⟨i.val, by omega⟩)
      (List.ofFn fun j : Fin n => z ⟨n + j.val, by omega⟩)

/-- `ip2Vec n (wordAssignment (x ++ y)) = ip2 x y` for all `x, y ∈ {0, 1}^n`. -/
theorem ip2Vec_wordAssignment_append {n : Nat} {x y : Word} (hx : x.length = n) (hy : y.length = n) :
    ip2Vec n (wordAssignment (m := 2 * n) (x ++ y)) = ip2 x y := by
  unfold ip2Vec
  have hL : (List.ofFn fun i : Fin n => wordAssignment (m := 2 * n) (x ++ y) ⟨i.val, by omega⟩) = x := by
    apply List.ext_getElem
    · simp [hx]
    · intro k h1 h2
      simp only [List.getElem_ofFn, wordAssignment, OracleCircuit.lookup]
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem h2]
      rfl
  have hR : (List.ofFn fun j : Fin n => wordAssignment (m := 2 * n) (x ++ y) ⟨n + j.val, by omega⟩) = y := by
    apply List.ext_getElem
    · simp [hy]
    · intro k h1 h2
      simp only [List.getElem_ofFn, wordAssignment, OracleCircuit.lookup]
      rw [List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem h2]
      rfl
  rw [hL, hR]

/-- Sum over `BoolVec n` equals `intSum` over `wordsOfLen n`. -/
private theorem sum_boolVec_eq_intSum_wordsOfLen (n : Nat) (f : BoolVec n → Int) :
    (∑ x : BoolVec n, f x) = intSum (wordsOfLen n) (fun w => f (wordAssignment w)) := by
  induction n with
  | zero =>
    have huniq : (∑ x : BoolVec 0, f x) = f (wordAssignment []) := by
      have hsub : ∀ x : BoolVec 0, x = wordAssignment [] := fun x => funext fun i => Fin.elim0 i
      rw [Finset.sum_eq_single (wordAssignment [])]
      · intro x _ hne; exact absurd (hsub x) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [huniq]
    simp [wordsOfLen, intSum_cons, intSum_nil]
  | succ n ih =>
    have hsplit :
        (∑ x : BoolVec (n + 1), f x) =
          (∑ y : BoolVec n, f (Fin.cons false y)) + (∑ y : BoolVec n, f (Fin.cons true y)) := by
      let e : Bool × BoolVec n ≃ BoolVec (n + 1) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun x => (x 0, fun i => x i.succ)
          left_inv := fun p => by
            apply Prod.ext
            · simp
            · funext i; simp
          right_inv := fun x => by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp }
      rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only [e]
      rw [add_comm]
      rfl
    rw [hsplit, ih (fun y => f (Fin.cons false y)), ih (fun y => f (Fin.cons true y))]
    simp only [wordsOfLen, intSum_append]
    have hmap : ∀ (b : Bool),
        intSum ((wordsOfLen n).map (b :: ·)) (fun w => f (wordAssignment w)) =
          intSum (wordsOfLen n) (fun w => f (Fin.cons b (wordAssignment w))) := by
      intro b
      have hgen : ∀ l : List Word,
          intSum (l.map (b :: ·)) (fun w => f (wordAssignment w)) =
            intSum l (fun w => f (Fin.cons b (wordAssignment w))) := by
        intro l
        induction l with
        | nil => rfl
        | cons w rest ihl =>
          simp only [List.map_cons, intSum_cons, ihl]
          congr 2
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j; rfl
      exact hgen (wordsOfLen n)
    rw [hmap false, hmap true]

/-- Sum over `BoolVec (2 * n)` equals the double `intSum` over `wordsOfLen n × wordsOfLen n`. -/
private theorem sum_boolVec_two_mul_eq_intSum (n : Nat) (F : BoolVec (2 * n) → Int) :
    (∑ z : BoolVec (2 * n), F z) =
      intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n)
        (fun y => F (wordAssignment (m := 2 * n) (x ++ y)))) := by
  let e : BoolVec n × BoolVec n ≃ BoolVec (2 * n) :=
    { toFun := fun p => fun i =>
        if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
      invFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨n + j.val, by omega⟩)
      left_inv := fun p => by
        ext i
        · simp [i.isLt]
        · have hge : ¬ (n + i.val < n) := by omega
          have hsub : n + i.val - n = i.val := by omega
          simp [hge, hsub]
      right_inv := fun z => by
        funext i
        dsimp only
        split_ifs with hi
        · rfl
        · congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  rw [sum_boolVec_eq_intSum_wordsOfLen n (fun u => ∑ v : BoolVec n, F (e (u, v)))]
  refine intSum_congr fun x hx => ?_
  have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
  rw [sum_boolVec_eq_intSum_wordsOfLen n (fun v => F (e (wordAssignment x, v)))]
  refine intSum_congr fun y hy => ?_
  congr 1
  funext i
  change (if h : i.val < n then wordAssignment x ⟨i.val, h⟩
      else wordAssignment y ⟨i.val - n, by omega⟩) = wordAssignment (m := 2 * n) (x ++ y) i
  split_ifs with hi
  · unfold wordAssignment OracleCircuit.lookup
    rw [List.getElem?_append_left (by omega)]
  · unfold wordAssignment OracleCircuit.lookup
    rw [List.getElem?_append_right (by omega), hxlen]

/-- **Exponential `MAJ ∘ AND` Weight Lower Bound for `IP_2` (`ip2_maj_and_weight_exp_lb`):**
every depth-2 circuit consisting of a weighted threshold gate `top : LTFGate s` over `s` arbitrary
literal-conjunction gates `bottom : Fin s → ANDLitGate (2 * n)` computing `IP_2` on `2 * n` bits
(`1 ≤ n`) requires exponential `L¹` top weight `2 ^ (n / 2) ≤ 8 * top.weightSum`. -/
theorem ip2_maj_and_weight_exp_lb {n s : Nat} (hn : 1 ≤ n)
    (top : LTFGate s) (bottom : Fin s → ANDLitGate (2 * n))
    (hcomp : ∀ z : BoolVec (2 * n), top.eval (fun j => (bottom j).eval z) = ip2Vec n z) :
    2 ^ (n / 2) ≤ 8 * top.weightSum := by
  let P : Nat := (Finset.univ.filter fun z : BoolVec (2 * n) => ip2Vec n z = true).card
  let Q : Nat := (Finset.univ.filter fun z : BoolVec (2 * n) => ip2Vec n z = false).card
  have hPplusQ : P + Q = 2 ^ (2 * n) := by
    have h1 : P + Q = Fintype.card (BoolVec (2 * n)) := by
      have hdisj : Disjoint
          (Finset.univ.filter fun z : BoolVec (2 * n) => ip2Vec n z = true)
          (Finset.univ.filter fun z : BoolVec (2 * n) => ip2Vec n z = false) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        rw [Finset.mem_filter] at h1 h2
        rw [h1.2] at h2
        cases h2.2
      have hunion :
          (Finset.univ.filter fun z : BoolVec (2 * n) => ip2Vec n z = true) ∪
          (Finset.univ.filter fun z : BoolVec (2 * n) => ip2Vec n z = false) = Finset.univ := by
        ext z
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases ip2Vec n z <;> simp
      dsimp only [P, Q]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    rw [h1]
    simp
  have hQsubP : (Q : Int) - (P : Int) = ((2 ^ n : Nat) : Int) := by
    have hsum : (∑ z : BoolVec (2 * n), (if ip2Vec n z then (-1 : Int) else 1)) =
        ((2 ^ n : Nat) : Int) := by
      rw [sum_boolVec_two_mul_eq_intSum]
      have hcongr :
          intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n)
            (fun y => if ip2Vec n (wordAssignment (m := 2 * n) (x ++ y)) then (-1 : Int) else 1)) =
          intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => hadamardEntry x y)) := by
        refine intSum_congr fun x hx => intSum_congr fun y hy => ?_
        rw [ip2Vec_wordAssignment_append ((mem_wordsOfLen_iff n x).mp hx)
          ((mem_wordsOfLen_iff n y).mp hy)]
        rfl
      rw [hcongr, hadamard_total_sum n]
    have hcard :
        (∑ z : BoolVec (2 * n), (if ip2Vec n z then (-1 : Int) else 1)) = (Q : Int) - (P : Int) := by
      have hpt : ∀ z : BoolVec (2 * n),
          (if ip2Vec n z then (-1 : Int) else 1) =
          (if ip2Vec n z = false then (1 : Int) else 0) - (if ip2Vec n z = true then (1 : Int) else 0) := by
        intro z; cases ip2Vec n z <;> decide
      rw [Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_sub_distrib]
      simp [P, Q]
    rw [← hcard, hsum]
  have h2pow_split : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    have : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  have hnpow_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  have hP_eq : P = 2 ^ (2 * n - 1) - 2 ^ (n - 1) := by omega
  have hQ_eq : Q = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by omega
  have hPpos : 0 < P := by
    have hlt : 2 ^ (n - 1) < 2 ^ (2 * n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hQpos : 0 < Q := by
    have : 0 < 2 ^ (2 * n - 1) := Nat.pow_pos (by decide)
    omega
  have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  let μPos : BoolVec (2 * n) → ℝ := fun z => if ip2Vec n z = true then (1 : ℝ) / (P : ℝ) else 0
  let μNeg : BoolVec (2 * n) → ℝ := fun z => if ip2Vec n z = false then (1 : ℝ) / (Q : ℝ) else 0
  have hPosNN : ∀ z, 0 ≤ μPos z := fun z => by
    dsimp only [μPos]; split_ifs <;> positivity
  have hNegNN : ∀ z, 0 ≤ μNeg z := fun z => by
    dsimp only [μNeg]; split_ifs <;> positivity
  have hPosSum : ∑ z : BoolVec (2 * n), μPos z = 1 := by
    dsimp only [μPos]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (P : ℝ) * (1 / (P : ℝ)) = 1
    field_simp [ne_of_gt hPposR]
  have hNegSum : ∑ z : BoolVec (2 * n), μNeg z = 1 := by
    dsimp only [μNeg]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (Q : ℝ) * (1 / (Q : ℝ)) = 1
    field_simp [ne_of_gt hQposR]
  have hPosSupp : ∀ z, μPos z ≠ 0 → ip2Vec n z = true := by
    intro z hz
    dsimp only [μPos] at hz
    split_ifs at hz with h
    · exact h
    · exact absurd rfl hz
  have hNegSupp : ∀ z, μNeg z ≠ 0 → ip2Vec n z = false := by
    intro z hz
    dsimp only [μNeg] at hz
    split_ifs at hz with h
    · exact h
    · exact absurd rfl hz
  obtain ⟨hWpos, j, hj⟩ :=
    weighted_maj_discriminator_lemma top (fun k z => (bottom k).eval z) (ip2Vec n)
      hcomp μPos μNeg hPosNN hNegNN hPosSum hNegSum hPosSupp hNegSupp
  let rPos : Nat :=
    (Finset.univ.filter fun z : BoolVec (2 * n) => (bottom j).eval z = true ∧ ip2Vec n z = true).card
  let rNeg : Nat :=
    (Finset.univ.filter fun z : BoolVec (2 * n) => (bottom j).eval z = true ∧ ip2Vec n z = false).card
  have hEpos_j : (∑ z : BoolVec (2 * n), μPos z * bitReal ((bottom j).eval z)) =
      (rPos : ℝ) / (P : ℝ) := by
    have hpt : ∀ z : BoolVec (2 * n),
        μPos z * bitReal ((bottom j).eval z) =
        if (bottom j).eval z = true ∧ ip2Vec n z = true then (1 : ℝ) / (P : ℝ) else 0 := by
      intro z
      dsimp only [μPos]
      cases (bottom j).eval z <;> cases ip2Vec n z <;> simp [bitReal]
    rw [Finset.sum_congr rfl (fun z _ => hpt z), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (rPos : ℝ) * (1 / (P : ℝ)) = (rPos : ℝ) / (P : ℝ)
    ring
  have hEneg_j : (∑ z : BoolVec (2 * n), μNeg z * bitReal ((bottom j).eval z)) =
      (rNeg : ℝ) / (Q : ℝ) := by
    have hpt : ∀ z : BoolVec (2 * n),
        μNeg z * bitReal ((bottom j).eval z) =
        if (bottom j).eval z = true ∧ ip2Vec n z = false then (1 : ℝ) / (Q : ℝ) else 0 := by
      intro z
      dsimp only [μNeg]
      cases (bottom j).eval z <;> cases ip2Vec n z <;> simp [bitReal]
    rw [Finset.sum_congr rfl (fun z _ => hpt z), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (rNeg : ℝ) * (1 / (Q : ℝ)) = (rNeg : ℝ) / (Q : ℝ)
    ring
  rw [hEpos_j, hEneg_j] at hj
  obtain ⟨A, B, hAB⟩ := andLitGate_rectangle_factor (bottom j)
  let S : Int := intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n)
    (fun y => if A x && B y then hadamardEntry x y else 0))
  have hS_eq : S = (rNeg : Int) - (rPos : Int) := by
    have hsum :
        (∑ z : BoolVec (2 * n),
          if (bottom j).eval z then (if ip2Vec n z then (-1 : Int) else 1) else 0) = S := by
      rw [sum_boolVec_two_mul_eq_intSum]
      refine intSum_congr fun x hx => intSum_congr fun y hy => ?_
      have hxlen := (mem_wordsOfLen_iff n x).mp hx
      have hylen := (mem_wordsOfLen_iff n y).mp hy
      rw [hAB x y hxlen hylen, ip2Vec_wordAssignment_append hxlen hylen]
      rfl
    have hcard :
        (∑ z : BoolVec (2 * n),
          if (bottom j).eval z then (if ip2Vec n z then (-1 : Int) else 1) else 0) =
        (rNeg : Int) - (rPos : Int) := by
      have hpt : ∀ z : BoolVec (2 * n),
          (if (bottom j).eval z then (if ip2Vec n z then (-1 : Int) else 1) else 0) =
          (if (bottom j).eval z = true ∧ ip2Vec n z = false then (1 : Int) else 0) -
          (if (bottom j).eval z = true ∧ ip2Vec n z = true then (1 : Int) else 0) := by
        intro z; cases (bottom j).eval z <;> cases ip2Vec n z <;> decide
      rw [Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_sub_distrib]
      simp [rPos, rNeg]
    rw [← hsum, hcard]
  have hLindsey : S * S ≤ ((2 ^ (3 * n) : Nat) : Int) := lindsey_lemma_ip2_bool n A B
  have hrSum : rPos + rNeg ≤ 2 ^ (2 * n) := by
    have h1 : rPos ≤ P := Finset.card_le_card (fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.2)
    have h2 : rNeg ≤ Q := Finset.card_le_card (fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.2)
    omega
  -- Clear denominators in `1 / W ≤ |rPos / P - rNeg / Q|`.
  have hWposR : (0 : ℝ) < (top.weightSum : ℝ) := by exact_mod_cast hWpos
  have hPQ_R : (P : ℝ) * (Q : ℝ) ≤ (top.weightSum : ℝ) * |(rPos : ℝ) * (Q : ℝ) - (rNeg : ℝ) * (P : ℝ)| := by
    have hdiff : (rPos : ℝ) / (P : ℝ) - (rNeg : ℝ) / (Q : ℝ) =
        ((rPos : ℝ) * (Q : ℝ) - (rNeg : ℝ) * (P : ℝ)) / ((P : ℝ) * (Q : ℝ)) := by
      field_simp [ne_of_gt hPposR, ne_of_gt hQposR]
    rw [hdiff, abs_div, abs_of_pos (mul_pos hPposR hQposR)] at hj
    have h1 : (1 : ℝ) * ((P : ℝ) * (Q : ℝ)) ≤
        (|(rPos : ℝ) * (Q : ℝ) - (rNeg : ℝ) * (P : ℝ)| / ((P : ℝ) * (Q : ℝ))) *
          ((top.weightSum : ℝ) * ((P : ℝ) * (Q : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right hj (le_of_lt (mul_pos hWposR (mul_pos hPposR hQposR)))
      have hL : (1 : ℝ) / (top.weightSum : ℝ) * ((top.weightSum : ℝ) * ((P : ℝ) * (Q : ℝ))) =
          1 * ((P : ℝ) * (Q : ℝ)) := by field_simp [ne_of_gt hWposR]
      linarith
    have hR : (|(rPos : ℝ) * (Q : ℝ) - (rNeg : ℝ) * (P : ℝ)| / ((P : ℝ) * (Q : ℝ))) *
        ((top.weightSum : ℝ) * ((P : ℝ) * (Q : ℝ))) =
        (top.weightSum : ℝ) * |(rPos : ℝ) * (Q : ℝ) - (rNeg : ℝ) * (P : ℝ)| := by
      field_simp [ne_of_gt (mul_pos hPposR hQposR)]
    linarith
  -- Convert to pure integers!
  have hPQ_Z :
      ((P : Int) * (Q : Int)) ≤
        (top.weightSum : Int) * |((rPos : Int) * (Q : Int) - (rNeg : Int) * (P : Int))| := by
    have hcast : (((P : Int) * (Q : Int) : Int) : ℝ) ≤
        (((top.weightSum : Int) * |((rPos : Int) * (Q : Int) - (rNeg : Int) * (P : Int))| : Int) : ℝ) := by
      push_cast
      exact hPQ_R
    exact_mod_cast hcast
  -- Express `rPos * Q - rNeg * P` via `S = rNeg - rPos` and `rPos + rNeg`.
  have hnum_id :
      (rPos : Int) * (Q : Int) - (rNeg : Int) * (P : Int) =
        -((2 ^ (2 * n - 1) : Nat) : Int) * S + ((2 ^ (n - 1) : Nat) : Int) * ((rPos : Int) + (rNeg : Int)) := by
    have hPint : (P : Int) = ((2 ^ (2 * n - 1) : Nat) : Int) - ((2 ^ (n - 1) : Nat) : Int) := by
      have hle : 2 ^ (n - 1) ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hQint : (Q : Int) = ((2 ^ (2 * n - 1) : Nat) : Int) + ((2 ^ (n - 1) : Nat) : Int) := by
      omega
    rw [hPint, hQint, hS_eq]
    ring
  have habs_le :
      |(rPos : Int) * (Q : Int) - (rNeg : Int) * (P : Int)| ≤
        ((2 ^ (2 * n - 1) : Nat) : Int) * (|S| + ((2 ^ n : Nat) : Int)) := by
    rw [hnum_id]
    have htri := abs_add_le
      (-((2 ^ (2 * n - 1) : Nat) : Int) * S)
      (((2 ^ (n - 1) : Nat) : Int) * ((rPos : Int) + (rNeg : Int)))
    have h1 : |-((2 ^ (2 * n - 1) : Nat) : Int) * S| = ((2 ^ (2 * n - 1) : Nat) : Int) * |S| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    have h2 : |((2 ^ (n - 1) : Nat) : Int) * ((rPos : Int) + (rNeg : Int))| ≤
        ((2 ^ (2 * n - 1) : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (by positivity))]
      have hpowEq : 2 ^ (n - 1) * 2 ^ (2 * n) = 2 ^ (2 * n - 1) * 2 ^ n := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have hmul : ((2 ^ (n - 1) : Nat) : Int) * ((rPos : Int) + (rNeg : Int)) ≤
          ((2 ^ (n - 1) : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hrSum) (Int.natCast_nonneg _)
      have hpowZ : ((2 ^ (n - 1) : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int) =
          ((2 ^ (2 * n - 1) : Nat) : Int) * ((2 ^ n : Nat) : Int) := by exact_mod_cast hpowEq
      linarith
    linarith
  have hPQ_bound :
      ((2 ^ (2 * n - 1) : Nat) : Int) * ((2 ^ (2 * n - 1) : Nat) : Int) ≤
        2 * ((P : Int) * (Q : Int)) := by
    have hPQ_id : 2 * (P * Q) = 2 ^ (2 * n - 1) * (2 ^ (2 * n) - 1) := by
      have h1 : P * Q = (2 ^ (2 * n - 1)) ^ 2 - (2 ^ (n - 1)) ^ 2 := by
        rw [hP_eq, hQ_eq]
        have hle : 2 ^ (n - 1) ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hle2 : (2 ^ (n - 1)) ^ 2 ≤ (2 ^ (2 * n - 1)) ^ 2 := Nat.pow_le_pow_left hle 2
        zify [hle, hle2]
        ring
      have hsq1 : 2 * (2 ^ (2 * n - 1)) ^ 2 = 2 ^ (2 * n - 1) * 2 ^ (2 * n) := by
        calc 2 * (2 ^ (2 * n - 1)) ^ 2
            = 2 ^ (2 * n - 1) * (2 * 2 ^ (2 * n - 1)) := by ring
          _ = 2 ^ (2 * n - 1) * 2 ^ (2 * n) := by rw [← h2pow_split]
      have hsq2 : 2 * (2 ^ (n - 1)) ^ 2 = 2 ^ (2 * n - 1) := by
        rw [sq, ← Nat.pow_add]
        have : 2 * 2 ^ (n - 1 + (n - 1)) = 2 ^ (n - 1 + (n - 1) + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [this]
        congr 1; omega
      have hle2 : (2 ^ (n - 1)) ^ 2 ≤ (2 ^ (2 * n - 1)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 2
      have h2n1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by decide)
      zify [hle2, h2n1] at h1 hsq1 hsq2 ⊢
      linarith
    have hhalf : 2 ^ (2 * n - 1) ≤ 2 ^ (2 * n) - 1 := by
      have hpos : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hnat : 2 ^ (2 * n - 1) * 2 ^ (2 * n - 1) ≤ 2 * (P * Q) := by
      rw [hPQ_id]
      exact Nat.mul_le_mul_left _ hhalf
    exact_mod_cast hnat
  have hmain_lin :
      ((2 ^ (2 * n - 1) : Nat) : Int) ≤
        2 * (top.weightSum : Int) * (|S| + ((2 ^ n : Nat) : Int)) := by
    have hstep1 :
        ((2 ^ (2 * n - 1) : Nat) : Int) * ((2 ^ (2 * n - 1) : Nat) : Int) ≤
          ((2 ^ (2 * n - 1) : Nat) : Int) *
            (2 * (top.weightSum : Int) * (|S| + ((2 ^ n : Nat) : Int))) := by
      have hmul2 : 2 * ((P : Int) * (Q : Int)) ≤
          2 * ((top.weightSum : Int) *
            (((2 ^ (2 * n - 1) : Nat) : Int) * (|S| + ((2 ^ n : Nat) : Int)))) := by
        have h1 := le_trans hPQ_Z (mul_le_mul_of_nonneg_left habs_le (Int.natCast_nonneg _))
        linarith
      linarith
    have hpos : (0 : Int) < ((2 ^ (2 * n - 1) : Nat) : Int) := by
      exact_mod_cast (Nat.pow_pos (a := 2) (n := 2 * n - 1) (by decide))
    exact le_of_mul_le_mul_left hstep1 hpos
  -- Square both sides!
  have hsq :
      (((2 ^ (2 * n - 1) : Nat) : Int)) ^ 2 ≤
        (2 * (top.weightSum : Int) * (|S| + ((2 ^ n : Nat) : Int))) ^ 2 := by
    have hnn : (0 : Int) ≤ ((2 ^ (2 * n - 1) : Nat) : Int) := Int.natCast_nonneg _
    rw [sq, sq]
    exact mul_self_le_mul_self hnn hmain_lin
  have habs_sq : (|S| + ((2 ^ n : Nat) : Int)) ^ 2 ≤ 4 * ((2 ^ (3 * n) : Nat) : Int) := by
    have h2n_le : ((2 ^ (2 * n) : Nat) : Int) ≤ ((2 ^ (3 * n) : Nat) : Int) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    have hsq2n : (((2 ^ n : Nat) : Int)) ^ 2 = ((2 ^ (2 * n) : Nat) : Int) := by
      have : (2 ^ n) ^ 2 = 2 ^ (2 * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
      exact_mod_cast this
    have hSsq : |S| ^ 2 = S * S := by rw [sq_abs, sq]
    have h2ab : (|S| + ((2 ^ n : Nat) : Int)) ^ 2 ≤ 2 * |S| ^ 2 + 2 * (((2 ^ n : Nat) : Int)) ^ 2 := by
      have hnn := sq_nonneg (|S| - ((2 ^ n : Nat) : Int))
      linarith
    linarith
  have hsq_rhs :
      (2 * (top.weightSum : Int) * (|S| + ((2 ^ n : Nat) : Int))) ^ 2 ≤
        16 * ((top.weightSum : Int) ^ 2) * ((2 ^ (3 * n) : Nat) : Int) := by
    have hrew : (2 * (top.weightSum : Int) * (|S| + ((2 ^ n : Nat) : Int))) ^ 2 =
        4 * (top.weightSum : Int) ^ 2 * (|S| + ((2 ^ n : Nat) : Int)) ^ 2 := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left habs_sq (show (0 : Int) ≤ 4 * (top.weightSum : Int) ^ 2 by positivity)
    linarith
  have hcomb : (((2 ^ (2 * n - 1) : Nat) : Int)) ^ 2 ≤
      16 * ((top.weightSum : Int) ^ 2) * ((2 ^ (3 * n) : Nat) : Int) :=
    le_trans hsq hsq_rhs
  have hcomb_nat : (2 ^ (2 * n - 1)) ^ 2 ≤ 16 * top.weightSum ^ 2 * 2 ^ (3 * n) := by
    exact_mod_cast hcomb
  -- Deduce `2 ^ (n / 2) ≤ 8 * top.weightSum` cleanly for all `1 ≤ n`.
  by_cases hn2 : n ≤ 2
  · have hpow_le : 2 ^ (n / 2) ≤ 2 := by
      have : n / 2 ≤ 1 := by omega
      exact le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)
    omega
  · have hpow_lhs : (2 ^ (n / 2)) ^ 2 * 2 ^ (3 * n) ≤ 4 * (2 ^ (2 * n - 1)) ^ 2 := by
      have h1 : (2 ^ (n / 2)) ^ 2 * 2 ^ (3 * n) = 2 ^ (2 * (n / 2) + 3 * n) := by
        rw [← Nat.pow_mul, Nat.mul_comm (n / 2) 2, ← Nat.pow_add]
      have h2 : 4 * (2 ^ (2 * n - 1)) ^ 2 = 2 ^ (2 * (2 * n - 1) + 2) := by
        rw [← Nat.pow_mul, Nat.mul_comm (2 * n - 1) 2, show (4 : Nat) = 2 ^ 2 by rfl,
          Nat.mul_comm (2 ^ 2), ← Nat.pow_add]
      rw [h1, h2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hmul4 : (2 ^ (n / 2)) ^ 2 * 2 ^ (3 * n) ≤ (8 * top.weightSum) ^ 2 * 2 ^ (3 * n) := by
      calc (2 ^ (n / 2)) ^ 2 * 2 ^ (3 * n)
          ≤ 4 * (2 ^ (2 * n - 1)) ^ 2 := hpow_lhs
        _ ≤ 4 * (16 * top.weightSum ^ 2 * 2 ^ (3 * n)) := Nat.mul_le_mul_left 4 hcomb_nat
        _ = (8 * top.weightSum) ^ 2 * 2 ^ (3 * n) := by ring
    have hsq_final : (2 ^ (n / 2)) ^ 2 ≤ (8 * top.weightSum) ^ 2 :=
      Nat.le_of_mul_le_mul_right hmul4 (Nat.pow_pos (by decide))
    exact nat_sq_le_iff hsq_final

/-- **Exponential Unweighted `MAJ ∘ AND` Lower Bound for `IP_2` (`ip2_unweighted_maj_and_exp_lb`):**
every unweighted majority gate `u : UnweightedMajGate s` over `s` arbitrary literal-conjunction
gates computing `IP_2` on `2 * n` bits (`1 ≤ n`) requires `2 ^ (n / 2) ≤ 8 * u.wires.length`. -/
theorem ip2_unweighted_maj_and_exp_lb {n s : Nat} (hn : 1 ≤ n)
    (u : UnweightedMajGate s) (bottom : Fin s → ANDLitGate (2 * n))
    (hcomp : ∀ z : BoolVec (2 * n), u.eval (fun j => (bottom j).eval z) = ip2Vec n z) :
    2 ^ (n / 2) ≤ 8 * u.wires.length := by
  have hcomp' : ∀ z : BoolVec (2 * n), u.toLTFGate.eval (fun j => (bottom j).eval z) = ip2Vec n z :=
    fun z => by rw [unweightedMaj_to_ltfGate, hcomp z]
  have h1 := ip2_maj_and_weight_exp_lb hn u.toLTFGate bottom hcomp'
  have h2 := (unweightedMaj_to_ltfGate_weights u).1
  omega

/-- **Exponential `MAJ ∘ AND_k` Lower Bound for `IP_2` (`ip2_unweighted_maj_andk_exp_lb`):**
specialization of `ip2_unweighted_maj_and_exp_lb` to fan-in-`≤ k` bottom conjunctions. -/
theorem ip2_unweighted_maj_andk_exp_lb {n k s : Nat} (hn : 1 ≤ n)
    (u : UnweightedMajGate s) (bottom : Fin s → ANDkGate (2 * n) k)
    (hcomp : ∀ z : BoolVec (2 * n), u.eval (fun j => (bottom j).eval z) = ip2Vec n z) :
    2 ^ (n / 2) ≤ 8 * u.wires.length :=
  ip2_unweighted_maj_and_exp_lb hn u (fun j => (bottom j).gate) hcomp

/-- Contrast between the exponential `MAJ ∘ AND` lower bound for `IP_2` and the published depth-3
`TC^0` upper bound `ip2_in_TC0_depth3` from `PNP.ThresholdAndNaturalProofsFrontier`. -/
theorem ip2_maj_and_lb_vs_depth3_tc0_ub (n : Nat) (hn : 1 ≤ n) :
    (∀ (s : Nat) (u : UnweightedMajGate s) (bottom : Fin s → ANDLitGate (2 * n)),
      (∀ z : BoolVec (2 * n), u.eval (fun j => (bottom j).eval z) = ip2Vec n z) →
      2 ^ (n / 2) ≤ 8 * u.wires.length) ∧
    ((ip2TC0Depth3Circuit (2 * n)).WellFormed ∧ (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
        (ip2TC0Depth3Circuit (2 * n)).eval (x ++ y) = ip2 x y) := by
  refine ⟨fun s u bottom hcomp => ip2_unweighted_maj_and_exp_lb hn u bottom hcomp, ?_⟩
  have h3 := ip2_in_TC0_depth3 (2 * n)
  refine ⟨h3.1, h3.2.2.1, fun x hx y hy => ?_⟩
  have hxlen := (mem_wordsOfLen_iff n x).mp hx
  have hylen := (mem_wordsOfLen_iff n y).mp hy
  have hlen : (x ++ y).length = 2 * n := by rw [List.length_append, hxlen, hylen]; omega
  rw [h3.2.2.2.2.2 (x ++ y) hlen, ip2Word_append_eq hxlen hylen]

end PNP.GHRThresholdDepthHierarchyTheorem


