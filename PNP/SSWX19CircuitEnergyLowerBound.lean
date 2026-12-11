/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SSWX19BooleanEnergyCore
import PNP.SSWX19DecisionTreeEnergyUB
import PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
import PNP.BBCMWQuantumVsDetQueryTheorem

/-!
# Boolean Circuit Energy Lower Bounds & Polynomial Equivalences (`SSWX19` §4.1)

This module formalizes Theorems 5, 6, and Corollary 1 from Section 4.1 of Sun, Sun, Wu, and Xia
(*COCOON '19* / *J. Comb. Optim. '22*, `arXiv:1810.03811`, `doi:10.48550/arXiv.1810.03811`):

1. **`[SSWX19-E3]` Quadratic Decision-Tree Depth Upper Bound (`sswx19_thm5_dt_le_ec_sq`):**
   - Proves `detDepth f ≤ (energyComplexity f + 1) ^ 2` for every total Boolean function
     `f : Assignment n → Bool`.
   - Normalizes an energy-optimal circuit `C₀` to `C = normalizeRemark1 C₀` (yielding `Remark1Valid`,
     `ConstClean`, `C.energy ≤ EC(f)`, and `C.negCount ≤ EC(f)` via `lemma2_remark1_negCount_le_energy`).
   - Inducts on `C.negCount`: in the base case (`C.IsMonotone`), `lemma1_monotone_reach_energy_lb`
     bounds the essential variable set `S` by `S.card ≤ EC(C) + 1`; in the recursive step, selects
     the topological-first `¬`-gate `k₀`, proves all gates strictly below `k₀` evaluate to `true` on
     `1^n`, bounds `I = reachableInputs C src` by `I.card ≤ EC(C) + 1`, and queries `I` to invoke
     `simplifyWithSubst_negCount_lt_of_reachable_subst`, eliminating `k₀` dynamically.
2. **Logarithmic Non-Degenerate Lower Bound (`sswx19_thm6_log_n_le_two_ec`):**
   - Constructs the bounded fan-in backward cone `stepCone` of size `≤ 2 ^ d` and proves that for
     any `NonDegenerate f` (`n ≥ 2`), taking `d = Nat.clog 2 n - 1` (`2 ^ d < n`) yields an input
     bit outside `stepCone C d C.out` whose witness edge `(x, flipBit x i)` flips at least
     `Nat.clog 2 n` distinct inner gates, establishing `Nat.clog 2 n ≤ 2 * energyComplexity f`.
3. **Full Polynomial Equivalences (`sswx19_cor1_poly_equivalences`):**
   - Proves `bs_le_detDepth`, `cert_le_detDepth`, `sens_le_detDepth`, and `exactDeg_le_detDepth`,
     and composes Theorems 1 and 5 directly with live `ABKRT21` (`huang_exactDeg_le_spectralSens_sq`,
     `midrijanis_detDepth_le_bs_mul_exactDeg`) and `BBCMW` theorems (`0` external black-boxes).
-/

namespace PNP.SSWX19CircuitEnergyLowerBound

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn HasDTDepth)
open PNP.CriticalBlockSensitivityCore (flipBlock BlocksDisjoint HasSensitiveBlocks queried
  card_queried_le eval_eq_of_agree sensitive_block_meets_queried)
open PNP.BBCMWQuantumQueryPolyCore (bitVal DegLe ExactDegLe exactDeg exactDegLe_exactDeg
  exactDeg_le exactDeg_le_n degLe_const degLe_bit degLe_not_bit DegLe.add DegLe.mul
  DegLe.congr DegLe.mono_deg)
open PNP.BBCMWBlockSensitivityDegreeCore (bs bs_le_n bs_le_exactDeg_sq hasSensitiveBlocks_bs)
open PNP.BBCMWQuantumVsDetQueryTheorem (detDepth hasDTDepth_detDepth detDepth_le hasDTDepth_n
  hasDTDepth_const hasDTDepth_mono hasDTDepth_congr hasDTDepth_querySet cert hasCertBound_cert
  cert_le cert_le_bs_sq sensAt_le_sens sens_le_bs)
open PNP.SpectralSensitivityAdv1EquivCore (spectralSens maxSens spectralSens_le_maxSens)
open PNP.ABKRT21ApproxDegQuarticAndReadOnceCore (huang_exactDeg_le_spectralSens_sq
  midrijanis_detDepth_le_bs_mul_exactDeg)
open PNP.SSWX19BooleanEnergyCore
open PNP.SSWX19DecisionTreeEnergyUB (sswx19_thm1_energy_le_dt_sq)

/-! ## Section 1: `[SSWX19-E3]` Theorem 5 — `D(f) ≤ (EC(f) + 1)²` -/

private theorem eval_eq_of_irrel {n : Nat} (f : Assignment n → Bool) (S : Finset (Fin n))
    (hirr : ∀ i ∉ S, ∀ z : Assignment n, f (flipBit z i) = f z) :
    ∀ (m : Nat) (x y : Assignment n),
      (Finset.univ.filter fun i : Fin n => x i ≠ y i).card ≤ m →
      (∀ i ∈ S, x i = y i) → f x = f y
  | 0, x, y, hm, _ => by
      have heq : x = y := funext fun i => by
        by_contra hne
        have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n => x j ≠ y j).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      rw [heq]
  | m + 1, x, y, hm, hS => by
      by_cases h0 : (Finset.univ.filter fun i : Fin n => x i ≠ y i).card = 0
      · exact eval_eq_of_irrel f S hirr 0 x y h0.le hS
      · have hne : (Finset.univ.filter fun i : Fin n => x i ≠ y i).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨i, hi⟩ := hne
        have hxy : x i ≠ y i := (Finset.mem_filter.mp hi).2
        have hiS : i ∉ S := fun him => hxy (hS i him)
        let x' := flipBit x i
        have hcard_lt : (Finset.univ.filter fun j : Fin n => x' j ≠ y j).card ≤ m := by
          have hsub : (Finset.univ.filter fun j : Fin n => x' j ≠ y j) ⊆
              (Finset.univ.filter fun j : Fin n => x j ≠ y j).erase i := by
            intro j hj
            have hjne : x' j ≠ y j := (Finset.mem_filter.mp hj).2
            by_cases hji : j = i
            · subst hji
              have hflip : x' j = !(x j) := by simp [x', flipBit]
              have hy : y j = !(x j) := by
                cases hx : x j <;> cases hy' : y j <;> simp_all
              exact absurd (hflip.trans hy.symm) hjne
            · have hxj : x' j = x j := by simp [x', flipBit, hji]
              exact Finset.mem_erase.mpr
                ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj ▸ hjne⟩⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hi]; omega)
        have hS' : ∀ j ∈ S, x' j = y j := fun j hj => by
          have hji : j ≠ i := fun h => hiS (h ▸ hj)
          simp only [x', flipBit, hji, ↓reduceIte]; exact hS j hj
        exact (hirr i hiS x).symm.trans (eval_eq_of_irrel f S hirr m x' y hcard_lt hS')

private theorem evalWire_allTrue_lt {n k₀ : Nat} {C : StdCircuit n} (hwf : C.WellFormed)
    (hcf : C.ConstFree) (hmin : ∀ j, j < k₀ → (hj : j < C.gates.length) → C.gates[j].isNot = false) :
    ∀ w < n + k₀, w < n + C.gates.length → C.evalWire (fun _ => true) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw_k hw_bd
      by_cases hwn : w < n
      · exact C.evalWire_input _ hwn
      · have hj : w - n < C.gates.length := by omega
        have hw_eq : w = n + (w - n) := by omega
        rw [hw_eq]
        have hbw := hwf.2 ⟨w - n, hj⟩
        change C.gates[w - n].inputsLt (n + (w - n)) = true at hbw
        have hnc : C.gates[w - n].isConst = false := hcf _ (List.getElem_mem hj)
        have hnm : C.gates[w - n].isNot = false := hmin (w - n) (by omega) hj
        cases hg : C.gates[w - n] with
        | const _ => rw [hg] at hnc; simp [StdGateOp.isConst] at hnc
        | not _ => rw [hg] at hnm; simp [StdGateOp.isNot] at hnm
        | and l r =>
            rw [hg] at hbw
            simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            rw [C.evalWire_and hwf _ hj hg,
              ih l (by omega) (by omega) (by omega),
              ih r (by omega) (by omega) (by omega)]
            rfl
        | or l r =>
            rw [hg] at hbw
            simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            rw [C.evalWire_or hwf _ hj hg,
              ih l (by omega) (by omega) (by omega)]
            rfl

/-- Constructive inductive query-depth bound for `Remark1Valid` and `ConstClean` circuits:
`HasDTDepth C.eval ((k + 1) * (E + 1))` whenever `C.energy ≤ E` and `C.negCount ≤ k`. -/
theorem dtDepth_circuit_le_of_remark1 {n : Nat} :
    ∀ (k E : Nat) (C : StdCircuit n),
      C.WellFormed → C.Remark1Valid → C.ConstClean →
      C.energy ≤ E → C.negCount ≤ k →
      HasDTDepth C.eval ((k + 1) * (E + 1))
  | 0, E, C, hwf, _, _, he, hneg => by
      have hneg0 : C.negCount = 0 := Nat.eq_zero_of_le_zero hneg
      have hmon : C.IsMonotone := by
        intro g hg
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
        rw [C.negCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hneg0
        have hn := hneg0 ⟨idx, hidx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
        cases hgn : C.gates[idx] <;> simp [StdGateOp.isNot] at hn ⊢
        · rw [hgn] at hn; simp at hn
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
        ∃ x : Assignment n, C.eval (flipBit x i) ≠ C.eval x
      have hdep : DependsOnVars C.eval S := fun i hi => (Finset.mem_filter.mp hi).2
      have hlb : S.card - 1 ≤ C.energy := lemma1_monotone_reach_energy_lb hwf hmon S hdep
      have hS_le : S.card ≤ E + 1 := by omega
      have hirr : ∀ i ∉ S, ∀ z : Assignment n, C.eval (flipBit z i) = C.eval z := fun i hi z => by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hne⟩⟩)
      have hdtS : HasDTDepth C.eval S.card := by
        have hq := hasDTDepth_querySet S (d := 0) (f := C.eval) fun a =>
          hasDTDepth_const fun x y => by
            refine eval_eq_of_irrel C.eval S hirr n _ _ (by
              have : (Finset.univ.filter fun i : Fin n =>
                  BBCMWBlockSensitivityDegreeCore.overwrite x S a i ≠
                    BBCMWBlockSensitivityDegreeCore.overwrite y S a i).card ≤
                  (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              simpa using this) fun i hi => by
                simp [BBCMWBlockSensitivityDegreeCore.overwrite, hi]
        simpa using hq
      exact hasDTDepth_mono hdtS (by simpa [Nat.add_zero, Nat.one_mul] using hS_le)
  | k + 1, E, C, hwf, hr1, hcc, he, hneg => by
      by_cases hk : C.negCount ≤ k
      · exact hasDTDepth_mono (dtDepth_circuit_le_of_remark1 k E C hwf hr1 hcc he hk)
          (Nat.mul_le_mul_right _ (Nat.le_succ (k + 1)))
      · have hneg_pos : 0 < C.negCount := by omega
        have hcf : C.ConstFree := by
          rcases hcc with ⟨b, hgs, _⟩ | hcf
          · simp [StdCircuit.negCount, hgs, StdGateOp.isNot] at hneg_pos
          · exact hcf
        have hex_not : ∃ m : Nat, ∃ _hm : m < C.gates.length, C.gates[m].isNot = true := by
          by_contra hno
          push Not at hno
          have h0 : C.negCount = 0 := by
            rw [C.negCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro j hj
            have hjn : C.gates[j].isNot = true := (Finset.mem_filter.mp hj).2
            exact absurd hjn (hno j.val j.isLt)
          omega
        classical
        let k₀val := Nat.find hex_not
        have hk0_spec := Nat.find_spec hex_not
        let k₀ : Fin C.gates.length := ⟨k₀val, hk0_spec.1⟩
        have hk0_not : C.gates[k₀].isNot = true := hk0_spec.2
        have hk0_min : ∀ j, j < k₀.val → (hj : j < C.gates.length) → C.gates[j].isNot = false := by
          intro j hj hjl
          have hnot : ¬ (∃ h : j < C.gates.length, C.gates[j].isNot = true) :=
            Nat.find_min hex_not hj
          cases hn : C.gates[j].isNot
          · rfl
          · exact absurd ⟨hjl, hn⟩ hnot
        cases hg0 : C.gates[k₀] with
        | const _ | and _ _ | or _ _ => rw [hg0] at hk0_not; cases hk0_not
        | not src =>
            have hbw0 := hwf.2 k₀
            change C.gates[k₀].inputsLt (n + k₀.val) = true at hbw0
            rw [hg0] at hbw0
            simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw0
            let I := reachableInputs C src
            have hI_le : I.card ≤ E + 1 := by
              have hreach_lt : ∀ w ∈ reachableWires C src, w < n + k₀.val :=
                reachableWires_lt hwf hbw0
              have hall_true := evalWire_allTrue_lt hwf hcf hk0_min
              have hgates_le :
                  (Finset.univ.filter fun j : Fin C.gates.length =>
                    n + j.val ∈ reachableWires C src ∧ C.gates[j].isInnerGate = true).card ≤
                  C.energyOn (fun _ => true) := by
                rw [C.energyOn_eq_card]
                refine Finset.card_le_card fun j hj => ?_
                rcases Finset.mem_filter.mp hj with ⟨_, hmem, hinner⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinner,
                  hall_true (n + j.val) (hreach_lt _ hmem) (by have := j.isLt; omega)⟩
              have hcard : I.card ≤ (Finset.univ.filter fun j : Fin C.gates.length =>
                  n + j.val ∈ reachableWires C src ∧ C.gates[j].isInnerGate = true).card + 1 :=
                card_reachableInputs_le_inner_succ hwf (by omega)
              exact hcard.trans (Nat.add_le_add_right
                (hgates_le.trans ((C.energyOn_le_energy _).trans he)) 1)
            have hdt_sub : ∀ a : Assignment n,
                HasDTDepth (fun x => C.eval (BBCMWBlockSensitivityDegreeCore.overwrite x I a))
                  ((k + 1) * (E + 1)) := by
              intro a
              let subst : Fin n → Option Bool := fun i => if i ∈ I then some (a i) else none
              let C' := simplifyWithSubst subst C
              have hs := simplifyWithSubst_spec subst hwf
              have he' : C'.energy ≤ E := C'.energy_le_of_forall fun x => (hs.2.2.2.2.2.1 x).trans he
              have hreach_sub : ∀ i : Fin n, i.val ∈ reachableWires C src → subst i ≠ none :=
                fun i hi => by
                  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
                  simp [subst, hiI]
              have hneg' : C'.negCount ≤ k := by
                have hlt : C'.negCount < C.negCount :=
                  simplifyWithSubst_negCount_lt_of_reachable_subst subst hwf hg0 hreach_sub
                omega
              have ih := dtDepth_circuit_le_of_remark1 k E C' hs.1 hs.2.1 hs.2.2.1 he' hneg'
              refine hasDTDepth_congr ih fun x => ?_
              rw [hs.2.2.2.1 x]
              congr 1
              funext i
              by_cases hi : i ∈ I <;>
                simp [subst, hi, BBCMWBlockSensitivityDegreeCore.overwrite]
            have htot := hasDTDepth_querySet I hdt_sub
            exact hasDTDepth_mono htot (by
              have : (k + 1 + 1) * (E + 1) = (E + 1) + (k + 1) * (E + 1) := by ring
              omega)

/-- **`[SSWX19-E3]` Theorem 5 (`sswx19_thm5_dt_le_ec_sq`):**
Every total Boolean function `f : Assignment n → Bool` satisfies
`detDepth f ≤ (energyComplexity f + 1) ^ 2`. -/
theorem sswx19_thm5_dt_le_ec_sq {n : Nat} (f : Assignment n → Bool) :
    detDepth f ≤ (energyComplexity f + 1) ^ 2 := by
  obtain ⟨C₀, hwf₀, hc₀, he₀⟩ := exists_circuit_energyComplexity f
  let C := normalizeRemark1 C₀
  have hn := normalizeRemark1_spec hwf₀
  have he : C.energy ≤ energyComplexity f :=
    (C.energy_le_of_forall fun x => hn.2.2.2.2.2.1 x).trans he₀
  have hneg : C.negCount ≤ energyComplexity f :=
    (lemma2_remark1_negCount_le_energy hn.1 hn.2.1 hn.2.2.1).2.trans he
  have hdt := dtDepth_circuit_le_of_remark1 (energyComplexity f) (energyComplexity f) C
    hn.1 hn.2.1 hn.2.2.1 he hneg
  have hdt_f : HasDTDepth f ((energyComplexity f + 1) ^ 2) :=
    hasDTDepth_congr (by simpa only [sq] using hdt) fun x => (hn.2.2.2.1 x).trans (hc₀ x)
  exact detDepth_le hdt_f

/-! ## Section 2: `Theorem 6` — Logarithmic Energy Lower Bound for Non-Degenerate Functions -/

/-- Bounded fan-in backward cone of wires within `k` gate hops of wire `w` in `C`. -/
def stepCone {n : Nat} (C : StdCircuit n) : Nat → Nat → Finset Nat
  | 0, w => {w}
  | k + 1, w =>
      if h : n ≤ w ∧ w - n < C.gates.length then
        (C.gates[w - n]'h.2).inputFinset.biUnion (stepCone C k)
      else {w}

private theorem card_stepCone_le {n : Nat} (C : StdCircuit n) :
    ∀ (k w : Nat), (stepCone C k w).card ≤ 2 ^ k
  | 0, w => by simp [stepCone]
  | k + 1, w => by
      dsimp only [stepCone]
      split_ifs with h
      · have ih : ∀ u ∈ (C.gates[w - n]'h.2).inputFinset, (stepCone C k u).card ≤ 2 ^ k :=
          fun u _ => card_stepCone_le C k u
        have hinp : (C.gates[w - n]'h.2).inputFinset.card ≤ 2 := by
          cases (C.gates[w - n]'h.2) <;> simp [StdGateOp.inputFinset]
          · exact Finset.card_le_two
          · exact Finset.card_le_two
        calc ((C.gates[w - n]'h.2).inputFinset.biUnion (stepCone C k)).card
            ≤ ∑ u ∈ (C.gates[w - n]'h.2).inputFinset, (stepCone C k u).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ (C.gates[w - n]'h.2).inputFinset, 2 ^ k :=
                Finset.sum_le_sum ih
          _ = (C.gates[w - n]'h.2).inputFinset.card * 2 ^ k := by simp
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_right _ hinp
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      · simpa using Nat.one_le_pow (k + 1) 2 (by decide)

private theorem exists_flipGates_of_not_mem_stepCone {n : Nat} {C : StdCircuit n}
    (hwf : C.WellFormed) (hcf : C.ConstFree) (x : Assignment n) (i : Fin n) :
    ∀ (k w : Nat), w < n + C.gates.length →
      C.evalWire x w ≠ C.evalWire (flipBit x i) w →
      i.val ∉ stepCone C k w →
      ∃ S : Finset (Fin C.gates.length),
        k + 1 ≤ S.card ∧
        ∀ j ∈ S, n + j.val ≤ w ∧ C.evalWire x (n + j.val) ≠ C.evalWire (flipBit x i) (n + j.val)
  | 0, w, hw_bd, hne, hnot => by
      by_cases hwn : w < n
      · have hne_wi : w ≠ i.val := fun h => hnot (by simp [stepCone, h])
        rw [C.evalWire_input x hwn, C.evalWire_input (flipBit x i) hwn] at hne
        have hfin : (⟨w, hwn⟩ : Fin n) ≠ i := fun h => hne_wi (congrArg Fin.val h)
        simp [flipBit, hfin] at hne
      · have hj : w - n < C.gates.length := by omega
        have hw_eq : w = n + (w - n) := by omega
        refine ⟨{⟨w - n, hj⟩}, by simp, fun j hj' => ?_⟩
        simp only [Finset.mem_singleton] at hj'
        subst hj'
        exact ⟨by dsimp only; omega, hw_eq ▸ hne⟩
  | k + 1, w, hw_bd, hne, hnot => by
      by_cases hwn : w < n
      · have hne_wi : w ≠ i.val := fun h => hnot (by
          subst h; dsimp only [stepCone]
          split_ifs with hc <;> [omega; exact Finset.mem_singleton_self _])
        rw [C.evalWire_input x hwn, C.evalWire_input (flipBit x i) hwn] at hne
        have hfin : (⟨w, hwn⟩ : Fin n) ≠ i := fun h => hne_wi (congrArg Fin.val h)
        simp [flipBit, hfin] at hne
      · have hj : w - n < C.gates.length := by omega
        have hw_eq : w = n + (w - n) := by omega
        have hcond : n ≤ w ∧ w - n < C.gates.length := ⟨by omega, hj⟩
        have hnot' : ∀ u ∈ C.gates[w - n].inputFinset, i.val ∉ stepCone C k u := by
          intro u hu hm
          apply hnot
          dsimp only [stepCone]
          simp only [hcond]
          exact Finset.mem_biUnion.mpr ⟨u, hu, hm⟩
        have hbw := hwf.2 ⟨w - n, hj⟩
        change C.gates[w - n].inputsLt (n + (w - n)) = true at hbw
        have hnc : C.gates[w - n].isConst = false := hcf _ (List.getElem_mem hj)
        have hdiff_inp : ∃ u ∈ C.gates[w - n].inputFinset,
            C.evalWire x u ≠ C.evalWire (flipBit x i) u := by
          by_contra hsame
          push Not at hsame
          apply hne
          rw [hw_eq]
          cases hg : C.gates[w - n] with
          | const _ => rw [hg] at hnc; simp [StdGateOp.isConst] at hnc
          | not s =>
              have hs := hsame s (by rw [hg]; simp [StdGateOp.inputFinset])
              rw [C.evalWire_not hwf x hj hg, C.evalWire_not hwf (flipBit x i) hj hg, hs]
          | and l r =>
              have hl := hsame l (by rw [hg]; simp [StdGateOp.inputFinset])
              have hr := hsame r (by rw [hg]; simp [StdGateOp.inputFinset])
              rw [C.evalWire_and hwf x hj hg, C.evalWire_and hwf (flipBit x i) hj hg, hl, hr]
          | or l r =>
              have hl := hsame l (by rw [hg]; simp [StdGateOp.inputFinset])
              have hr := hsame r (by rw [hg]; simp [StdGateOp.inputFinset])
              rw [C.evalWire_or hwf x hj hg, C.evalWire_or hwf (flipBit x i) hj hg, hl, hr]
        obtain ⟨u, hu_mem, hu_ne⟩ := hdiff_inp
        have hu_lt : u < n + (w - n) := by
          cases hg : C.gates[w - n] <;> rw [hg] at hbw hu_mem
          · simp [StdGateOp.inputFinset] at hu_mem
          · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            simp only [StdGateOp.inputFinset, Finset.mem_singleton] at hu_mem
            subst hu_mem; exact hbw
          · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
            rcases hu_mem with rfl | rfl <;> [exact hbw.1; exact hbw.2]
          · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
            rcases hu_mem with rfl | rfl <;> [exact hbw.1; exact hbw.2]
        obtain ⟨S', hS'_card, hS'_bd⟩ := exists_flipGates_of_not_mem_stepCone hwf hcf x i k u
          (by omega) hu_ne (hnot' u hu_mem)
        have hj_not_mem : ⟨w - n, hj⟩ ∉ S' := fun hm => by
          have := (hS'_bd _ hm).1
          dsimp only at this
          omega
        refine ⟨insert ⟨w - n, hj⟩ S', ?_, fun m hm => ?_⟩
        · rw [Finset.card_insert_of_notMem hj_not_mem]; omega
        · rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact ⟨by dsimp only; omega, hw_eq ▸ hne⟩
          · have hm_bd := hS'_bd m hm'
            exact ⟨by omega, hm_bd.2⟩

/-- **`SSWX19` Theorem 6 (`sswx19_thm6_log_n_le_two_ec`):**
Every non-degenerate Boolean function `f : Assignment n → Bool` satisfies
`Nat.clog 2 n ≤ 2 * energyComplexity f`. -/
theorem sswx19_thm6_log_n_le_two_ec {n : Nat} {f : Assignment n → Bool}
    (hnd : NonDegenerate f) :
    Nat.clog 2 n ≤ 2 * energyComplexity f := by
  by_cases hn1 : n ≤ 1
  · have hc0 : Nat.clog 2 n = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using hn1))
    rw [hc0]; exact Nat.zero_le _
  · have hn2 : 2 ≤ n := by omega
    have hclog_pos : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hle : Nat.clog 2 n ≤ 0 := by omega
      have hn_le := (Nat.clog_le_iff_le_pow (by decide)).mp hle
      omega
    let d := Nat.clog 2 n - 1
    have hd_pow : 2 ^ d < n := by
      by_contra hle
      have hn_le : n ≤ 2 ^ d := Nat.le_of_not_lt hle
      have hcd := (Nat.clog_le_iff_le_pow (by decide)).mpr hn_le
      omega
    obtain ⟨C₀, hwf₀, hc₀, he₀⟩ := exists_circuit_energyComplexity f
    let C := simplifyConstFold C₀
    have hs := simplifyWithSubst_spec (fun _ => none) hwf₀
    have hwf : C.WellFormed := hs.1
    have hc : C.Computes f := fun x => by
      have h1 := hs.2.2.2.1 x
      dsimp only [C, simplifyConstFold] at h1 ⊢
      rw [h1]; exact hc₀ x
    have he : C.energy ≤ energyComplexity f :=
      (C.energy_le_of_forall fun x => hs.2.2.2.2.2.1 x).trans he₀
    have hcf : C.ConstFree := by
      rcases hs.2.2.1 with ⟨b, hgs, hout⟩ | hcf
      · exfalso
        let i0 : Fin n := ⟨0, by omega⟩
        obtain ⟨x, hx⟩ := hnd i0 (Finset.mem_univ i0)
        rw [← hc (flipBit x i0), ← hc x] at hx
        dsimp only [StdCircuit.eval] at hx
        change C.gates = [.const b] at hgs
        change C.out = n at hout
        have hce : ∀ y, C.evalWire y C.out = b := fun y => by
          rw [hout]
          change C.evalWire y (n + 0) = b
          exact C.evalWire_const y (j := 0) (by simp [hgs]) (by simp [hgs])
        rw [hce (flipBit x i0), hce x] at hx
        exact hx rfl
      · exact hcf
    have hex_out : ∃ i : Fin n, i.val ∉ stepCone C d C.out := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.image (Fin.val : Fin n → Nat) ⊆ stepCone C d C.out := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact hall i
      have hcard := (Finset.card_le_card hsub).trans (card_stepCone_le C d C.out)
      rw [Finset.card_image_of_injective Finset.univ Fin.val_injective,
        Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨i, hi_not⟩ := hex_out
    obtain ⟨x, hx⟩ := hnd i (Finset.mem_univ i)
    rw [← hc (flipBit x i), ← hc x] at hx
    obtain ⟨S, hS_card, hS_diff⟩ :=
      exists_flipGates_of_not_mem_stepCone hwf hcf x i d C.out hwf.1 hx.symm hi_not
    let Sx := S.filter fun j => C.evalWire x (n + j.val) = true
    let Sy := S.filter fun j => C.evalWire (flipBit x i) (n + j.val) = true
    have hcov : S ⊆ Sx ∪ Sy := by
      intro j hj
      have hdiff := (hS_diff j hj).2
      cases hxval : C.evalWire x (n + j.val)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by
          cases hyval : C.evalWire (flipBit x i) (n + j.val) <;> simp_all⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hxval⟩)
    have hinner : ∀ j : Fin C.gates.length, C.gates[j].isInnerGate = true := fun j => by
      have hnc := hcf _ (List.getElem_mem j.isLt)
      change C.gates[j.val].isInnerGate = true
      cases hg : C.gates[j.val] with
      | const _ => rw [hg] at hnc; simp [StdGateOp.isConst] at hnc
      | not _ | and _ _ | or _ _ => rfl
    have hSx_le : Sx.card ≤ C.energyOn x := by
      rw [C.energyOn_eq_card]
      exact Finset.card_le_card fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinner j, (Finset.mem_filter.mp hj).2⟩
    have hSy_le : Sy.card ≤ C.energyOn (flipBit x i) := by
      rw [C.energyOn_eq_card]
      exact Finset.card_le_card fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinner j, (Finset.mem_filter.mp hj).2⟩
    have hcard_union : S.card ≤ Sx.card + Sy.card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le Sx Sy)
    have hsum_ec : S.card ≤ 2 * C.energy :=
      hcard_union.trans
        ((Nat.add_le_add (hSx_le.trans (C.energyOn_le_energy x))
          (hSy_le.trans (C.energyOn_le_energy (flipBit x i)))).trans (by omega))
    have hclog_eq : Nat.clog 2 n = d + 1 := by omega
    omega

/-! ## Section 3: Corollary 1 — Full Polynomial Equivalences with Standard Query Measures -/

/-- `bs f ≤ detDepth f` for every total Boolean function `f : Assignment n → Bool`. -/
theorem bs_le_detDepth {n : Nat} (f : Assignment n → Bool) : bs f ≤ detDepth f := by
  classical
  obtain ⟨t, ht_dep, ht_eval⟩ := hasDTDepth_detDepth f
  obtain ⟨x, B, hdisj, hsens⟩ := hasSensitiveBlocks_bs f
  have hmeet : ∀ i : Fin (bs f), ∃ q ∈ B i, q ∈ queried t x := fun i =>
    sensitive_block_meets_queried t x (B i) (by rw [ht_eval, ht_eval]; exact hsens i)
  choose g hgB hgQ using hmeet
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hdis := hdisj i j hne
    exact (Finset.disjoint_left.mp hdis) (hgB i) (hij ▸ hgB j)
  calc bs f = (Finset.univ.image g).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (queried t x).card := Finset.card_le_card fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
        exact hgQ i
    _ ≤ dtDepth t := card_queried_le t x
    _ ≤ detDepth f := ht_dep

/-- `cert f ≤ detDepth f` for every total Boolean function `f : Assignment n → Bool`. -/
theorem cert_le_detDepth {n : Nat} (f : Assignment n → Bool) : cert f ≤ detDepth f := by
  obtain ⟨t, ht_dep, ht_eval⟩ := hasDTDepth_detDepth f
  refine cert_le fun x => ⟨queried t x, fun y hy => ?_, (card_queried_le t x).trans ht_dep⟩
  rw [← ht_eval y, ← ht_eval x]
  exact eval_eq_of_agree t x y hy

/-- `sens f ≤ detDepth f` for every total Boolean function `f : Assignment n → Bool`. -/
theorem sens_le_detDepth {n : Nat} (f : Assignment n → Bool) :
    PNP.BBCMWQuantumVsDetQueryTheorem.sens f ≤ detDepth f :=
  (sens_le_bs f).trans (bs_le_detDepth f)

/-- A Boolean decision tree `t` has multilinear polynomial degree at most `dtDepth t`. -/
private theorem degLe_of_queryDT {n : Nat} :
    ∀ (t : QueryDT n Bool), DegLe ℝ (fun x => bitVal ℝ (t.eval x)) (dtDepth t)
  | .leaf b => (degLe_const (bitVal ℝ b)).congr fun _ => rfl
  | .branch q k => by
      have hF := (degLe_of_queryDT (k false)).mono_deg
        (Nat.le_max_left (dtDepth (k false)) (dtDepth (k true)))
      have hT := (degLe_of_queryDT (k true)).mono_deg
        (Nat.le_max_right (dtDepth (k false)) (dtDepth (k true)))
      have h0 := (degLe_not_bit (R := ℝ) q).mul hF
      have h1 := (degLe_bit (R := ℝ) q).mul hT
      refine ((h0.add h1).mono_deg ?_).congr fun x => ?_
      · dsimp only [dtDepth]; omega
      · dsimp only [PNP.QueryTFNP.QueryDT.eval]
        cases hxq : x q <;> simp [bitVal]

/-- `exactDeg f ≤ detDepth f` for every total Boolean function `f : Assignment n → Bool`. -/
theorem exactDeg_le_detDepth {n : Nat} (f : Assignment n → Bool) : exactDeg f ≤ detDepth f := by
  obtain ⟨t, ht_dep, ht_eval⟩ := hasDTDepth_detDepth f
  refine exactDeg_le ((degLe_of_queryDT t).mono_deg ht_dep |>.congr fun x => ?_)
  rw [ht_eval x]

/-- Equivalence between `SpectralSensitivityAdv1EquivCore.maxSens` and
`BBCMWQuantumVsDetQueryTheorem.sens`. -/
theorem maxSens_eq_sens {n : Nat} (f : Assignment n → Bool) :
    maxSens f = PNP.BBCMWQuantumVsDetQueryTheorem.sens f := by
  have hflip : ∀ (x : Assignment n) (i : Fin n),
      PNP.SpectralSensitivityAdv1EquivCore.flipBit x i = flipBlock x {i} := fun x i => by
    funext j
    by_cases hji : j = i
    · subst hji; simp [PNP.SpectralSensitivityAdv1EquivCore.flipBit, flipBlock]
    · simp [PNP.SpectralSensitivityAdv1EquivCore.flipBit, flipBlock, hji]
  have hAt : ∀ x : Assignment n,
      PNP.SpectralSensitivityAdv1EquivCore.sensAt f x =
        PNP.BBCMWQuantumVsDetQueryTheorem.sensAt f x := fun x => by
    dsimp only [PNP.SpectralSensitivityAdv1EquivCore.sensAt,
      PNP.BBCMWQuantumVsDetQueryTheorem.sensAt]
    congr 1; ext i; simp [hflip x i]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ => ?_
    rw [hAt x]
    exact sensAt_le_sens f x
  · refine Finset.sup_le fun x _ => ?_
    rw [← hAt x]
    exact Finset.le_sup' (f := fun z => PNP.SpectralSensitivityAdv1EquivCore.sensAt f z)
      (Finset.mem_univ x)

/-- **`SSWX19` Corollary 1 (`sswx19_cor1_poly_equivalences`):**
Packages the constructive polynomial equivalence chain relating circuit energy complexity `EC(f)`
with deterministic decision-tree depth `D(f)`, block sensitivity `bs(f)`, certificate complexity
`C(f)`, multilinear polynomial degree `deg(f)`, sensitivity `s(f)`, and Huang spectral
sensitivity `λ(f)`, wired directly to `ABKRT21` (`huang_exactDeg_le_spectralSens_sq`,
`midrijanis_detDepth_le_bs_mul_exactDeg`) and `BBCMW` theorems (`0` external black-boxes). -/
theorem sswx19_cor1_poly_equivalences {n : Nat} (f : Assignment n → Bool) :
    (detDepth f = 0 → energyComplexity f = 0) ∧
    (0 < detDepth f →
      energyComplexity f ≤ detDepth f * (detDepth f - 1) / 2 + 4 * detDepth f - 2) ∧
    detDepth f ≤ (energyComplexity f + 1) ^ 2 ∧
    bs f ≤ (energyComplexity f + 1) ^ 2 ∧
    cert f ≤ (energyComplexity f + 1) ^ 2 ∧
    exactDeg f ≤ (energyComplexity f + 1) ^ 2 ∧
    PNP.BBCMWQuantumVsDetQueryTheorem.sens f ≤ (energyComplexity f + 1) ^ 2 ∧
    detDepth f ≤ bs f * exactDeg f ∧
    bs f ≤ exactDeg f ^ 2 ∧
    cert f ≤ bs f ^ 2 ∧
    ((exactDeg f : ℝ) ≤ spectralSens f ^ 2) ∧
    spectralSens f ≤ (maxSens f : ℝ) ∧
    (0 < detDepth f →
      energyComplexity f ≤
        (bs f * exactDeg f) * (bs f * exactDeg f - 1) / 2 + 4 * (bs f * exactDeg f) - 2) := by
  have ht1 := sswx19_thm1_energy_le_dt_sq f
  have ht5 := sswx19_thm5_dt_le_ec_sq f
  have hmid := midrijanis_detDepth_le_bs_mul_exactDeg f
  refine ⟨ht1.1, ht1.2, ht5,
    (bs_le_detDepth f).trans ht5,
    (cert_le_detDepth f).trans ht5,
    (exactDeg_le_detDepth f).trans ht5,
    (sens_le_detDepth f).trans ht5,
    hmid, bs_le_exactDeg_sq f, cert_le_bs_sq f,
    huang_exactDeg_le_spectralSens_sq f, spectralSens_le_maxSens f, fun hd => ?_⟩
  have hmono_ub : ∀ a b : Nat, 1 ≤ a → a ≤ b →
      a * (a - 1) / 2 + 4 * a - 2 ≤ b * (b - 1) / 2 + 4 * b - 2 := fun a b ha hab => by
    have hmul : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul hab (by omega)
    have hdiv : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := Nat.div_le_div_right hmul
    omega
  exact (ht1.2 hd).trans (hmono_ub (detDepth f) (bs f * exactDeg f) hd hmid)

end PNP.SSWX19CircuitEnergyLowerBound
