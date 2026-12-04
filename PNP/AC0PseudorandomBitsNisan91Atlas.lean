/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Nisan91AC0DesignCore
import PNP.Nisan91ParityHardnessPRGCore
import PNP.Nisan91AC0UnconditionalPRGTheorem
import PNP.HardnessVsRandomnessNW
import PNP.AC0ParityLowerBound
import PNP.NisanZuckermanExtractorCore
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Nisan (`1991`) `AC⁰` Pseudorandom Bits Capstone Atlas (`AC0PseudorandomBitsNisan91Atlas`)

This capstone module unifies the formalization of Noam Nisan, *Pseudorandom bits for constant
depth circuits*, *Combinatorica* 11(1):63–70, 1991 (`doi:10.1007/bf01375474`) across
`PNP.Nisan91AC0DesignCore`, `PNP.Nisan91ParityHardnessPRGCore`, and
`PNP.Nisan91AC0UnconditionalPRGTheorem`, and builds explicit verified bridges into six published
complexity-theory modules:

1. **Bridge 1 — Nisan–Wigderson Hardness-vs-Randomness (`PNP.HardnessVsRandomnessNW`):**
   - Translates `NisanDesign` to `HardnessVsRandomnessNW.IsNWDesign` (`nisanDesign_to_isNWDesign`),
     proves exact pointwise identity `nisanAC0PRG D = HardnessVsRandomnessNW.nwGen D.sets parityVec`
     (`nisanAC0PRG_eq_nwGen_parity`), and translates `distAdv` into exact `Nat` discrepancy
     `HardnessVsRandomnessNW.DistinguishesWithInvAdv` (`distAdv_lt_inv_not_distinguishesWithInvAdv`,
     `nisan91_unconditional_nw_ac0_prg`).
2. **Bridge 2 — Published `AC⁰` Circuit Compiler & `PARITY ∉ AC⁰` (`PNP.AC0ParityLowerBound`):**
   - Defines `IsPureAC0` (`mod3`-free circuits) and compiles every well-formed `mod3`-free
     `AC0ParityLowerBound.AC0Circuit` into `Nisan91ParityHardnessPRGCore.AC0Circuit m`
     (`compilePublishedAC0`), preserving well-formedness (`compilePublishedAC0_wellFormed`),
     size (`size ≤ C.gates.length`), depth (`depth ≤ C.depth`), and exact pointwise evaluation
     against `HardnessVsRandomnessNW.finVecToWord` (`compilePublishedAC0_eval`).
   - Proves Nisan's unconditional PRG fools every well-formed `mod3`-free
     `AC0ParityLowerBound.AC0Circuit` (`nisan91_fools_published_ac0Circuit`) and unites Håstad
     switching `PARITY ∉ AC⁰` (`nisan91_parity_not_in_published_ac0`) with Razborov–Smolensky's
     `AC0ParityLowerBound.parity_not_in_AC0`.
3. **Bridge 3 — Finite Distributions & Space-Bounded PRG Contrast
   (`PNP.NisanZuckermanExtractorCore`, `PNP.SpaceBoundedPRGNisanZuckermanAtlas`):**
   - Lifts `nisanAC0PRG D` to `NisanZuckermanExtractorCore.Dist (Fin m → Bool)` (`nisanPRGDist`)
     with exact `probEvent` agreement (`probEvent_unifDist_eq_unifProb`,
     `probEvent_nisanPRGDist_eq_genProb`, `nisan91_fools_ac0_in_nzDist`).
   - Contrasts Nisan's unconditional polylog-seed `AC⁰` PRG against Nisan–Zuckerman's
     `O_c(S) → S ^ c` width-`2 ^ S` ROBP PRG from `SpaceBoundedPRGNisanZuckermanAtlas`
     (`nisan91_vs_nisan_zuckerman_prg_contrast`).
4. **Bridge 4 — Natural Proofs & Grand Barrier Synthesis
   (`PNP.NaturalProofsBarrier`, `PNP.GrandBarrierSynthesis`):**
   - Proves `nisan91_prg_hits_ac0_natural_property`: Nisan's unconditional PRG hits a truth table
     satisfying any large useful `AC⁰`-computable natural property (yielding a concrete function
     outside `HasCircuitOfBitSize _ n (S_use n)`).
   - Contrasts Nisan's unconditional `AC⁰` PRG and `AC0ParityLowerBound.ac0_prf_distinguished`
     against Razborov–Rudich's `PRF`-based barrier (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`)
     and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
     (`nisan91_natural_proofs_and_grand_barrier_synthesis`).

## Honest Scope & Modeling Boundaries

- **Seed-length exponents:** The formula-level leaf-DT collapse route achieves explicit seed length
  `t ≤ 4 * ((r + 1) * (32 * r) ^ d) ^ 2 = O_d((log(S · m / ε)) ^ (2 * d + 2))`, while the direct
  depth-`(d + 2)` DAG-circuit composition route achieves Nisan (1991)'s textbook exponent
  `O_d((log(S · m / ε)) ^ (2 * d + 6))`. Both are polylogarithmic for every fixed depth `d`.
- **Circuit class boundary (`AC⁰` vs. `AC⁰[2]`):** As witnessed unconditionally by
  `ac0_mod2_breaks_nisanAC0PRG` and `ac0_mod2_breaks_concreteDesign11`, Nisan's `PARITY`-based PRG
  is broken with exact advantage `1 / 2` by a single depth-`1` `PARITY` gate whenever `t < m`;
  consequently it fools `AC⁰` (`AND`/`OR`/`NOT`) and does not fool `AC⁰[2]`.
- **Subsequent sharpenings:** Braverman (2010)'s proof that polylogarithmic-wise independence fools
  `AC⁰` (`doi:10.1145/1754399.1754401`) and Tal (2017)'s `O((log m) ^ (d + 2))` seed sharpening
  (`doi:10.4230/LIPIcs.CCC.2017.15`) are distinct follow-up developments outside this formalization
  of Nisan (1991).
-/

set_option autoImplicit false

namespace PNP.AC0PseudorandomBitsNisan91Atlas

open scoped BigOperators
open PNP.Nisan91AC0DesignCore
open PNP.Nisan91ParityHardnessPRGCore
open PNP.Nisan91AC0UnconditionalPRGTheorem

/-! ## Section 1: Bridge to `PNP.HardnessVsRandomnessNW` -/

section NWBridge

/-- Every `NisanDesign m t ℓ a` is a `HardnessVsRandomnessNW.IsNWDesign m t ℓ a`. -/
theorem nisanDesign_to_isNWDesign {m t ℓ a : Nat} (D : NisanDesign m t ℓ a) :
    HardnessVsRandomnessNW.IsNWDesign m t ℓ a D.sets :=
  ⟨D.card_eq, D.inter_le⟩

/-- Pointwise identity between `Nisan91AC0DesignCore.finsetElems` and
`HardnessVsRandomnessNW.finsetElems`. -/
theorem finsetElems_eq_nw {t : Nat} (S : Finset (Fin t)) :
    Nisan91AC0DesignCore.finsetElems S = HardnessVsRandomnessNW.finsetElems S := rfl

/-- Pointwise identity between `Nisan91AC0DesignCore.restrictBit` and
`HardnessVsRandomnessNW.restrictBit`. -/
theorem restrictBit_eq_nw {t ℓ : Nat} (S : Finset (Fin t)) (z : Fin t → Bool) :
    Nisan91AC0DesignCore.restrictBit (ℓ := ℓ) S z =
      HardnessVsRandomnessNW.restrictBit (ℓ := ℓ) S z := rfl

/-- Exact pointwise identity: `nisanAC0PRG D` is literally `HardnessVsRandomnessNW.nwGen`
instantiated with `D.sets` and `parityVec`. -/
theorem nisanAC0PRG_eq_nwGen_parity {m t ℓ a : Nat} (D : NisanDesign m t ℓ a) :
    nisanAC0PRG D = HardnessVsRandomnessNW.nwGen D.sets (parityVec (n := ℓ)) := by
  funext z i
  rfl

/-- Exact count equality connecting `HardnessVsRandomnessNW.acceptCount` and `Finset.filter` card. -/
theorem nw_acceptCount_eq_card (n : Nat) (E : (Fin n → Bool) → Bool) :
    HardnessVsRandomnessNW.acceptCount n E =
      (Finset.univ.filter (fun x : Fin n → Bool => E x = true)).card := by
  unfold HardnessVsRandomnessNW.acceptCount
  have hnd : ((HardnessVsRandomnessNW.allFinVecs n).filter E).Nodup :=
    (HardnessVsRandomnessNW.allFinVecs_nodup n).filter E
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp [HardnessVsRandomnessNW.mem_allFinVecs]

/-- Exact count equality connecting `HardnessVsRandomnessNW.genAcceptCount` and `Finset.filter` card. -/
theorem nw_genAcceptCount_eq_card (t m : Nat) (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) :
    HardnessVsRandomnessNW.genAcceptCount t m G E =
      (Finset.univ.filter (fun z : Fin t → Bool => E (G z) = true)).card := by
  unfold HardnessVsRandomnessNW.genAcceptCount
  have hnd : ((HardnessVsRandomnessNW.allFinVecs t).filter (fun z => E (G z))).Nodup :=
    (HardnessVsRandomnessNW.allFinVecs_nodup t).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext z
  simp [HardnessVsRandomnessNW.mem_allFinVecs]

/-- Exact rational identity between `distAdv G E` and `HardnessVsRandomnessNW.distinguishGap`. -/
theorem distAdv_eq_nw_distinguishGap {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) :
    distAdv G E =
      (HardnessVsRandomnessNW.distinguishGap t m G E : ℚ) / ((2 ^ t * 2 ^ m : Nat) : ℚ) := by
  unfold distAdv genProb unifProb HardnessVsRandomnessNW.distinguishGap
  rw [nw_genAcceptCount_eq_card, nw_acceptCount_eq_card]
  set gC := (Finset.univ.filter (fun z : Fin t → Bool => E (G z) = true)).card
  set uC := (Finset.univ.filter (fun x : Fin m → Bool => E x = true)).card
  have h2t : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
  have h2m : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  by_cases hle : uC * 2 ^ t ≤ gC * 2 ^ m
  · simp only [hle, ↓reduceIte]
    have hq_le : (uC : ℚ) * (2 ^ t : ℚ) ≤ (gC : ℚ) * (2 ^ m : ℚ) := by exact_mod_cast hle
    have hdiff_nonneg : 0 ≤ (gC : ℚ) / (2 ^ t : ℚ) - (uC : ℚ) / (2 ^ m : ℚ) := by
      rw [sub_nonneg, div_le_div_iff₀ h2m h2t]
      linarith
    rw [abs_of_nonneg hdiff_nonneg, Nat.cast_sub hle]
    push_cast
    field_simp [h2t.ne', h2m.ne']
  · simp only [hle, ↓reduceIte]
    have hge : gC * 2 ^ m ≤ uC * 2 ^ t := by omega
    have hq_ge : (gC : ℚ) * (2 ^ m : ℚ) ≤ (uC : ℚ) * (2 ^ t : ℚ) := by exact_mod_cast hge
    have hdiff_nonpos : (gC : ℚ) / (2 ^ t : ℚ) - (uC : ℚ) / (2 ^ m : ℚ) ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ h2t h2m]
      linarith
    rw [abs_of_nonpos hdiff_nonpos, Nat.cast_sub hge]
    push_cast
    field_simp [h2t.ne', h2m.ne']
    ring

/-- Strict advantage bound `distAdv G E * invEps < 1` implies
`¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv t m G E invEps`. -/
theorem distAdv_lt_inv_not_distinguishesWithInvAdv {t m invEps : Nat}
    {G : (Fin t → Bool) → (Fin m → Bool)} {E : (Fin m → Bool) → Bool}
    (hlt : distAdv G E * (invEps : ℚ) < 1) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv t m G E invEps := by
  intro hdist
  unfold HardnessVsRandomnessNW.DistinguishesWithInvAdv at hdist
  have hq : ((2 ^ t * 2 ^ m : Nat) : ℚ) ≤
      (invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap t m G E : ℚ) := by
    exact_mod_cast hdist
  rw [distAdv_eq_nw_distinguishGap] at hlt
  have hden : (0 : ℚ) < ((2 ^ t * 2 ^ m : Nat) : ℚ) := by positivity
  rw [div_mul_eq_mul_div, div_lt_one hden] at hlt
  linarith

/-- **Unconditional `AC⁰` Instantiation of `HardnessVsRandomnessNW.nwGen`:**
For every `d, S, m ≥ 1, invEps ≥ 1`, there exist a prime `q` and design `D` with
`IsNWDesign m (q * q) ℓ a D.sets` and polylog seed `q * q ≤ nisanSeedBound d S m (invEps + 1)`
such that `HardnessVsRandomnessNW.nwGen D.sets parityVec` is unconditionally not distinguished at
inverse advantage `invEps` by any well-formed depth-`≤ d`, size-`≤ S` `AC0Circuit m`. -/
theorem nisan91_unconditional_nw_ac0_prg (d S m invEps : Nat) (hm : 1 ≤ m) (heps : 1 ≤ invEps) :
    ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m (invEps + 1)) (nisanOverlapParam m)),
      Nat.Prime q ∧
      HardnessVsRandomnessNW.IsNWDesign m (q * q) (nisanBlockSize d S m (invEps + 1))
        (nisanOverlapParam m) D.sets ∧
      q * q ≤ nisanSeedBound d S m (invEps + 1) ∧
      ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
        ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv (q * q) m
            (HardnessVsRandomnessNW.nwGen D.sets
              (parityVec (n := nisanBlockSize d S m (invEps + 1)))) C.eval invEps := by
  obtain ⟨q, D, hq, hseed, hfool⟩ :=
    nisan91_unconditional_ac0_prg d S m (invEps + 1) hm (by omega)
  refine ⟨q, D, hq, nisanDesign_to_isNWDesign D, hseed, fun C hwf hdep hsz => ?_⟩
  rw [← nisanAC0PRG_eq_nwGen_parity]
  apply distAdv_lt_inv_not_distinguishesWithInvAdv
  have h1 := hfool C hwf hdep hsz
  have hpos : (0 : ℚ) < ((invEps + 1 : Nat) : ℚ) := by positivity
  have hlt : (1 : ℚ) / ((invEps + 1 : Nat) : ℚ) * (invEps : ℚ) < 1 := by
    rw [one_div_mul_eq_div, div_lt_one hpos]
    push_cast; linarith
  have hnonneg : (0 : ℚ) ≤ (invEps : ℚ) := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hnonneg) hlt

end NWBridge

/-! ## Section 2: Bridge to `PNP.AC0ParityLowerBound` (Compiler & `PARITY ∉ AC⁰`) -/

section PublishedAC0Bridge

/-- A gate of `AC0ParityLowerBound.AC0GateOp` is pure `AC⁰` (no `mod3` gate). -/
def IsPureAC0Gate : AC0ParityLowerBound.AC0GateOp → Prop
  | .mod3 _ => False
  | _ => True

/-- A published `AC0ParityLowerBound.AC0Circuit` is pure `AC⁰` if it uses no `mod3` gates. -/
def IsPureAC0 (C : AC0ParityLowerBound.AC0Circuit) : Prop :=
  ∀ g ∈ C.gates, IsPureAC0Gate g

/-- Compile one `AC0ParityLowerBound.AC0GateOp` on top of accumulated `(refs, outGates)`.
`const`, `input`, and `neg` add `0` gates and `0` depth; `andGate` and `orGate` add `1` gate. -/
def compileAC0Step (m : Nat) (acc : List (WireRef m) × List (AC0Gate m))
    (g : AC0ParityLowerBound.AC0GateOp) : List (WireRef m) × List (AC0Gate m) :=
  match g with
  | .const b => (acc.1 ++ [.const b], acc.2)
  | .input idx =>
      if h : idx < m then (acc.1 ++ [.input ⟨idx, h⟩ true], acc.2)
      else (acc.1 ++ [.const false], acc.2)
  | .neg s => (acc.1 ++ [(acc.1.getD s (.const false)).neg], acc.2)
  | .andGate srcs =>
      let ins := srcs.map fun s => acc.1.getD s (.const false)
      (acc.1 ++ [.gate acc.2.length true], acc.2 ++ [.andGate ins])
  | .orGate srcs =>
      let ins := srcs.map fun s => acc.1.getD s (.const false)
      (acc.1 ++ [.gate acc.2.length true], acc.2 ++ [.orGate ins])
  | .mod3 _ => (acc.1 ++ [.const false], acc.2)

/-- Compile a list of published `AC0GateOp`s into `(wireRefs, gates)`. -/
def compileAC0Gates (m : Nat) (gs : List AC0ParityLowerBound.AC0GateOp) :
    List (WireRef m) × List (AC0Gate m) :=
  gs.foldl (compileAC0Step m) ([], [])

/-- Compile a published `AC0ParityLowerBound.AC0Circuit` into
`Nisan91ParityHardnessPRGCore.AC0Circuit m`. -/
def compilePublishedAC0 (m : Nat) (C : AC0ParityLowerBound.AC0Circuit) : AC0Circuit m :=
  let res := compileAC0Gates m C.gates
  ⟨res.2, res.1.getD C.output (.const false)⟩

private theorem ac0EvalGates_len_local (x : AC0ParityLowerBound.Word)
    (gs : List AC0ParityLowerBound.AC0GateOp) (prev : List Bool) :
    (AC0ParityLowerBound.ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold AC0ParityLowerBound.ac0EvalGates
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem ac0Depths_len_local (gs : List AC0ParityLowerBound.AC0GateOp) :
    (AC0ParityLowerBound.ac0Depths gs).length = gs.length := by
  unfold AC0ParityLowerBound.ac0Depths
  suffices h : ∀ (l : List AC0ParityLowerBound.AC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [AC0ParityLowerBound.ac0GateDepth acc g]) ds).length =
        ds.length + l.length by
    simpa using h gs []
  intro l
  induction l with
  | nil => intro ds; simp
  | cons g gs ih =>
      intro ds
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Core compilation invariant for `compileAC0Gates`: exact wire count, size `≤ gs.length`,
well-formedness, exact per-gate depth equality, overall depth bound, and exact pointwise
evaluation against `HardnessVsRandomnessNW.finVecToWord`. -/
theorem compileAC0Gates_spec (m : Nat) :
    ∀ (gs : List AC0ParityLowerBound.AC0GateOp),
      (∀ i : Fin gs.length, (gs[i.val]'i.isLt).valid m i.val = true) →
      (∀ g ∈ gs, IsPureAC0Gate g) →
      let res := compileAC0Gates m gs
      res.1.length = gs.length ∧
      res.2.length ≤ gs.length ∧
      (∀ idx : Fin res.2.length, (res.2[idx.val]'idx.isLt).valid idx.val = true) ∧
      (∀ r ∈ res.1, r.valid res.2.length = true) ∧
      (∀ i : Nat, i < gs.length →
        (res.1.getD i (.const false)).depthOf (gateDepths res.2) =
          (AC0ParityLowerBound.ac0Depths gs).getD i 0) ∧
      (∀ d ∈ gateDepths res.2, d ≤ (AC0ParityLowerBound.ac0Depths gs).foldl max 0) ∧
      (∀ (x : Fin m → Bool) (i : Nat), i < gs.length →
        (res.1.getD i (.const false)).eval x (evalGates x res.2 []) =
          OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates
            (HardnessVsRandomnessNW.finVecToWord x) gs []) i) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
      intro _ _
      refine ⟨rfl, Nat.zero_le _, fun idx => absurd idx.isLt (Nat.not_lt_zero _),
        fun _ h => absurd h List.not_mem_nil, fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ h => absurd h List.not_mem_nil, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | append_singleton gs g ih =>
      intro hvalid hpure
      have hvalid_pre : ∀ i : Fin gs.length, (gs[i.val]'i.isLt).valid m i.val = true := by
        intro ⟨i, hi⟩
        have hlt : i < (gs ++ [g]).length := by simp; omega
        have hv := hvalid ⟨i, hlt⟩
        simpa [List.getElem_append_left hi] using hv
      have hvalid_g : g.valid m gs.length = true := by
        have hlt : gs.length < (gs ++ [g]).length := by simp
        have hv := hvalid ⟨gs.length, hlt⟩
        simpa [List.getElem_append_right le_rfl] using hv
      have hpure_pre : ∀ g' ∈ gs, IsPureAC0Gate g' :=
        fun g' hg' => hpure g' (List.mem_append_left [g] hg')
      have hpure_g : IsPureAC0Gate g := hpure g (List.mem_append_right gs List.mem_cons_self)
      obtain ⟨hp_len, hp_sz, hp_wf, hp_val, hp_dep, hp_maxdep, hp_eval⟩ :=
        ih hvalid_pre hpure_pre
      let prev := compileAC0Gates m gs
      have hstep : compileAC0Gates m (gs ++ [g]) = compileAC0Step m prev g := by
        unfold compileAC0Gates; rw [List.foldl_append]; rfl
      have hdep_step : AC0ParityLowerBound.ac0Depths (gs ++ [g]) =
          AC0ParityLowerBound.ac0Depths gs ++
            [AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths gs) g] := by
        unfold AC0ParityLowerBound.ac0Depths; rw [List.foldl_append]; rfl
      have heval_step : ∀ x : Fin m → Bool,
          AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x) (gs ++ [g]) [] =
            AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x) gs [] ++
              [g.eval (HardnessVsRandomnessNW.finVecToWord x)
                (AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x) gs [])] := by
        intro x; unfold AC0ParityLowerBound.ac0EvalGates; rw [List.foldl_append]; rfl
      have hdep_len : (AC0ParityLowerBound.ac0Depths gs).length = gs.length :=
        ac0Depths_len_local gs
      have heval_len : ∀ x : Fin m → Bool,
          (AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x) gs []).length =
            gs.length := by
        intro x; simpa using ac0EvalGates_len_local (HardnessVsRandomnessNW.finVecToWord x) gs []
      -- Helper for foldl max congruence between `prev.1` depths and `ac0Depths gs`.
      have hfold_dep : ∀ (srcs : List Nat), (∀ s ∈ srcs, s < gs.length) →
          ∀ init : Nat,
            (srcs.map fun s => prev.1.getD s (.const false)).foldl
              (fun acc r => max acc (r.depthOf (gateDepths prev.2))) init =
            srcs.foldl (fun acc s => max acc ((AC0ParityLowerBound.ac0Depths gs).getD s 0)) init := by
        intro srcs hsrcs
        induction srcs with
        | nil => intro _; rfl
        | cons s ss ihs =>
            intro init
            simp only [List.map_cons, List.foldl_cons]
            rw [hp_dep s (hsrcs s List.mem_cons_self)]
            exact ihs (fun s' hs' => hsrcs s' (List.mem_cons_of_mem s hs')) _
      have hmax_mono : ∀ (a : Nat) (d : Nat),
          d ≤ (AC0ParityLowerBound.ac0Depths gs).foldl max 0 →
          d ≤ (AC0ParityLowerBound.ac0Depths gs ++ [a]).foldl max 0 := by
        intro a d hd
        rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        exact le_trans hd (Nat.le_max_left _ _)
      have hgetD_append_r : ∀ {α : Type} (l : List α) (a d : α),
          (l ++ [a]).getD l.length d = a := by
        intro α l a d
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      have hgetD_append_l : ∀ {α : Type} (l : List α) (a d : α) {i : Nat},
          i < l.length → (l ++ [a]).getD i d = l.getD i d := by
        intro α l a d i hi
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hlookup_append_r : ∀ (l : List Bool) (a : Bool),
          OracleCircuit.lookup (l ++ [a]) l.length = a := by
        intro l a
        unfold OracleCircuit.lookup
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        rfl
      have hlookup_append_l : ∀ (l : List Bool) (a : Bool) {i : Nat},
          i < l.length → OracleCircuit.lookup (l ++ [a]) i = OracleCircuit.lookup l i := by
        intro l a i hi
        unfold OracleCircuit.lookup
        rw [List.getElem?_append_left hi]
      have hprev_len : prev.1.length = gs.length := hp_len
      have hprev_sz : prev.2.length ≤ gs.length := hp_sz
      -- Generalize `compileAC0Gates m (gs ++ [g])` to avoid dependent-`Fin` rewrite issues.
      dsimp only
      generalize hres : compileAC0Gates m (gs ++ [g]) = res
      rw [hstep] at hres
      subst hres
      cases g with
      | mod3 _ => exact absurd hpure_g id
      | const b =>
          dsimp only [compileAC0Step]
          refine ⟨by simp [hprev_len], by simp; omega, hp_wf, ?_, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with hrp | hrs
            · exact hp_val r hrp
            · simp only [List.mem_singleton] at hrs; rw [hrs]; rfl
          · intro i hi
            rw [hdep_step]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega), hgetD_append_l _ _ _ (by omega)]
              exact hp_dep i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← hdep_len, hgetD_append_r]
              rfl
          · intro d hd
            rw [hdep_step]
            exact hmax_mono _ d (hp_maxdep d hd)
          · intro x i hi
            rw [heval_step x]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega),
                hlookup_append_l _ _ (by rw [heval_len]; exact hlt)]
              exact hp_eval x i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← heval_len x, hlookup_append_r]
              rfl
      | input idx =>
          simp only [AC0ParityLowerBound.AC0GateOp.valid, decide_eq_true_eq] at hvalid_g
          have hstep_in : compileAC0Step m prev (.input idx) =
              (prev.1 ++ [.input ⟨idx, hvalid_g⟩ true], prev.2) := by
            simp [compileAC0Step, hvalid_g]
          generalize hres_in : compileAC0Step m prev (.input idx) = res_in
          rw [hstep_in] at hres_in
          subst hres_in
          dsimp only
          refine ⟨by simp [hprev_len], by simp; omega, hp_wf, ?_, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with hrp | hrs
            · exact hp_val r hrp
            · simp only [List.mem_singleton] at hrs; rw [hrs]; rfl
          · intro i hi
            rw [hdep_step]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega), hgetD_append_l _ _ _ (by omega)]
              exact hp_dep i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← hdep_len, hgetD_append_r]
              rfl
          · intro d hd
            rw [hdep_step]
            exact hmax_mono _ d (hp_maxdep d hd)
          · intro x i hi
            rw [heval_step x]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega),
                hlookup_append_l _ _ (by rw [heval_len]; exact hlt)]
              exact hp_eval x i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← heval_len x, hlookup_append_r]
              simp only [WireRef.eval, ↓reduceIte, AC0ParityLowerBound.AC0GateOp.eval]
              exact (HardnessVsRandomnessNW.lookup_finVecToWord x ⟨idx, hvalid_g⟩).symm
      | neg s =>
          simp only [AC0ParityLowerBound.AC0GateOp.valid, decide_eq_true_eq] at hvalid_g
          dsimp only [compileAC0Step]
          have hmem_s : prev.1.getD s (.const false) ∈ prev.1 := by
            have hlt : s < prev.1.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          refine ⟨by simp [hprev_len], by simp; omega, hp_wf, ?_, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with hrp | hrs
            · exact hp_val r hrp
            · simp only [List.mem_singleton] at hrs; rw [hrs, WireRef.valid_neg]
              exact hp_val _ hmem_s
          · intro i hi
            rw [hdep_step]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega), hgetD_append_l _ _ _ (by omega)]
              exact hp_dep i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← hdep_len, hgetD_append_r,
                WireRef.depthOf_neg]
              exact hp_dep s hvalid_g
          · intro d hd
            rw [hdep_step]
            exact hmax_mono _ d (hp_maxdep d hd)
          · intro x i hi
            rw [heval_step x]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega),
                hlookup_append_l _ _ (by rw [heval_len]; exact hlt)]
              exact hp_eval x i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← heval_len x, hlookup_append_r,
                WireRef.eval_neg, hp_eval x s hvalid_g]
              rfl
      | andGate srcs =>
          simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true,
            decide_eq_true_eq] at hvalid_g
          dsimp only [compileAC0Step]
          let ins := srcs.map fun s => prev.1.getD s (.const false)
          have hins_val : ∀ r ∈ ins, r.valid prev.2.length = true := by
            intro r hr
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
            have hlt : s < prev.1.length := by have := hvalid_g s hs; omega
            have hm : prev.1.getD s (.const false) ∈ prev.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              exact List.getElem_mem hlt
            exact hp_val _ hm
          let newG := prev.2 ++ [AC0Gate.andGate ins]
          have hwf_new : ∀ idx : Fin newG.length, (newG[idx.val]'idx.isLt).valid idx.val = true := by
            intro ⟨idx, hidx⟩
            dsimp only [newG] at hidx ⊢
            by_cases h1 : idx < prev.2.length
            · rw [List.getElem_append_left h1]; exact hp_wf ⟨idx, h1⟩
            · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
              have hieq : idx = prev.2.length := by simp at hidx; omega
              subst hieq
              simp only [Nat.sub_self, List.getElem_cons_zero, AC0Gate.valid, List.all_eq_true]
              exact hins_val
          have hgd_step : gateDepths newG =
              gateDepths prev.2 ++ [(AC0Gate.andGate ins).depthOf (gateDepths prev.2)] := by
            dsimp only [newG]; unfold gateDepths; rw [gateDepthsFrom_append]; rfl
          have hgd_len : (gateDepths prev.2).length = prev.2.length := by
            unfold gateDepths; rw [gateDepthsFrom_length]; simp
          have hg_dep_eq : (AC0Gate.andGate ins).depthOf (gateDepths prev.2) =
              AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths gs) (.andGate srcs) := by
            simp only [AC0Gate.depthOf, AC0ParityLowerBound.ac0GateDepth, ins]
            congr 1
            exact hfold_dep srcs hvalid_g 0
          refine ⟨by simp [hprev_len], by simp; omega, hwf_new, ?_, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with hrp | hrs
            · exact WireRef.valid_mono
                (by rw [List.length_append, List.length_singleton]; exact Nat.le_succ _)
                (hp_val r hrp)
            · simp only [List.mem_singleton] at hrs; rw [hrs]; simp [WireRef.valid]
          · intro i hi
            rw [hdep_step]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega), hgetD_append_l _ _ _ (by omega)]
              have hmem : prev.1.getD i (.const false) ∈ prev.1 := by
                have hi' : i < prev.1.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
                exact List.getElem_mem hi'
              have hst : (prev.1.getD i (.const false)).depthOf
                  (gateDepths (prev.2 ++ [AC0Gate.andGate ins])) =
                  (prev.1.getD i (.const false)).depthOf (gateDepths prev.2) := by
                unfold gateDepths
                rw [gateDepthsFrom_append]
                exact WireRef.depthOf_stable [AC0Gate.andGate ins] (gateDepthsFrom prev.2 [])
                  (by rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]; exact hp_val _ hmem)
              rw [hst]; exact hp_dep i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← hdep_len, hgetD_append_r]
              change (WireRef.gate prev.2.length true).depthOf (gateDepths newG) = _
              simp only [WireRef.depthOf, hgd_step, ← hgd_len, hgetD_append_r, hg_dep_eq]
          · intro d hd
            change d ∈ gateDepths newG at hd
            rw [hgd_step] at hd
            rw [hdep_step]
            rcases List.mem_append.mp hd with hdp | hds
            · exact hmax_mono _ d (hp_maxdep d hdp)
            · simp only [List.mem_singleton] at hds
              rw [hds, hg_dep_eq, List.foldl_append]
              simp only [List.foldl_cons, List.foldl_nil]
              exact Nat.le_max_right _ _
          · intro x i hi
            rw [heval_step x]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega),
                hlookup_append_l _ _ (by rw [heval_len]; exact hlt)]
              have hmem : prev.1.getD i (.const false) ∈ prev.1 := by
                have hi' : i < prev.1.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
                exact List.getElem_mem hi'
              rw [evalGates_append, WireRef.eval_stable x [AC0Gate.andGate ins] _
                (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hp_val _ hmem)]
              exact hp_eval x i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← heval_len x, hlookup_append_r]
              have hev_single : evalGates x (prev.2 ++ [AC0Gate.andGate ins]) [] =
                  evalGates x prev.2 [] ++ [(AC0Gate.andGate ins).eval x (evalGates x prev.2 [])] := by
                rw [evalGates_append]; rfl
              have hev_len : (evalGates x prev.2 []).length = prev.2.length := by
                rw [evalGates_length, List.length_nil, Nat.zero_add]
              simp only [WireRef.eval, ↓reduceIte, hev_single, ← hev_len, hgetD_append_r,
                AC0Gate.eval, AC0ParityLowerBound.AC0GateOp.eval, ins, List.all_map, Function.comp_def]
              have hcongr : ∀ (l : List Nat), (∀ s ∈ l, s < gs.length) →
                  l.all (fun s => (prev.1.getD s (.const false)).eval x (evalGates x prev.2 [])) =
                  l.all (OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates
                    (HardnessVsRandomnessNW.finVecToWord x) gs [])) := by
                intro l hl
                induction l with
                | nil => rfl
                | cons s ss ihs =>
                    have hs_ev : (prev.1.getD s (.const false)).eval x (evalGates x prev.2 []) =
                        OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates
                          (HardnessVsRandomnessNW.finVecToWord x) gs []) s :=
                      hp_eval x s (hl s List.mem_cons_self)
                    rw [List.all_cons, List.all_cons, hs_ev,
                      ihs (fun s' hs' => hl s' (List.mem_cons_of_mem s hs'))]
              exact hcongr srcs hvalid_g
      | orGate srcs =>
          simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true,
            decide_eq_true_eq] at hvalid_g
          dsimp only [compileAC0Step]
          let ins := srcs.map fun s => prev.1.getD s (.const false)
          have hins_val : ∀ r ∈ ins, r.valid prev.2.length = true := by
            intro r hr
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
            have hlt : s < prev.1.length := by have := hvalid_g s hs; omega
            have hm : prev.1.getD s (.const false) ∈ prev.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              exact List.getElem_mem hlt
            exact hp_val _ hm
          let newG := prev.2 ++ [AC0Gate.orGate ins]
          have hwf_new : ∀ idx : Fin newG.length, (newG[idx.val]'idx.isLt).valid idx.val = true := by
            intro ⟨idx, hidx⟩
            dsimp only [newG] at hidx ⊢
            by_cases h1 : idx < prev.2.length
            · rw [List.getElem_append_left h1]; exact hp_wf ⟨idx, h1⟩
            · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
              have hieq : idx = prev.2.length := by simp at hidx; omega
              subst hieq
              simp only [Nat.sub_self, List.getElem_cons_zero, AC0Gate.valid, List.all_eq_true]
              exact hins_val
          have hgd_step : gateDepths newG =
              gateDepths prev.2 ++ [(AC0Gate.orGate ins).depthOf (gateDepths prev.2)] := by
            dsimp only [newG]; unfold gateDepths; rw [gateDepthsFrom_append]; rfl
          have hgd_len : (gateDepths prev.2).length = prev.2.length := by
            unfold gateDepths; rw [gateDepthsFrom_length]; simp
          have hg_dep_eq : (AC0Gate.orGate ins).depthOf (gateDepths prev.2) =
              AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths gs) (.orGate srcs) := by
            simp only [AC0Gate.depthOf, AC0ParityLowerBound.ac0GateDepth, ins]
            congr 1
            exact hfold_dep srcs hvalid_g 0
          refine ⟨by simp [hprev_len], by simp; omega, hwf_new, ?_, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with hrp | hrs
            · exact WireRef.valid_mono
                (by rw [List.length_append, List.length_singleton]; exact Nat.le_succ _)
                (hp_val r hrp)
            · simp only [List.mem_singleton] at hrs; rw [hrs]; simp [WireRef.valid]
          · intro i hi
            rw [hdep_step]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega), hgetD_append_l _ _ _ (by omega)]
              have hmem : prev.1.getD i (.const false) ∈ prev.1 := by
                have hi' : i < prev.1.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
                exact List.getElem_mem hi'
              have hst : (prev.1.getD i (.const false)).depthOf
                  (gateDepths (prev.2 ++ [AC0Gate.orGate ins])) =
                  (prev.1.getD i (.const false)).depthOf (gateDepths prev.2) := by
                unfold gateDepths
                rw [gateDepthsFrom_append]
                exact WireRef.depthOf_stable [AC0Gate.orGate ins] (gateDepthsFrom prev.2 [])
                  (by rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]; exact hp_val _ hmem)
              rw [hst]; exact hp_dep i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← hdep_len, hgetD_append_r]
              change (WireRef.gate prev.2.length true).depthOf (gateDepths newG) = _
              simp only [WireRef.depthOf, hgd_step, ← hgd_len, hgetD_append_r, hg_dep_eq]
          · intro d hd
            change d ∈ gateDepths newG at hd
            rw [hgd_step] at hd
            rw [hdep_step]
            rcases List.mem_append.mp hd with hdp | hds
            · exact hmax_mono _ d (hp_maxdep d hdp)
            · simp only [List.mem_singleton] at hds
              rw [hds, hg_dep_eq, List.foldl_append]
              simp only [List.foldl_cons, List.foldl_nil]
              exact Nat.le_max_right _ _
          · intro x i hi
            rw [heval_step x]
            by_cases hlt : i < gs.length
            · rw [hgetD_append_l _ _ _ (by omega),
                hlookup_append_l _ _ (by rw [heval_len]; exact hlt)]
              have hmem : prev.1.getD i (.const false) ∈ prev.1 := by
                have hi' : i < prev.1.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
                exact List.getElem_mem hi'
              rw [evalGates_append, WireRef.eval_stable x [AC0Gate.orGate ins] _
                (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hp_val _ hmem)]
              exact hp_eval x i hlt
            · have hieq : i = gs.length := by simp at hi; omega
              subst hieq
              rw [← hprev_len, hgetD_append_r, hprev_len, ← heval_len x, hlookup_append_r]
              have hev_single : evalGates x (prev.2 ++ [AC0Gate.orGate ins]) [] =
                  evalGates x prev.2 [] ++ [(AC0Gate.orGate ins).eval x (evalGates x prev.2 [])] := by
                rw [evalGates_append]; rfl
              have hev_len : (evalGates x prev.2 []).length = prev.2.length := by
                rw [evalGates_length, List.length_nil, Nat.zero_add]
              simp only [WireRef.eval, ↓reduceIte, hev_single, ← hev_len, hgetD_append_r,
                AC0Gate.eval, AC0ParityLowerBound.AC0GateOp.eval, ins, List.any_map, Function.comp_def]
              have hcongr : ∀ (l : List Nat), (∀ s ∈ l, s < gs.length) →
                  l.any (fun s => (prev.1.getD s (.const false)).eval x (evalGates x prev.2 [])) =
                  l.any (OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates
                    (HardnessVsRandomnessNW.finVecToWord x) gs [])) := by
                intro l hl
                induction l with
                | nil => rfl
                | cons s ss ihs =>
                    have hs_ev : (prev.1.getD s (.const false)).eval x (evalGates x prev.2 []) =
                        OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates
                          (HardnessVsRandomnessNW.finVecToWord x) gs []) s :=
                      hp_eval x s (hl s List.mem_cons_self)
                    rw [List.any_cons, List.any_cons, hs_ev,
                      ihs (fun s' hs' => hl s' (List.mem_cons_of_mem s hs'))]
              exact hcongr srcs hvalid_g

/-- Full compiler specification for `compilePublishedAC0`: preserves well-formedness, size, depth,
and exact pointwise evaluation on `HardnessVsRandomnessNW.finVecToWord`. -/
theorem compilePublishedAC0_spec {m : Nat} (C : AC0ParityLowerBound.AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = m) (hpure : IsPureAC0 C) :
    let C' := compilePublishedAC0 m C
    C'.WellFormed ∧
    C'.size ≤ C.gates.length ∧
    C'.depth ≤ C.depth ∧
    ∀ x : Fin m → Bool, C'.eval x = C.eval (HardnessVsRandomnessNW.finVecToWord x) := by
  have hvalid : ∀ i : Fin C.gates.length, (C.gates[i.val]'i.isLt).valid m i.val = true := by
    intro i; rw [← hvc]; exact hwf.2 i
  obtain ⟨hlen, hsz, hwf_g, hval_r, _, hmaxdep, heval⟩ := compileAC0Gates_spec m C.gates hvalid hpure
  let res := compileAC0Gates m C.gates
  have hlen' : res.1.length = C.gates.length := hlen
  have hout_lt : C.output < res.1.length := by have := hwf.1; omega
  have hout_mem : res.1.getD C.output (.const false) ∈ res.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hout_lt, Option.getD_some]
    exact List.getElem_mem hout_lt
  refine ⟨⟨hval_r _ hout_mem, hwf_g⟩, hsz, ?_, fun x => heval x C.output hwf.1⟩
  unfold AC0Circuit.depth compilePublishedAC0 AC0ParityLowerBound.AC0Circuit.depth
  exact foldl_max_le_of_forall (Nat.zero_le _) hmaxdep

/-- **Nisan (`1991`) PRG Fools Published `AC0ParityLowerBound.AC0Circuit`s:**
Unconditionally fools every well-formed `mod3`-free `AC0ParityLowerBound.AC0Circuit` of `varCount = m`,
`depth ≤ d`, and `gates.length ≤ S` to error `≤ 1 / invEps` with polylogarithmic seed length
`q * q ≤ nisanSeedBound d S m invEps`. -/
theorem nisan91_fools_published_ac0Circuit (d S m invEps : Nat) (hm : 1 ≤ m) (heps : 1 ≤ invEps) :
    ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m invEps) (nisanOverlapParam m)),
      Nat.Prime q ∧
      q * q ≤ nisanSeedBound d S m invEps ∧
      ∀ C : AC0ParityLowerBound.AC0Circuit,
        C.WellFormed → C.varCount = m → IsPureAC0 C → C.depth ≤ d → C.gates.length ≤ S →
        distAdv (nisanAC0PRG D) (fun y => C.eval (HardnessVsRandomnessNW.finVecToWord y)) ≤
          (1 : ℚ) / (invEps : ℚ) := by
  obtain ⟨q, D, hq, hseed, hfool⟩ := nisan91_unconditional_ac0_prg d S m invEps hm heps
  refine ⟨q, D, hq, hseed, fun C hwf hvc hpure hdep hsz => ?_⟩
  obtain ⟨hC'_wf, hC'_sz, hC'_dep, hC'_eval⟩ := compilePublishedAC0_spec C hwf hvc hpure
  have hfun : (fun y : Fin m → Bool => C.eval (HardnessVsRandomnessNW.finVecToWord y)) =
      (compilePublishedAC0 m C).eval := funext fun y => (hC'_eval y).symm
  rw [hfun]
  exact hfool (compilePublishedAC0 m C) hC'_wf (le_trans hC'_dep hdep) (le_trans hC'_sz hsz)

/-- Exact equality between `parityVec x` and `AC0ParityLowerBound.parityWord (finVecToWord x)`. -/
theorem parityVec_eq_published_parityWord {n : Nat} (x : Fin n → Bool) :
    parityVec x = AC0ParityLowerBound.parityWord (HardnessVsRandomnessNW.finVecToWord x) := by
  rfl

/-- **Switching-Lemma Transfer of `PARITY ∉ AC⁰` to Published `AC0ParityLowerBound.AC0Circuit`:**
No well-formed `mod3`-free `AC0ParityLowerBound.AC0Circuit` on `ℓ` inputs of depth `≤ d` and size
`≤ S` with `(r + 1) * (32 * r) ^ d ≤ ℓ` and `d * (2 * S + 1) ^ d < 2 ^ r` can compute
`AC0ParityLowerBound.parityWord` on all `ℓ`-bit words — complementing
`AC0ParityLowerBound.parity_not_in_AC0` (proved via Razborov–Smolensky over `F₃`). -/
theorem nisan91_parity_not_in_published_ac0 {ℓ d S r : Nat} (hr : 1 ≤ r)
    (hℓ : (r + 1) * (32 * r) ^ d ≤ ℓ) (hS : d * (2 * S + 1) ^ d < 2 ^ r)
    (C : AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = ℓ)
    (hpure : IsPureAC0 C) (hdep : C.depth ≤ d) (hsz : C.gates.length ≤ S) :
    ¬ (∀ w ∈ ConstructiveKarpLipton.wordsOfLen ℓ, C.eval w = AC0ParityLowerBound.parityWord w) := by
  intro hcomp
  obtain ⟨hC'_wf, hC'_sz, hC'_dep, hC'_eval⟩ := compilePublishedAC0_spec C hwf hvc hpure
  have hhard := nisan91_ac0_parity_avg_hardness (compilePublishedAC0 ℓ C)
    hC'_wf (le_trans hC'_dep hdep) (le_trans hC'_sz hsz) hr hℓ
  have hall_eq : ∀ x : Fin ℓ → Bool, ((compilePublishedAC0 ℓ C).eval x == parityVec x) = true := by
    intro x
    rw [beq_iff_eq, hC'_eval x, parityVec_eq_published_parityWord]
    exact hcomp (HardnessVsRandomnessNW.finVecToWord x)
      ((ConstructiveKarpLipton.mem_wordsOfLen_iff ℓ _).mpr
        (HardnessVsRandomnessNW.finVecToWord_length x))
  have hprob1 : unifProb (fun x : Fin ℓ → Bool => (compilePublishedAC0 ℓ C).eval x == parityVec x) = 1 := by
    unfold unifProb
    have hfilt : Finset.univ.filter
        (fun x : Fin ℓ → Bool => ((compilePublishedAC0 ℓ C).eval x == parityVec x) = true) =
        Finset.univ := by ext x; simp [beq_iff_eq.mp (hall_eq x)]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hne : (2 ^ ℓ : ℚ) ≠ 0 := by positivity
    push_cast
    exact div_self hne
  rw [hprob1] at hhard
  have hhalf : |(1 : ℚ) - (1 : ℚ) / 2| = (1 : ℚ) / 2 := by norm_num
  rw [hhalf] at hhard
  have hSq : ((d * (2 * S + 1) ^ d : Nat) : ℚ) < (2 : ℚ) ^ r := by exact_mod_cast hS
  have h2r : (0 : ℚ) < (2 : ℚ) ^ r := by positivity
  have hlt : ((d * (2 * S + 1) ^ d : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) < (1 : ℚ) / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num), pow_succ]
    linarith
  linarith

end PublishedAC0Bridge

/-! ## Section 3: Bridge to `PNP.NisanZuckermanExtractorCore` & `PNP.SpaceBoundedPRGNisanZuckermanAtlas` -/

section NisanZuckermanBridge

/-- Pushforward of the uniform distribution on `Fin t → Bool` through `nisanAC0PRG D`, as an
exact `NisanZuckermanExtractorCore.Dist (Fin m → Bool)`. -/
def nisanPRGDist {m t ℓ a : Nat} (D : NisanDesign m t ℓ a) :
    NisanZuckermanExtractorCore.Dist (Fin m → Bool) :=
  NisanZuckermanExtractorCore.mapDist (nisanAC0PRG D)
    (NisanZuckermanExtractorCore.unifDist (Fin t → Bool))

/-- `NisanZuckermanExtractorCore.probEvent (unifDist _) E` equals `unifProb E`. -/
theorem probEvent_unifDist_eq_unifProb {n : Nat} (E : (Fin n → Bool) → Bool) :
    NisanZuckermanExtractorCore.probEvent
      (NisanZuckermanExtractorCore.unifDist (Fin n → Bool)) E = unifProb E := by
  unfold NisanZuckermanExtractorCore.probEvent unifProb
  simp only [NisanZuckermanExtractorCore.unifDist_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  push_cast; rfl

/-- `NisanZuckermanExtractorCore.probEvent (nisanPRGDist D) E` equals `genProb (nisanAC0PRG D) E`. -/
theorem probEvent_nisanPRGDist_eq_genProb {m t ℓ a : Nat} (D : NisanDesign m t ℓ a)
    (E : (Fin m → Bool) → Bool) :
    NisanZuckermanExtractorCore.probEvent (nisanPRGDist D) E = genProb (nisanAC0PRG D) E := by
  unfold nisanPRGDist
  rw [NisanZuckermanExtractorCore.probEvent_mapDist, probEvent_unifDist_eq_unifProb]
  rfl

/-- Nisan's unconditional `AC⁰` PRG expressed directly in `NisanZuckermanExtractorCore.Dist`
and `probEvent`. -/
theorem nisan91_fools_ac0_in_nzDist (d S m invEps : Nat) (hm : 1 ≤ m) (heps : 1 ≤ invEps) :
    ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m invEps) (nisanOverlapParam m)),
      Nat.Prime q ∧
      q * q ≤ nisanSeedBound d S m invEps ∧
      ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
        |NisanZuckermanExtractorCore.probEvent (nisanPRGDist D) C.eval -
          NisanZuckermanExtractorCore.probEvent
            (NisanZuckermanExtractorCore.unifDist (Fin m → Bool)) C.eval| ≤
          (1 : ℚ) / (invEps : ℚ) := by
  obtain ⟨q, D, hq, hseed, hfool⟩ := nisan91_unconditional_ac0_prg d S m invEps hm heps
  refine ⟨q, D, hq, hseed, fun C hwf hdep hsz => ?_⟩
  rw [probEvent_nisanPRGDist_eq_genProb, probEvent_unifDist_eq_unifProb]
  exact hfool C hwf hdep hsz

/-- **Side-by-Side Unconditional PRG Contrast — Nisan (`1991`) `AC⁰` PRG vs. Nisan–Zuckerman (`1996`)
Space-Bounded ROBP PRG:**
Unites Nisan's polylog-seed unconditional `AC⁰` PRG (`t ≤ nisanSeedBound d S m invEps` for
arbitrary stretch `m`) with Nisan–Zuckerman's `O_c(S) → S ^ c` polynomial-stretch ROBP PRG from
`PNP.SpaceBoundedPRGNisanZuckermanAtlas`. -/
theorem nisan91_vs_nisan_zuckerman_prg_contrast :
    (∀ d S m invEps : Nat, 1 ≤ m → 1 ≤ invEps →
      ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m invEps) (nisanOverlapParam m)),
        Nat.Prime q ∧ q * q ≤ nisanSeedBound d S m invEps ∧
        ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
          |NisanZuckermanExtractorCore.probEvent (nisanPRGDist D) C.eval -
            NisanZuckermanExtractorCore.probEvent
              (NisanZuckermanExtractorCore.unifDist (Fin m → Bool)) C.eval| ≤
            (1 : ℚ) / (invEps : ℚ)) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
        NisanZuckermanBlockSourcePRG.robpFools (2 ^ S) (S ^ c)
          (NisanZuckermanRLVsSpacePRG.nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c)) :=
  ⟨nisan91_fools_ac0_in_nzDist,
   SpaceBoundedPRGNisanZuckermanAtlas.nz_prg_hierarchy_pillar.2.2.2.2⟩

end NisanZuckermanBridge

/-! ## Section 4: Bridge to `PNP.NaturalProofsBarrier` & `PNP.GrandBarrierSynthesis` -/

section NaturalProofsAndBarriersBridge

/-- **Nisan (`1991`) PRG Hitting Natural Properties (`nisan91_prg_hits_ac0_natural_property`):**
For any `NaturalProofsBarrier.TruthTableProperty` `P` that is `UsefulAgainstBitSize P S_use` and
`LargeDensity P invDenom`, if slice `n ≥ n₀` is computed by a well-formed depth-`≤ d`,
size-`≤ S_ac0` `AC0Circuit (2 ^ n)` and `invDenom n < invEps`, then Nisan's unconditional PRG
with polylog seed `q * q ≤ nisanSeedBound d S_ac0 (2 ^ n) invEps` outputs a `2 ^ n`-bit truth
table accepted by `P n`, and therefore outside `ConstructiveKarpLipton.HasCircuitOfBitSize _ n (S_use n)`. -/
theorem nisan91_prg_hits_ac0_natural_property
    {S_use invDenom : Nat → Nat} {P : NaturalProofsBarrier.TruthTableProperty}
    (hUse : NaturalProofsBarrier.UsefulAgainstBitSize P S_use)
    (hLarge : NaturalProofsBarrier.LargeDensity P invDenom) :
    ∃ n₀ : Nat, ∀ (n d S_ac0 invEps : Nat), n₀ ≤ n → 1 ≤ invEps → invDenom n < invEps →
      ∀ C : AC0Circuit (2 ^ n), C.WellFormed → C.depth ≤ d → C.size ≤ S_ac0 →
        (∀ v : Fin (2 ^ n) → Bool, C.eval v = P n (HardnessVsRandomnessNW.finVecToWord v)) →
        ∃ (q : Nat)
          (D : NisanDesign (2 ^ n) (q * q) (nisanBlockSize d S_ac0 (2 ^ n) invEps)
            (nisanOverlapParam (2 ^ n))),
          Nat.Prime q ∧
          q * q ≤ nisanSeedBound d S_ac0 (2 ^ n) invEps ∧
          ∃ z : Fin (q * q) → Bool,
            ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
                (ConstructiveKarpLipton.evalTable n
                  (HardnessVsRandomnessNW.finVecToWord (nisanAC0PRG D z)))
                n (S_use n) := by
  obtain ⟨n₀, hn₀⟩ := hUse
  refine ⟨n₀, fun n d S_ac0 invEps hn heps hinv C hwf hdep hsz hCeq => ?_⟩
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨q, D, hq, hseed, hfool⟩ :=
    nisan91_unconditional_ac0_prg d S_ac0 (2 ^ n) invEps h2n_pos heps
  refine ⟨q, D, hq, hseed, ?_⟩
  -- Compare `unifProb C.eval` with `uniformHits P n / 2 ^ (2 ^ n)`.
  have hhits : NaturalProofsBarrier.uniformHits P n =
      (Finset.univ.filter (fun v : Fin (2 ^ n) → Bool => C.eval v = true)).card := by
    unfold NaturalProofsBarrier.uniformHits NaturalProofsBarrier.allTruthTables
    have hnd : ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter (P n)).Nodup :=
      (ConstructiveKarpLipton.wordsOfLen_nodup (2 ^ n)).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij
      (fun T _ => HardnessVsRandomnessNW.wordToFinVec (2 ^ n) T) ?_ ?_ ?_
    · intro T hT
      have hTm := List.mem_filter.mp (List.mem_toFinset.mp hT)
      have hlen : T.length = 2 ^ n :=
        (ConstructiveKarpLipton.mem_wordsOfLen_iff (2 ^ n) T).mp hTm.1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hCeq, HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen]
      exact hTm.2
    · intro T₁ hT₁ T₂ hT₂ heq
      have hlen₁ : T₁.length = 2 ^ n :=
        (ConstructiveKarpLipton.mem_wordsOfLen_iff (2 ^ n) T₁).mp
          (List.mem_filter.mp (List.mem_toFinset.mp hT₁)).1
      have hlen₂ : T₂.length = 2 ^ n :=
        (ConstructiveKarpLipton.mem_wordsOfLen_iff (2 ^ n) T₂).mp
          (List.mem_filter.mp (List.mem_toFinset.mp hT₂)).1
      rw [← HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen₁,
        ← HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen₂, heq]
    · intro v hv
      have hvt := (Finset.mem_filter.mp hv).2
      refine ⟨HardnessVsRandomnessNW.finVecToWord v, ?_,
        HardnessVsRandomnessNW.wordToFinVec_finVecToWord v⟩
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨(ConstructiveKarpLipton.mem_wordsOfLen_iff (2 ^ n) _).mpr
        (HardnessVsRandomnessNW.finVecToWord_length v), ?_⟩
      rw [← hCeq v]; exact hvt
  have hlarge_n := hLarge n
  rw [hhits] at hlarge_n
  have hinv_pos : 1 ≤ invDenom n := by
    by_contra h0
    have h0' : invDenom n = 0 := by omega
    rw [h0', Nat.zero_mul] at hlarge_n
    have hpos : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_two_pow
    omega
  have hunif_ge : (1 : ℚ) / (invDenom n : ℚ) ≤ unifProb C.eval := by
    unfold unifProb
    have hq_large : ((2 ^ (2 ^ n) : Nat) : ℚ) ≤
        (invDenom n : ℚ) *
          ((Finset.univ.filter (fun v : Fin (2 ^ n) → Bool => C.eval v = true)).card : ℚ) := by
      exact_mod_cast hlarge_n
    rw [div_le_div_iff₀ (by exact_mod_cast hinv_pos) (by positivity)]
    push_cast at hq_large ⊢
    linarith
  have hgap := (abs_sub_le_iff.mp (hfool C hwf hdep hsz)).2
  have hfrac_lt : (1 : ℚ) / (invEps : ℚ) < (1 : ℚ) / (invDenom n : ℚ) := by
    have hlt_q : (invDenom n : ℚ) < (invEps : ℚ) := by exact_mod_cast hinv
    exact one_div_lt_one_div_of_lt (by exact_mod_cast hinv_pos) hlt_q
  have hgen_pos : 0 < genProb (nisanAC0PRG D) C.eval := by linarith
  have hex_seed : ∃ z : Fin (q * q) → Bool, C.eval (nisanAC0PRG D z) = true := by
    by_contra hnone
    push Not at hnone
    have hempty : Finset.univ.filter
        (fun z : Fin (q * q) → Bool => C.eval (nisanAC0PRG D z) = true) = ∅ := by
      ext z; simp [hnone z]
    unfold genProb at hgen_pos
    rw [hempty] at hgen_pos
    simp at hgen_pos
  obtain ⟨z, hz⟩ := hex_seed
  refine ⟨z, fun hcirc => ?_⟩
  obtain ⟨O, hO_sz, hO_wf, hO_vc, hO_eval⟩ := hcirc
  have htab_eq : ConstructiveKarpLipton.circuitTable n O =
      HardnessVsRandomnessNW.finVecToWord (nisanAC0PRG D z) := by
    calc ConstructiveKarpLipton.circuitTable n O
        = (ConstructiveKarpLipton.wordsOfLen n).map (ConstructiveKarpLipton.evalPure O) := rfl
      _ = (ConstructiveKarpLipton.wordsOfLen n).map
            (ConstructiveKarpLipton.evalTable n
              (HardnessVsRandomnessNW.finVecToWord (nisanAC0PRG D z))) := by
          apply List.map_congr_left
          intro w hw
          exact hO_eval w ((ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw)
      _ = HardnessVsRandomnessNW.finVecToWord (nisanAC0PRG D z) :=
          ConstructiveKarpLipton.map_evalTable_eq_of_length
            (HardnessVsRandomnessNW.finVecToWord_length (nisanAC0PRG D z))
  have hfalse : P n (HardnessVsRandomnessNW.finVecToWord (nisanAC0PRG D z)) = false := by
    rw [← htab_eq]
    exact hn₀ n hn O hO_wf hO_vc hO_sz
  rw [hCeq] at hz
  rw [hfalse] at hz
  cases hz

/-- **Natural-Proofs Contrast & Grand Barrier Synthesis
(`nisan91_natural_proofs_and_grand_barrier_synthesis`):**
Unites four complementary landmark facts:
1. Nisan's unconditional polylog-seed `AC⁰` PRG (`nisan91_unconditional_ac0_prg`) exists precisely
   because `PARITY ∉ AC⁰` holds unconditionally and `AC⁰` admits no cryptographic PRFs;
2. `AC0ParityLowerBound.ac0_prf_distinguished` proves every polynomial-size `AC⁰` PRF ensemble is
   unconditionally distinguished by `rsApproxProp` with advantage `≥ 1 / 2`;
3. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` proves that for stronger circuit
   classes (`TC⁰` / `P/poly`) supporting secure PRFs, no constructive large natural property can
   yield lower bounds;
4. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` captures the
   choice-free constructive circuit lower bounds outside the natural-proofs barrier. -/
theorem nisan91_natural_proofs_and_grand_barrier_synthesis :
    (∀ d S m invEps : Nat, 1 ≤ m → 1 ≤ invEps →
      ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m invEps) (nisanOverlapParam m)),
        Nat.Prime q ∧ q * q ≤ nisanSeedBound d S m invEps ∧
        ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
          distAdv (nisanAC0PRG D) C.eval ≤ (1 : ℚ) / (invEps : ℚ)) ∧
    (∀ (d A k : Nat) (F : AC0ParityLowerBound.AC0PRFEnsemble d (fun n => A * (n + 2) ^ k)),
      ∃ n₀ : Nat, ∀ n ≥ n₀,
        AC0ParityLowerBound.ac0PrfHits F AC0ParityLowerBound.rsApproxProp n = 0 ∧
        2 ^ (2 ^ n) ≤ 2 * NaturalProofsBarrier.uniformHits AC0ParityLowerBound.rsApproxProp n ∧
        2 ^ (2 ^ n) * F.seedCount n ≤
          2 * (NaturalProofsBarrier.uniformHits AC0ParityLowerBound.rsApproxProp n * F.seedCount n -
            AC0ParityLowerBound.ac0PrfHits F AC0ParityLowerBound.rsApproxProp n * 2 ^ (2 ^ n))) ∧
    (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
           NaturalProofsBarrier.LargeDensity P invDenom ∧
           NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    ¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang :=
  ⟨nisan91_unconditional_ac0_prg,
   AC0ParityLowerBound.ac0_prf_distinguished,
   fun F hSec P => NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end NaturalProofsAndBarriersBridge

/-! ## Section 5: Master Capstone Atlas -/

section MasterCapstone

/-- **Master Capstone (`ac0_pseudorandom_bits_nisan91_grand_atlas`):**
Unites Nisan (`1991`)'s unconditional polylogarithmic-seed `AC⁰` PRG (both formula-collapse
`O_d((log(S · m / ε)) ^ (2 * d + 2))` and circuit-composition `O_d((log(S · m / ε)) ^ (2 * d + 6))`
routes), quasipolynomial `AC⁰`-`BPP` derandomization, concrete seed-compressing designs
(`concreteDesign7`, `concreteDesign11`), depth-`1` `OR` vs. `AC⁰[2]` `PARITY` sharpness witnesses,
and verified bridges into `HardnessVsRandomnessNW`, `AC0ParityLowerBound`,
`NisanZuckermanExtractorCore`, `SpaceBoundedPRGNisanZuckermanAtlas`, `NaturalProofsBarrier`, and
`GrandBarrierSynthesis`. -/
theorem ac0_pseudorandom_bits_nisan91_grand_atlas :
    -- (1) Unconditional polylog-seed `AC⁰` PRG & quasipolynomial `AC⁰`-`BPP` derandomization:
    ((∀ d S m invEps : Nat, 1 ≤ m → 1 ≤ invEps →
        ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m invEps) (nisanOverlapParam m)),
          Nat.Prime q ∧ q * q ≤ nisanSeedBound d S m invEps ∧
          ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
            distAdv (nisanAC0PRG D) C.eval ≤ (1 : ℚ) / (invEps : ℚ)) ∧
     (∀ d S m : Nat, 1 ≤ m →
        ∃ (t : Nat) (G : (Fin t → Bool) → (Fin m → Bool)),
          t ≤ nisanSeedBound d S m 7 ∧
          2 ^ t ≤ 2 ^ nisanSeedBound d S m 7 ∧
          ∀ (C : AC0Circuit m) (ans : Bool),
            C.WellFormed → C.depth ≤ d → C.size ≤ S →
            HasBoundedError C.eval ans → detDecidePRG G C = ans)) ∧
    -- (2) Concrete non-vacuity (`q = 11, a = 2`: `121 → 1,331`) & `OR` vs. `AC⁰[2]` sharpness:
    ((121 < 1331 ∧
      (∀ i : Fin 1331, (concreteDesign11.sets i).card = 11) ∧
      (∀ i j : Fin 1331, i ≠ j →
        (concreteDesign11.sets i ∩ concreteDesign11.sets j).card ≤ 2)) ∧
     (∀ m invEps : Nat, 1 ≤ m → 1 ≤ invEps →
        let t := min m (Nat.log 2 invEps + 1)
        ∃ ht : 0 < t, t ≤ Nat.log 2 invEps + 1 ∧
          distAdv (nisanAC0PRG (NisanDesign.singletonDesign m t ht)) (orCircuit m).eval ≤
            (1 : ℚ) / (invEps : ℚ)) ∧
     (∃ K : Finset (Fin 1331), K.Nonempty ∧
        (∀ z : Fin 121 → Bool, parityOnSet K (nisanAC0PRG concreteDesign11 z) = false) ∧
        distAdv (nisanAC0PRG concreteDesign11) (parityOnSet K) = (1 : ℚ) / 2)) ∧
    -- (3) Published `AC0ParityLowerBound` compiler bridge & `HardnessVsRandomnessNW` bridge:
    ((∀ d S m invEps : Nat, 1 ≤ m → 1 ≤ invEps →
        ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m invEps) (nisanOverlapParam m)),
          Nat.Prime q ∧ q * q ≤ nisanSeedBound d S m invEps ∧
          ∀ C : AC0ParityLowerBound.AC0Circuit,
            C.WellFormed → C.varCount = m → IsPureAC0 C → C.depth ≤ d → C.gates.length ≤ S →
            distAdv (nisanAC0PRG D) (fun y => C.eval (HardnessVsRandomnessNW.finVecToWord y)) ≤
              (1 : ℚ) / (invEps : ℚ)) ∧
     (∀ d S m invEps : Nat, 1 ≤ m → 1 ≤ invEps →
        ∃ (q : Nat)
          (D : NisanDesign m (q * q) (nisanBlockSize d S m (invEps + 1)) (nisanOverlapParam m)),
          Nat.Prime q ∧
          HardnessVsRandomnessNW.IsNWDesign m (q * q) (nisanBlockSize d S m (invEps + 1))
            (nisanOverlapParam m) D.sets ∧
          q * q ≤ nisanSeedBound d S m (invEps + 1) ∧
          ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
            ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv (q * q) m
                (HardnessVsRandomnessNW.nwGen D.sets
                  (parityVec (n := nisanBlockSize d S m (invEps + 1)))) C.eval invEps)) ∧
    -- (4) Space-bounded PRG contrast & Natural Proofs / Grand Barrier synthesis:
    ((∀ c : Nat, 1 ≤ c →
        ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
          NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
          NisanZuckermanBlockSourcePRG.robpFools (2 ^ S) (S ^ c)
            (NisanZuckermanRLVsSpacePRG.nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c)) ∧
     (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
        NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : NaturalProofsBarrier.TruthTableProperty,
          ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
             NaturalProofsBarrier.LargeDensity P invDenom ∧
             NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     ¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨nisan91_unconditional_ac0_prg, nisan91_ac0_bpp_derandomization⟩,
   ⟨concreteDesign11_spec, depth1_or_fooled_by_log_seed, ac0_mod2_breaks_concreteDesign11⟩,
   ⟨nisan91_fools_published_ac0Circuit, nisan91_unconditional_nw_ac0_prg⟩,
   ⟨nisan91_vs_nisan_zuckerman_prg_contrast.2,
    nisan91_natural_proofs_and_grand_barrier_synthesis.2.2.1,
    nisan91_natural_proofs_and_grand_barrier_synthesis.2.2.2⟩⟩

end MasterCapstone

end PNP.AC0PseudorandomBitsNisan91Atlas
