/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SSWX19BooleanEnergyCore
import PNP.BBCMWQuantumVsDetQueryTheorem

/-!
# Boolean Circuit Energy Upper Bounds from Decision Trees (`SSWX19` §4.1)

This module formalizes the two constructive decision-tree-to-circuit upper bounds in Section 4.1
of Sun, Sun, Wu, and Xia (*COCOON '19* / *J. Comb. Optim. '22*, `arXiv:1810.03811`,
`doi:10.48550/arXiv.1810.03811`):

1. **Balanced One-Hot `OR`-Tree (`balancedOrAux`, `clog2`):**
   - Evaluates the disjunction of a nonempty wire list `ws` using only `.or` gates, using at most
     `clog2 ws.length` active gates whenever at most one wire in `ws` evaluates to `true`.
2. **`[SSWX19-E1]` Tight Linear Upper Bound (`sswx19_thm3_energy_le_n_plus_two_dt`):**
   - Compresses redundant same-leaf branches via `collapseDT`, avoiding the naive `2 ^ d` mistake
     when constant functions or full-true sibling leaves occur.
   - Proves `detDepth f = 0 → energyComplexity f = 0` and, for `0 < detDepth f`,
     `energyComplexity f ≤ n + 2 * detDepth f - 2` (hence both `≤ n - 2 + 2 * detDepth f` and
     `≤ 3 * n - 2`).
3. **`[SSWX19-E2]` Uniform Quadratic Depth Upper Bound (`sswx19_thm1_energy_le_dt_sq`):**
   - Pads any decision tree to uniform complete binary depth `D = detDepth f` (`UTree n D`),
     maintains a one-hot active path prefix level by level using `k + 3` active gates at level `k`
     (`1` selector `∧₂` + `k` selector `balancedOr` + `1` shared `¬` + `1` child prefix `∧₂`),
     and aggregates accepting leaves via `balancedOr` (`≤ D` active gates).
   - Proves `energyComplexity f ≤ detDepth f * (detDepth f - 1) / 2 + 4 * detDepth f - 2`
     whenever `0 < detDepth f`.
-/

namespace PNP.SSWX19DecisionTreeEnergyUB

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn HasDTDepth)
open PNP.BBCMWQuantumVsDetQueryTheorem (detDepth hasDTDepth_detDepth detDepth_le hasDTDepth_n
  hasDTDepth_const)
open PNP.NearMaxCircuitAndLinearBounds
open PNP.SSWX19BooleanEnergyCore

/-! ## Section 1: Ceiling Binary Logarithm & Balanced One-Hot `OR` Trees -/

/-- Ceiling base-`2` logarithm `⌈log₂ k⌉` (`0` for `k ≤ 1`). -/
def clog2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => clog2 ((k + 3) / 2) + 1
termination_by k => k
decreasing_by omega

/-- `clog2 k` equals `0` for `k ≤ 1`. -/
theorem clog2_le_one {k : Nat} (hk : k ≤ 1) : clog2 k = 0 := by
  rcases k with _ | _ | k
  · rw [clog2]
  · rw [clog2]
  · omega

/-- Step recurrence `clog2 k = clog2 ((k + 1) / 2) + 1` for `2 ≤ k`. -/
theorem clog2_succ_two {k : Nat} (hk : 2 ≤ k) : clog2 k = clog2 ((k + 1) / 2) + 1 := by
  rcases k with _ | _ | k
  · omega
  · omega
  · rw [clog2]

/-- Monotonicity of `clog2`. -/
theorem clog2_mono : ∀ {a b : Nat}, a ≤ b → clog2 a ≤ clog2 b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
      intro b hab
      by_cases ha : a ≤ 1
      · rw [clog2_le_one ha]; exact Nat.zero_le _
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        rw [clog2_succ_two ha2, clog2_succ_two hb2]
        exact Nat.succ_le_succ (ih ((a + 1) / 2) (by omega) (by omega))

/-- Exact binary-power bound `k ≤ 2 ^ d ↔ clog2 k ≤ d`. -/
theorem clog2_le_iff_le_pow : ∀ (k d : Nat), clog2 k ≤ d ↔ k ≤ 2 ^ d := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro d
      by_cases hk1 : k ≤ 1
      · rw [clog2_le_one hk1]
        have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        constructor <;> intro _ <;> omega
      · have hk2 : 2 ≤ k := by omega
        rw [clog2_succ_two hk2]
        cases d with
        | zero =>
            simp only [Nat.pow_zero]
            constructor <;> intro h <;> omega
        | succ d =>
            rw [Nat.add_le_add_iff_right, ih ((k + 1) / 2) (by omega) d, Nat.pow_succ']
            omega

/-- Exact identity `clog2 (2 ^ d) = d`. -/
theorem clog2_two_pow (d : Nat) : clog2 (2 ^ d) = d := by
  apply Nat.le_antisymm
  · exact (clog2_le_iff_le_pow (2 ^ d) d).mpr (Nat.le_refl _)
  · by_contra hlt
    have h1 : clog2 (2 ^ d) ≤ d - 1 := by omega
    have h2 : 2 ^ d ≤ 2 ^ (d - 1) := (clog2_le_iff_le_pow (2 ^ d) (d - 1)).mp h1
    have hd_pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hp
      · rw [Nat.pow_zero, clog2_le_one (le_rfl)] at hlt; exact absurd (Nat.zero_le _) hlt
      · exact hp
    have hpow : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

/-- Count how many wires in `ws` currently hold `true` in `vals`. -/
def wireTrueCount (vals : List Bool) (ws : List Nat) : Nat :=
  (ws.map fun w => OracleCircuit.lookup vals w).count true

private theorem wireTrueCount_append (vals : List Bool) (ws₁ ws₂ : List Nat) :
    wireTrueCount vals (ws₁ ++ ws₂) = wireTrueCount vals ws₁ + wireTrueCount vals ws₂ := by
  simp [wireTrueCount, List.map_append, List.count_append]

private theorem wireAny_iff_wireTrueCount_pos (vals : List Bool) (ws : List Nat) :
    (ws.any fun w => OracleCircuit.lookup vals w) = true ↔ 0 < wireTrueCount vals ws := by
  unfold wireTrueCount
  rw [List.any_eq_true, Nat.pos_iff_ne_zero, ne_eq, List.count_eq_zero, List.mem_map]
  constructor
  · rintro ⟨w, hw, hval⟩ hmem
    exact hmem ⟨w, hw, hval⟩
  · intro hne
    by_contra hnone
    apply hne
    rintro ⟨w, hw, hval⟩
    exact hnone ⟨w, hw, hval⟩

private theorem wireTrueCount_congr {vals₁ vals₂ : List Bool} {ws : List Nat}
    (h : ∀ w ∈ ws, OracleCircuit.lookup vals₁ w = OracleCircuit.lookup vals₂ w) :
    wireTrueCount vals₁ ws = wireTrueCount vals₂ ws := by
  unfold wireTrueCount
  rw [List.map_congr_left h]

/-- Build a balanced `.or` reduction over `ws` starting at next gate index `base`, returning
`(outputWire, appendedGates)`. On singletons `[w]`, emits zero gates and returns `(w, [])`. -/
def balancedOrAux : List Nat → Nat → Nat × List StdGateOp
  | [], base => (base, [.const false])
  | [w], _ => (w, [])
  | a :: b :: rest, base =>
      let ws := a :: b :: rest
      let m := ws.length / 2
      let left := balancedOrAux (ws.take m) base
      let right := balancedOrAux (ws.drop m) (base + left.2.length)
      let outW := base + left.2.length + right.2.length
      (outW, left.2 ++ right.2 ++ [.or left.1 right.1])
termination_by ws _ => ws.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

/-- Predicate asserting all gates in `gs` are inner `.and`/`.or` gates (`isNot = false`, `isConst = false`). -/
def allMonotoneInner (gs : List StdGateOp) : Prop :=
  ∀ g ∈ gs, g.isInnerGate = true ∧ g.isNot = false ∧ g.isConst = false

/-- Complete correctness, well-formedness, and one-hot energy bound for `balancedOrAux`. -/
theorem balancedOrAux_spec :
    ∀ (ws : List Nat) (_hw_ne : ws ≠ []) (base : Nat) (_hmem : ∀ w ∈ ws, w < base),
      let res := balancedOrAux ws base
      res.1 < base + res.2.length ∧
      (∀ (i : Nat) (hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      allMonotoneInner res.2 ∧
      ∀ (vals : List Bool) (_hv : vals.length = base),
        let vals' := evalStdGates res.2 vals
        OracleCircuit.lookup vals' res.1 = (ws.any fun w => OracleCircuit.lookup vals w) ∧
        (wireTrueCount vals ws ≤ 1 →
          energyOnAux res.2 vals ≤
            if ws.any fun w => OracleCircuit.lookup vals w then clog2 ws.length else 0) := by
  intro ws
  induction hlen_eq : ws.length using Nat.strong_induction_on generalizing ws with
  | h k ih =>
      intro hw_ne base hmem
      cases ws with
      | nil => exact absurd rfl hw_ne
      | cons a tl =>
          cases tl with
          | nil =>
              simp only [balancedOrAux, List.length_nil, Nat.add_zero]
              refine ⟨hmem a List.mem_cons_self, (fun _ hi => by cases hi),
                (fun _ hg => by cases hg), fun vals _ => ?_⟩
              simp [evalStdGates, energyOnAux, List.any_cons]
          | cons b rest =>
              let ws := a :: b :: rest
              let m := ws.length / 2
              have hm_lt : m < ws.length := by
                have h2 : 2 ≤ ws.length := by simp [ws]
                dsimp only [m]; omega
              have hdrop_lt : (ws.drop m).length < ws.length := by
                have h2 : 2 ≤ ws.length := by simp [ws]
                simp only [List.length_drop]; dsimp only [m]; omega
              have htake_ne : ws.take m ≠ [] := by
                intro heq
                have hlen0 : (ws.take m).length = 0 := by rw [heq]; rfl
                rw [List.length_take] at hlen0
                have h2 : 2 ≤ ws.length := by simp [ws]
                dsimp only [m] at hlen0; omega
              have hdrop_ne : ws.drop m ≠ [] := by
                intro heq
                have hlen0 : (ws.drop m).length = 0 := by rw [heq]; rfl
                rw [List.length_drop] at hlen0
                have h2 : 2 ≤ ws.length := by simp [ws]
                dsimp only [m] at hlen0; omega
              have htake_mem : ∀ w ∈ ws.take m, w < base := fun w hw =>
                hmem w (List.mem_of_mem_take hw)
              have hdrop_mem : ∀ w ∈ ws.drop m, w < base + (balancedOrAux (ws.take m) base).2.length :=
                fun w hw => lt_of_lt_of_le (hmem w (List.mem_of_mem_drop hw)) (Nat.le_add_right _ _)
              have ihL := ih (ws.take m).length (hlen_eq ▸ by
                rw [List.length_take]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hm_lt)
                (ws.take m) rfl htake_ne base htake_mem
              have ihR := ih (ws.drop m).length (hlen_eq ▸ hdrop_lt)
                (ws.drop m) rfl hdrop_ne (base + (balancedOrAux (ws.take m) base).2.length) hdrop_mem
              set resL := balancedOrAux (ws.take m) base
              set resR := balancedOrAux (ws.drop m) (base + resL.2.length)
              have hdef : balancedOrAux ws base =
                  (base + resL.2.length + resR.2.length, resL.2 ++ resR.2 ++ [.or resL.1 resR.1]) := by
                simp only [balancedOrAux, ws, m, resL, resR]
              change _ ∧ _ ∧ _ ∧ _
              rw [hdef]
              have hwR_lt : resR.1 < base + resL.2.length + resR.2.length := by
                have := ihR.1; omega
              have hwL_lt : resL.1 < base + resL.2.length + resR.2.length :=
                lt_of_lt_of_le ihL.1 (Nat.le_add_right _ _)
              refine ⟨by simp; omega, ?_, ?_, ?_⟩
              · intro i hi
                simp only [List.length_append, List.length_singleton] at hi
                by_cases hi1 : i < resL.2.length
                · rw [List.getElem_append_left (by simp [List.length_append]; omega),
                    List.getElem_append_left hi1]
                  exact ihL.2.1 i hi1
                · by_cases hi2 : i < resL.2.length + resR.2.length
                  · rw [List.getElem_append_left (by simp [List.length_append]; omega),
                      List.getElem_append_right (Nat.le_of_not_lt hi1)]
                    have hri := ihR.2.1 (i - resL.2.length) (by omega)
                    have hid : base + resL.2.length + (i - resL.2.length) = base + i := by omega
                    exact hid ▸ hri
                  · have hi_last : i = resL.2.length + resR.2.length := by omega
                    subst hi_last
                    let gs := resL.2 ++ resR.2 ++ [StdGateOp.or resL.1 resR.1]
                    have hgate :
                        gs[resL.2.length + resR.2.length]'(by simp [gs, List.length_append]) =
                          StdGateOp.or resL.1 resR.1 := by
                      dsimp only [gs]
                      rw [List.getElem_append_right (by simp)]
                      simp [List.length_append]
                    change StdGateOp.inputsLt (base + (resL.2.length + resR.2.length))
                      (gs[resL.2.length + resR.2.length]'(by
                        simp [gs, List.length_append])) = true
                    rw [hgate]
                    simp [StdGateOp.inputsLt]
                    omega
              · intro g hg
                simp only [List.mem_append, List.mem_singleton] at hg
                rcases hg with (hgL | hgR) | rfl
                · exact ihL.2.2.1 g hgL
                · exact ihR.2.2.1 g hgR
                · exact ⟨rfl, rfl, rfl⟩
              · intro vals hv
                let vals₁ := evalStdGates resL.2 vals
                let vals₂ := evalStdGates resR.2 vals₁
                have hv₁ : vals₁.length = base + resL.2.length := by
                  dsimp only [vals₁]; rw [evalStdGates_length, hv]
                have hv₂ : vals₂.length = base + resL.2.length + resR.2.length := by
                  dsimp only [vals₂]; rw [evalStdGates_length, hv₁, Nat.add_assoc]
                have ihLv := ihL.2.2.2 vals hv
                have ihRv := ihR.2.2.2 vals₁ hv₁
                have hresL_eq : OracleCircuit.lookup vals₂ resL.1 =
                    OracleCircuit.lookup vals₁ resL.1 := by
                  dsimp only [vals₂]
                  exact evalStdGates_prefix resR.2 vals₁ (hv₁.symm ▸ ihL.1)
                have hdrop_agree : ∀ w ∈ ws.drop m,
                    OracleCircuit.lookup vals₁ w = OracleCircuit.lookup vals w := fun w hw => by
                  dsimp only [vals₁]
                  exact evalStdGates_prefix resL.2 vals (hv.symm ▸ hmem w (List.mem_of_mem_drop hw))
                have hdrop_any :
                    ((ws.drop m).any fun w => OracleCircuit.lookup vals₁ w) =
                    ((ws.drop m).any fun w => OracleCircuit.lookup vals w) := by
                  apply Bool.eq_iff_iff.mpr
                  simp only [List.any_eq_true]
                  exact ⟨fun ⟨w, hw, hv'⟩ => ⟨w, hw, (hdrop_agree w hw).symm.trans hv'⟩,
                    fun ⟨w, hw, hv'⟩ => ⟨w, hw, (hdrop_agree w hw).trans hv'⟩⟩
                have hws_split : ws = ws.take m ++ ws.drop m := (List.take_append_drop m ws).symm
                have hany_split :
                    (ws.any fun w => OracleCircuit.lookup vals w) =
                      ((ws.take m).any (fun w => OracleCircuit.lookup vals w) ||
                        (ws.drop m).any (fun w => OracleCircuit.lookup vals w)) := by
                  conv_lhs => rw [hws_split, List.any_append]
                have heval_app :
                    evalStdGates (resL.2 ++ resR.2 ++ [.or resL.1 resR.1]) vals =
                      vals₂ ++ [OracleCircuit.lookup vals₁ resL.1 || OracleCircuit.lookup vals₂ resR.1] := by
                  rw [evalStdGates_append, evalStdGates_append]
                  dsimp only [evalStdGates, vals₁, vals₂, StdGateOp.eval]
                  rw [hresL_eq]
                refine ⟨?_, ?_⟩
                · dsimp only
                  rw [heval_app, lookup_append_singleton_eq hv₂, ihLv.1, ihRv.1,
                    hdrop_any, hany_split]
                · intro hcnt
                  rw [energyOnAux_append, energyOnAux_append, evalStdGates_append]
                  dsimp only [energyOnAux, StdGateOp.eval, StdGateOp.isInnerGate]
                  change energyOnAux resL.2 vals + energyOnAux resR.2 vals₁ +
                    ((if (true && (OracleCircuit.lookup vals₂ resL.1 ||
                        OracleCircuit.lookup vals₂ resR.1)) = true then 1 else 0) + 0) ≤ _
                  rw [hresL_eq, ihLv.1, ihRv.1, hdrop_any, hany_split]
                  have hcnt_sum :
                      wireTrueCount vals (ws.take m) + wireTrueCount vals (ws.drop m) =
                        wireTrueCount vals ws := by
                    rw [← wireTrueCount_append, ← hws_split]
                  have hcntR_eq : wireTrueCount vals₁ (ws.drop m) = wireTrueCount vals (ws.drop m) :=
                    wireTrueCount_congr hdrop_agree
                  have hcnt_ws : wireTrueCount vals ws ≤ 1 := hcnt
                  have heL := ihLv.2 (by omega)
                  have heR := ihRv.2 (by rw [hcntR_eq]; omega)
                  rw [hdrop_any] at heR
                  cases hL : (ws.take m).any fun w => OracleCircuit.lookup vals w <;>
                    cases hR : (ws.drop m).any fun w => OracleCircuit.lookup vals w
                  · rw [hL] at heL; rw [hR] at heR
                    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                      Bool.true_and, Nat.add_zero] at heL heR ⊢
                    omega
                  · have hw2 : 2 ≤ ws.length := by simp [ws]
                    have hcR : clog2 (ws.drop m).length + 1 ≤ clog2 ws.length := by
                      rw [clog2_succ_two hw2, Nat.add_le_add_iff_right]
                      apply clog2_mono; simp only [List.length_drop]; dsimp only [m]; omega
                    rw [hL] at heL; rw [hR] at heR
                    simp only [Bool.or_true, Bool.false_eq_true, ↓reduceIte,
                      Bool.true_and, Nat.add_zero] at heL heR ⊢
                    rw [hlen_eq.symm]
                    change energyOnAux resL.2 vals + energyOnAux resR.2 vals₁ + 1 ≤
                      clog2 ws.length
                    omega
                  · have hw2 : 2 ≤ ws.length := by simp [ws]
                    have hcL : clog2 (ws.take m).length + 1 ≤ clog2 ws.length := by
                      rw [clog2_succ_two hw2, Nat.add_le_add_iff_right]
                      apply clog2_mono; simp only [List.length_take]; dsimp only [m]; omega
                    rw [hL] at heL; rw [hR] at heR
                    simp only [Bool.or_false, Bool.false_eq_true,
                      ↓reduceIte, Bool.true_and, Nat.add_zero] at heL heR ⊢
                    rw [hlen_eq.symm]
                    change energyOnAux resL.2 vals + energyOnAux resR.2 vals₁ + 1 ≤
                      clog2 ws.length
                    omega
                  · exfalso
                    have hpL := (wireAny_iff_wireTrueCount_pos vals (ws.take m)).mp hL
                    have hpR := (wireAny_iff_wireTrueCount_pos vals (ws.drop m)).mp hR
                    omega

/-! ## Section 2: `[SSWX19-E1]` Theorem 3 — `EC(f) ≤ n - 2 + 2 · D(f)` -/

/-- Compress redundant branch nodes whose two children are identical leaves, guaranteeing that every
remaining non-leaf tree has at least one `true` leaf and at most `2 ^ (d - 1)` `true` leaves. -/
def collapseDT {n : Nat} : QueryDT n Bool → QueryDT n Bool
  | .leaf b => .leaf b
  | .branch q k =>
      let l := collapseDT (k false)
      let r := collapseDT (k true)
      match l, r with
      | .leaf b₁, .leaf b₂ =>
          if b₁ = b₂ then .leaf b₁ else .branch q (fun b => if b then r else l)
      | _, _ => .branch q (fun b => if b then r else l)

/-- `collapseDT t` computes the exact same function as `t`. -/
theorem collapseDT_eval {n : Nat} : ∀ (t : QueryDT n Bool) (x : Assignment n),
    (collapseDT t).eval x = t.eval x
  | .leaf _, _ => rfl
  | .branch q k, x => by
      have ihF := collapseDT_eval (k false) x
      have ihT := collapseDT_eval (k true) x
      dsimp only [collapseDT]
      cases hl : collapseDT (k false) with
      | branch q₁ k₁ =>
          cases hr : collapseDT (k true) with
          | leaf b₂ =>
              dsimp only [PNP.QueryTFNP.QueryDT.eval]
              cases hxq : x q <;> simp [← ihF, ← ihT, hl, hr, PNP.QueryTFNP.QueryDT.eval]
          | branch q₂ k₂ =>
              dsimp only [PNP.QueryTFNP.QueryDT.eval]
              cases hxq : x q <;> simp [← ihF, ← ihT, hl, hr, PNP.QueryTFNP.QueryDT.eval]
      | leaf b₁ =>
          cases hr : collapseDT (k true) with
          | branch q₂ k₂ =>
              dsimp only [PNP.QueryTFNP.QueryDT.eval]
              cases hxq : x q <;> simp [← ihF, ← ihT, hl, hr, PNP.QueryTFNP.QueryDT.eval]
          | leaf b₂ =>
              by_cases heq : b₁ = b₂
              · subst heq
                simp only [↓reduceIte, PNP.QueryTFNP.QueryDT.eval]
                cases hxq : x q <;> simp [← ihF, ← ihT, hl, hr, PNP.QueryTFNP.QueryDT.eval]
              · simp only [heq, ↓reduceIte, PNP.QueryTFNP.QueryDT.eval]
                cases hxq : x q <;> simp [← ihF, ← ihT, hl, hr, PNP.QueryTFNP.QueryDT.eval]

/-- `collapseDT` never increases decision-tree depth. -/
theorem collapseDT_depth_le {n : Nat} : ∀ t : QueryDT n Bool, dtDepth (collapseDT t) ≤ dtDepth t
  | .leaf _ => Nat.le_refl 0
  | .branch q k => by
      have ihF := collapseDT_depth_le (k false)
      have ihT := collapseDT_depth_le (k true)
      dsimp only [collapseDT, dtDepth]
      cases hl : collapseDT (k false) with
      | branch q₁ k₁ =>
          cases hr : collapseDT (k true) with
          | leaf b₂ =>
              simp [dtDepth]; rw [hl] at ihF; rw [hr] at ihT; simp only [dtDepth] at ihF ihT; omega
          | branch q₂ k₂ =>
              simp [dtDepth]; rw [hl] at ihF; rw [hr] at ihT; simp only [dtDepth] at ihF ihT; omega
      | leaf b₁ =>
          cases hr : collapseDT (k true) with
          | branch q₂ k₂ =>
              simp [dtDepth]; rw [hl] at ihF; rw [hr] at ihT; simp only [dtDepth] at ihF ihT; omega
          | leaf b₂ =>
              by_cases heq : b₁ = b₂
              · subst heq; simp [dtDepth]
              · simp [heq, dtDepth]

/-- Count of `true`-labeled leaves in a Boolean decision tree. -/
def oneLeaves {n : Nat} : QueryDT n Bool → Nat
  | .leaf b => if b then 1 else 0
  | .branch _ k => oneLeaves (k false) + oneLeaves (k true)

/-- Predicate asserting no `.branch` node has two identical `.leaf` children. -/
def NoSameLeafBranch {n : Nat} : QueryDT n Bool → Prop
  | .leaf _ => True
  | .branch _ k =>
      (∀ b₁ b₂, k false = .leaf b₁ → k true = .leaf b₂ → b₁ ≠ b₂) ∧
        NoSameLeafBranch (k false) ∧ NoSameLeafBranch (k true)

/-- Every collapsed tree `collapseDT t` satisfies `NoSameLeafBranch`. -/
theorem collapseDT_noSameLeafBranch {n : Nat} : ∀ t : QueryDT n Bool, NoSameLeafBranch (collapseDT t)
  | .leaf _ => trivial
  | .branch q k => by
      have ihF := collapseDT_noSameLeafBranch (k false)
      have ihT := collapseDT_noSameLeafBranch (k true)
      dsimp only [collapseDT]
      cases hl : collapseDT (k false) with
      | branch q₁ k₁ =>
          cases hr : collapseDT (k true) with
          | leaf b₂ =>
              dsimp only
              refine ⟨(fun _ _ h1 _ => by cases h1), ?_, trivial⟩
              rw [← hl]; exact ihF
          | branch q₂ k₂ =>
              dsimp only
              refine ⟨(fun _ _ h1 _ => by cases h1), ?_, ?_⟩
              · rw [← hl]; exact ihF
              · rw [← hr]; exact ihT
      | leaf b₁ =>
          cases hr : collapseDT (k true) with
          | branch q₂ k₂ =>
              dsimp only
              refine ⟨(fun _ _ _ h2 => by cases h2), trivial, ?_⟩
              rw [← hr]; exact ihT
          | leaf b₂ =>
              by_cases heq : b₁ = b₂
              · simp [heq, NoSameLeafBranch]
              · simp only [heq, ↓reduceIte, NoSameLeafBranch]
                refine ⟨(fun a₁ a₂ h1 h2 => ?_), trivial, trivial⟩
                cases h1; cases h2; exact heq

/-- Key `[SSWX19-E1]` tree bound: a collapsed decision tree of depth `d' > 0` has between
`1` and `2 ^ (d' - 1)` accepting leaves (strictly half of `2 ^ d'`). -/
theorem oneLeaves_bounds_of_noSameLeafBranch {n : Nat} :
    ∀ {t : QueryDT n Bool}, NoSameLeafBranch t → 0 < dtDepth t →
      1 ≤ oneLeaves t ∧ oneLeaves t ≤ 2 ^ (dtDepth t - 1)
  | .leaf _, _, hd => by simp [dtDepth] at hd
  | .branch q k, ⟨hneq, hF, hT⟩, _ => by
      dsimp only [dtDepth, oneLeaves]
      have hd1 : max (dtDepth (k false)) (dtDepth (k true)) + 1 - 1 =
          max (dtDepth (k false)) (dtDepth (k true)) := by omega
      rw [hd1]
      by_cases hz : dtDepth (k false) = 0 ∧ dtDepth (k true) = 0
      · cases hkF : k false with
        | branch _ _ => rw [hkF] at hz; simp [dtDepth] at hz
        | leaf b₁ =>
            cases hkT : k true with
            | branch _ _ => rw [hkT] at hz; simp [dtDepth] at hz
            | leaf b₂ =>
                have hdiff := hneq b₁ b₂ hkF hkT
                cases b₁ <;> cases b₂ <;> simp_all [dtDepth, oneLeaves]
      · have hmax_pos : 1 ≤ max (dtDepth (k false)) (dtDepth (k true)) := by omega
        set d' := max (dtDepth (k false)) (dtDepth (k true))
        have hF_bd : oneLeaves (k false) ≤ 2 ^ (d' - 1) := by
          rcases Nat.eq_zero_or_pos (dtDepth (k false)) with hzF | hpF
          · cases hkF : k false with
            | leaf b₁ =>
                have h1 : 1 ≤ 2 ^ (d' - 1) := Nat.one_le_pow _ 2 (by decide)
                cases b₁ <;> [exact Nat.zero_le _; exact h1]
            | branch _ _ => rw [hkF] at hzF; simp [dtDepth] at hzF
          · have ihF := (oneLeaves_bounds_of_noSameLeafBranch hF hpF).2
            exact ihF.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hT_bd : oneLeaves (k true) ≤ 2 ^ (d' - 1) := by
          rcases Nat.eq_zero_or_pos (dtDepth (k true)) with hzT | hpT
          · cases hkT : k true with
            | leaf b₂ =>
                have h1 : 1 ≤ 2 ^ (d' - 1) := Nat.one_le_pow _ 2 (by decide)
                cases b₂ <;> [exact Nat.zero_le _; exact h1]
            | branch _ _ => rw [hkT] at hzT; simp [dtDepth] at hzT
          · have ihT := (oneLeaves_bounds_of_noSameLeafBranch hT hpT).2
            exact ihT.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hmin1 : 1 ≤ oneLeaves (k false) + oneLeaves (k true) := by
          by_cases hpF : 0 < dtDepth (k false)
          · have := (oneLeaves_bounds_of_noSameLeafBranch hF hpF).1; omega
          · have hpT : 0 < dtDepth (k true) := by omega
            have := (oneLeaves_bounds_of_noSameLeafBranch hT hpT).1; omega
        have hsum : oneLeaves (k false) + oneLeaves (k true) ≤ 2 ^ d' := by
          have hd_eq : 2 ^ d' = 2 ^ (d' - 1) + 2 ^ (d' - 1) := by
            have hd_suc : d' = (d' - 1) + 1 := by omega
            conv_lhs => rw [hd_suc, Nat.pow_succ, Nat.mul_two]
          omega
        exact ⟨hmin1, hsum⟩

private def optCurVal (vals : List Bool) : Option Nat → Bool
  | none => true
  | some w => OracleCircuit.lookup vals w

/-- Compile root-to-`true`-leaf conjunction paths of `t` using precomputed input negations at
`n .. 2n - 1` (`litF = n + q`, `litT = q`). Starting with `cur = none` saves `1` `.and` gate on
every root-to-leaf path (`L - 1 ≤ dtDepth t - 1` active `.and` gates). -/
def thm3PathsAux (n : Nat) : QueryDT n Bool → Option Nat → Nat → List Nat × List StdGateOp
  | .leaf b, cur, base =>
      if b then
        match cur with
        | some w => ([w], [])
        | none => ([base], [.const true])
      else ([], [])
  | .branch q k, cur, base =>
      let litF := n + q.val
      let litT := q.val
      let stepF : Option Nat × List StdGateOp :=
        match cur with
        | none => (some litF, [])
        | some w => (some base, [.and w litF])
      let resF := thm3PathsAux n (k false) stepF.1 (base + stepF.2.length)
      let base2 := base + stepF.2.length + resF.2.length
      let stepT : Option Nat × List StdGateOp :=
        match cur with
        | none => (some litT, [])
        | some w => (some base2, [.and w litT])
      let resT := thm3PathsAux n (k true) stepT.1 (base2 + stepT.2.length)
      (resF.1 ++ resT.1, stepF.2 ++ resF.2 ++ stepT.2 ++ resT.2)

/-- Complete invariant for `thm3PathsAux`: path length, `inputsLt`, `ConstFree`, one-hot `true`-leaf
counts, and `dtDepth t - (if cur.isNone then 1 else 0)` active `.and`-gate energy. -/
theorem thm3PathsAux_spec {n : Nat} :
    ∀ (t : QueryDT n Bool) (cur : Option Nat) (base : Nat)
      (_hguard : cur.isSome = true ∨ 0 < dtDepth t)
      (_hbase : 2 * n ≤ base) (_hcur : ∀ w ∈ cur, w < base),
      let res := thm3PathsAux n t cur base
      res.1.length = oneLeaves t ∧
      (∀ w ∈ res.1, w < base + res.2.length) ∧
      (∀ (i : Nat) (hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      allMonotoneInner res.2 ∧
      ∀ (x : Assignment n) (vals : List Bool) (_hv : vals.length = base)
        (_hlits : ∀ i : Fin n, OracleCircuit.lookup vals i.val = x i ∧
          OracleCircuit.lookup vals (n + i.val) = !(x i)),
        let vals' := evalStdGates res.2 vals
        let p := optCurVal vals cur
        wireTrueCount vals' res.1 = (if p && t.eval x then 1 else 0) ∧
        energyOnAux res.2 vals ≤
          (if p then (if cur.isSome then dtDepth t else dtDepth t - 1) else 0)
  | .leaf false, some w, base, _, _, _ => by
      simp only [thm3PathsAux, oneLeaves, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, (fun _ h => by cases h), (fun _ hi => by cases hi), (fun _ h => by cases h),
        fun x vals _ _ => ⟨by simp [wireTrueCount, PNP.QueryTFNP.QueryDT.eval],
          by simp [energyOnAux]⟩⟩
  | .leaf true, some w, base, _, _, hcur => by
      have hw : w < base := hcur w rfl
      simp only [thm3PathsAux, oneLeaves, ↓reduceIte]
      refine ⟨rfl, (fun u hu => by simp at hu; subst hu; exact hw),
        (fun _ hi => by cases hi), (fun _ h => by cases h),
        fun x vals hv _ => ⟨?_, by simp [energyOnAux]⟩⟩
      simp only [wireTrueCount, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
        evalStdGates, optCurVal, PNP.QueryTFNP.QueryDT.eval, Bool.and_true]
      cases OracleCircuit.lookup vals w <;> rfl
  | .leaf _, none, _, hguard, _, _ => by simp [dtDepth] at hguard
  | .branch q k, cur, base, _, hbase, hcur => by
      let litF := n + q.val
      let litT := q.val
      have hlitF_lt : litF < base := by dsimp only [litF]; omega
      have hlitT_lt : litT < base := by dsimp only [litT]; omega
      let stepF : Option Nat × List StdGateOp :=
        match cur with | none => (some litF, []) | some w => (some base, [.and w litF])
      have hbase1 : 2 * n ≤ base + stepF.2.length := Nat.le_trans hbase (Nat.le_add_right _ _)
      have hcurF_mem : ∀ u ∈ stepF.1, u < base + stepF.2.length := by
        cases cur with
        | none => intro u hu; dsimp only [stepF] at hu; simp at hu; subst hu; exact hlitF_lt
        | some w => intro u hu; dsimp only [stepF] at hu; simp at hu; subst hu; dsimp only [stepF]; simp
      have hcurF_some : stepF.1.isSome = true := by cases cur <;> rfl
      have ihF := thm3PathsAux_spec (k false) stepF.1 (base + stepF.2.length)
        (Or.inl hcurF_some) hbase1 hcurF_mem
      set resF := thm3PathsAux n (k false) stepF.1 (base + stepF.2.length)
      let base2 := base + stepF.2.length + resF.2.length
      have hbase2 : 2 * n ≤ base2 := by dsimp only [base2]; omega
      let stepT : Option Nat × List StdGateOp :=
        match cur with | none => (some litT, []) | some w => (some base2, [.and w litT])
      have hcurT_mem : ∀ u ∈ stepT.1, u < base2 + stepT.2.length := by
        cases cur with
        | none =>
            intro u hu; dsimp only [stepT] at hu; simp at hu; subst hu
            exact lt_of_lt_of_le hlitT_lt (by dsimp only [base2]; omega)
        | some w =>
            intro u hu; dsimp only [stepT] at hu; simp at hu; subst hu; dsimp only [stepT]; simp
      have hcurT_some : stepT.1.isSome = true := by cases cur <;> rfl
      have ihT := thm3PathsAux_spec (k true) stepT.1 (base2 + stepT.2.length)
        (Or.inl hcurT_some) (Nat.le_trans hbase2 (Nat.le_add_right _ _)) hcurT_mem
      set resT := thm3PathsAux n (k true) stepT.1 (base2 + stepT.2.length)
      have hdef : thm3PathsAux n (.branch q k) cur base =
          (resF.1 ++ resT.1, stepF.2 ++ resF.2 ++ stepT.2 ++ resT.2) := by
        cases cur <;> simp only [thm3PathsAux, litF, litT, stepF, resF, base2, stepT, resT]
      change _ ∧ _ ∧ _ ∧ _ ∧ _
      rw [hdef]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, oneLeaves, ihF.1, ihT.1]
      · intro w hw
        rcases List.mem_append.mp hw with hwF | hwT
        · exact lt_of_lt_of_le (ihF.2.1 w hwF) (by simp only [List.length_append]; omega)
        · exact lt_of_lt_of_le (ihT.2.1 w hwT) (by simp only [List.length_append, base2]; omega)
      · intro i hi
        simp only [List.length_append] at hi
        by_cases h1 : i < stepF.2.length
        · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left h1]
          cases cur with
          | none => simp [stepF] at h1
          | some w =>
              have hlen1 : stepF.2 = [.and w litF] := rfl
              have hi0 : i = 0 := by simp [hlen1] at h1; exact h1
              subst hi0
              have hw := hcur w rfl
              simp [stepF, StdGateOp.inputsLt, hw, hlitF_lt]
        · by_cases h2 : i < stepF.2.length + resF.2.length
          · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_right (Nat.le_of_not_lt h1)]
            have hwf := ihF.2.2.1 (i - stepF.2.length) (by omega)
            have hid : base + stepF.2.length + (i - stepF.2.length) = base + i := by omega
            exact hid ▸ hwf
          · by_cases h3 : i < stepF.2.length + resF.2.length + stepT.2.length
            · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
                List.getElem_append_right (by simp only [List.length_append]; omega)]
              cases cur with
              | none => simp [stepT] at h3; omega
              | some w =>
                  have hlenT : stepT.2 = [StdGateOp.and w litT] := rfl
                  have hlenF : stepF.2 = [StdGateOp.and w litF] := rfl
                  have hi_eq : i = 1 + resF.2.length := by simp [hlenT, hlenF] at h2 h3; omega
                  have hi0 : i - (stepF.2 ++ resF.2).length = 0 := by
                    simp [hlenF, hi_eq]; omega
                  simp only [hlenT, hi0, List.getElem_cons_zero]
                  have hw : w < base2 := lt_of_lt_of_le (hcur w rfl) (by dsimp only [base2]; omega)
                  have hlt_eq : base2 = base + i := by
                    simp only [base2, hlenF, hi_eq, List.length_singleton]; omega
                  rw [← hlt_eq]
                  have hlitT_le : litT < base2 :=
                    lt_of_lt_of_le hlitT_lt (by dsimp only [base2]; omega)
                  simp [StdGateOp.inputsLt, hw, hlitT_le]
            · rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
              have hwt := ihT.2.2.1 (i - (stepF.2.length + resF.2.length + stepT.2.length)) (by omega)
              have hid : base2 + stepT.2.length +
                  (i - (stepF.2.length + resF.2.length + stepT.2.length)) = base + i := by
                dsimp only [base2]; omega
              rw [hid] at hwt
              simpa only [List.length_append] using hwt
      · intro g hg
        simp only [List.mem_append] at hg
        rcases hg with ((hg1 | hg2) | hg3) | hg4
        · cases cur with
          | none => simp [stepF] at hg1
          | some w => simp only [stepF, List.mem_singleton] at hg1; subst hg1; exact ⟨rfl, rfl, rfl⟩
        · exact ihF.2.2.2.1 g hg2
        · cases cur with
          | none => simp [stepT] at hg3
          | some w => simp only [stepT, List.mem_singleton] at hg3; subst hg3; exact ⟨rfl, rfl, rfl⟩
        · exact ihT.2.2.2.1 g hg4
      · intro x vals hv hlits
        let valsF₀ := evalStdGates stepF.2 vals
        let valsF := evalStdGates resF.2 valsF₀
        let valsT₀ := evalStdGates stepT.2 valsF
        let valsT := evalStdGates resT.2 valsT₀
        have hvF0 : valsF₀.length = base + stepF.2.length := by
          dsimp only [valsF₀]; rw [evalStdGates_length, hv]
        have hvF : valsF.length = base2 := by
          dsimp only [valsF, base2]; rw [evalStdGates_length, hvF0, Nat.add_assoc]
        have hvT0 : valsT₀.length = base2 + stepT.2.length := by
          dsimp only [valsT₀]; rw [evalStdGates_length, hvF]
        have hlitsF0 : ∀ i : Fin n, OracleCircuit.lookup valsF₀ i.val = x i ∧
            OracleCircuit.lookup valsF₀ (n + i.val) = !(x i) := fun i =>
          ⟨(evalStdGates_prefix stepF.2 vals (by rw [hv]; omega)).trans (hlits i).1,
           (evalStdGates_prefix stepF.2 vals (by rw [hv]; omega)).trans (hlits i).2⟩
        have hlitsF : ∀ i : Fin n, OracleCircuit.lookup valsF i.val = x i ∧
            OracleCircuit.lookup valsF (n + i.val) = !(x i) := fun i =>
          ⟨(evalStdGates_prefix resF.2 valsF₀ (by rw [hvF0]; omega)).trans (hlitsF0 i).1,
           (evalStdGates_prefix resF.2 valsF₀ (by rw [hvF0]; omega)).trans (hlitsF0 i).2⟩
        have hlitsT0 : ∀ i : Fin n, OracleCircuit.lookup valsT₀ i.val = x i ∧
            OracleCircuit.lookup valsT₀ (n + i.val) = !(x i) := fun i =>
          ⟨(evalStdGates_prefix stepT.2 valsF (by rw [hvF]; omega)).trans (hlitsF i).1,
           (evalStdGates_prefix stepT.2 valsF (by rw [hvF]; omega)).trans (hlitsF i).2⟩
        have ihFv := ihF.2.2.2.2 x valsF₀ hvF0 hlitsF0
        have ihTv := ihT.2.2.2.2 x valsT₀ hvT0 hlitsT0
        have hresF_agree : ∀ w ∈ resF.1,
            OracleCircuit.lookup valsT w = OracleCircuit.lookup valsF w := fun w hw => by
          dsimp only [valsT, valsT₀]
          rw [evalStdGates_prefix resT.2 _ (by
              rw [hvT0]; exact lt_of_lt_of_le (ihF.2.1 w hw) (Nat.le_add_right _ _)),
            evalStdGates_prefix stepT.2 _ (by rw [hvF]; exact ihF.2.1 w hw)]
        have hvals_app :
            evalStdGates (stepF.2 ++ resF.2 ++ stepT.2 ++ resT.2) vals = valsT := by
          dsimp only [valsT, valsT₀, valsF, valsF₀]
          rw [evalStdGates_append, evalStdGates_append, evalStdGates_append]
        have hpF_eq : optCurVal valsF₀ stepF.1 = (optCurVal vals cur && !(x q)) := by
          cases cur with
          | none => simp [stepF, optCurVal, (hlitsF0 q).2, litF]
          | some w =>
              dsimp only [stepF, valsF₀, evalStdGates, optCurVal, StdGateOp.eval, litF]
              rw [lookup_append_singleton_eq hv, (hlits q).2]
        have hpT_eq : optCurVal valsT₀ stepT.1 = (optCurVal vals cur && x q) := by
          cases cur with
          | none => simp [stepT, optCurVal, (hlitsT0 q).1, litT]
          | some w =>
              dsimp only [stepT, valsT₀, evalStdGates, optCurVal, StdGateOp.eval, litT]
              rw [lookup_append_singleton_eq hvF,
                evalStdGates_prefix resF.2 _ (by
                  rw [hvF0]; exact lt_of_lt_of_le (hcur w rfl) (Nat.le_add_right _ _)),
                evalStdGates_prefix stepF.2 _ (hv.symm ▸ hcur w rfl), (hlitsF q).1]
        have hcntF_eq : wireTrueCount valsT resF.1 = wireTrueCount valsF resF.1 :=
          wireTrueCount_congr hresF_agree
        have hcnt_both :
            wireTrueCount valsT (resF.1 ++ resT.1) =
              (if optCurVal vals cur && (.branch q k : QueryDT n Bool).eval x then 1 else 0) := by
          rw [wireTrueCount_append, hcntF_eq, ihFv.1, ihTv.1, hpF_eq, hpT_eq]
          dsimp only [PNP.QueryTFNP.QueryDT.eval]
          have bsplit : ∀ b : Bool, b = false ∨ b = true := Bool.rec (Or.inl rfl) (Or.inr rfl)
          rcases bsplit (optCurVal vals cur) with hp | hp <;>
            rcases bsplit (x q) with hxq | hxq <;> simp [hp, hxq]
        have hstepF_e : energyOnAux stepF.2 vals ≤ (if optCurVal vals cur && !(x q) then 1 else 0) := by
          cases cur with
          | none => simp [stepF, energyOnAux]
          | some w =>
              simp only [stepF, energyOnAux, StdGateOp.eval, StdGateOp.isInnerGate, optCurVal, litF,
                (hlits q).2]
              rw [Bool.true_and, Nat.add_zero]; exact le_rfl
        have hstepT_e : energyOnAux stepT.2 valsF ≤ (if optCurVal vals cur && x q then 1 else 0) := by
          cases cur with
          | none => simp [stepT, energyOnAux]
          | some w =>
              have hw_eq : OracleCircuit.lookup valsF w = OracleCircuit.lookup vals w := by
                dsimp only [valsF, valsF₀]
                rw [evalStdGates_prefix resF.2 _ (by
                    rw [hvF0]; exact lt_of_lt_of_le (hcur w rfl) (Nat.le_add_right _ _)),
                  evalStdGates_prefix stepF.2 _ (hv.symm ▸ hcur w rfl)]
              simp only [stepT, energyOnAux, StdGateOp.eval, StdGateOp.isInnerGate, optCurVal, litT,
                hw_eq, (hlitsF q).1]
              rw [Bool.true_and, Nat.add_zero]; exact le_rfl
        refine ⟨by rw [hvals_app]; exact hcnt_both, ?_⟩
        rw [energyOnAux_append, energyOnAux_append, energyOnAux_append,
          evalStdGates_append, evalStdGates_append, evalStdGates_append]
        change energyOnAux stepF.2 vals + energyOnAux resF.2 valsF₀ + energyOnAux stepT.2 valsF +
          energyOnAux resT.2 valsT₀ ≤ _
        have hF_en : energyOnAux resF.2 valsF₀ ≤
            if optCurVal valsF₀ stepF.1 = true then
              if stepF.1.isSome = true then dtDepth (k false) else dtDepth (k false) - 1
            else 0 := ihFv.2
        have hT_en : energyOnAux resT.2 valsT₀ ≤
            if optCurVal valsT₀ stepT.1 = true then
              if stepT.1.isSome = true then dtDepth (k true) else dtDepth (k true) - 1
            else 0 := ihTv.2
        rw [hpF_eq, hcurF_some] at hF_en
        rw [hpT_eq, hcurT_some] at hT_en
        dsimp only [dtDepth]
        have bsplit : ∀ b : Bool, b = false ∨ b = true := Bool.rec (Or.inl rfl) (Or.inr rfl)
        rcases bsplit (optCurVal vals cur) with hp | hp
        · simp [hp] at hstepF_e hstepT_e hF_en hT_en ⊢; omega
        · rcases bsplit (x q) with hxq | hxq
          · simp only [hp, hxq, Bool.true_and, Bool.not_false, ↓reduceIte,
              Bool.false_eq_true] at hstepF_e hstepT_e hF_en hT_en ⊢
            cases cur with
            | none =>
                dsimp only [stepF, stepT] at hstepF_e hstepT_e ⊢
                simp [energyOnAux] at hstepF_e hstepT_e ⊢; omega
            | some w =>
                simp at hstepF_e hstepT_e ⊢; omega
          · simp only [hp, hxq, Bool.true_and, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte] at hstepF_e hstepT_e hF_en hT_en ⊢
            cases cur with
            | none =>
                dsimp only [stepF, stepT] at hstepF_e hstepT_e ⊢
                simp [energyOnAux] at hstepF_e hstepT_e ⊢; omega
            | some w =>
                simp at hstepF_e hstepT_e ⊢; omega

/-- Explicit `StdCircuit` compiler realizing `[SSWX19-E1]` (`Theorem 3`) for a collapsed tree `tc`
with `0 < dtDepth tc`. -/
def compileThm3DT (n : Nat) (tc : QueryDT n Bool) : StdCircuit n :=
  let gsNot := (List.finRange n).map fun i : Fin n => StdGateOp.not i.val
  let paths := thm3PathsAux n tc none (2 * n)
  let ors := balancedOrAux paths.1 (2 * n + paths.2.length)
  ⟨gsNot ++ paths.2 ++ ors.2, ors.1⟩

/-- **`[SSWX19-E1]` Theorem 3 (`sswx19_thm3_energy_le_n_plus_two_dt`):**
Every constant Boolean function has zero circuit energy complexity, and every nonconstant Boolean
function `f : Assignment n → Bool` satisfies `EC(f) ≤ n + 2 · D(f) - 2` (hence also
`EC(f) ≤ n - 2 + 2 · D(f)` and `EC(f) ≤ 3 · n - 2`). -/
theorem sswx19_thm3_energy_le_n_plus_two_dt {n : Nat} (f : Assignment n → Bool) :
    (detDepth f = 0 → energyComplexity f = 0) ∧
    (0 < detDepth f →
      energyComplexity f ≤ n + 2 * detDepth f - 2 ∧
      energyComplexity f ≤ n - 2 + 2 * detDepth f ∧
      energyComplexity f ≤ 3 * n - 2) := by
  constructor
  · intro hd0
    obtain ⟨t, ht_dep, ht_eval⟩ := hasDTDepth_detDepth f
    rw [hd0, Nat.le_zero] at ht_dep
    cases ht : t with
    | branch _ _ => rw [ht] at ht_dep; simp [dtDepth] at ht_dep
    | leaf b =>
        exact energyComplexity_const_eq_zero fun x y => by
          rw [← ht_eval x, ← ht_eval y, ht]; rfl
  · intro hd_pos
    obtain ⟨t, ht_dep, ht_eval⟩ := hasDTDepth_detDepth f
    let tc := collapseDT t
    have htc_eval : dtComputeFn tc f := fun x => (collapseDT_eval t x).trans (ht_eval x)
    have htc_dep : dtDepth tc ≤ detDepth f := (collapseDT_depth_le t).trans ht_dep
    have htc_pos : 0 < dtDepth tc := by
      by_contra hz
      have h0 : dtDepth tc = 0 := by omega
      have hd0 : detDepth f ≤ 0 := detDepth_le ⟨tc, h0.le, htc_eval⟩
      omega
    have hd_le_n : detDepth f ≤ n := detDepth_le (hasDTDepth_n f)
    have hn_pos : 1 ≤ n := by omega
    have hnsl := collapseDT_noSameLeafBranch t
    obtain ⟨h1_pos, h1_pow⟩ := oneLeaves_bounds_of_noSameLeafBranch hnsl htc_pos
    have hps := thm3PathsAux_spec tc none (2 * n) (Or.inr htc_pos) (le_rfl) (fun _ h => by cases h)
    set paths := thm3PathsAux n tc none (2 * n)
    have hws_ne : paths.1 ≠ [] := by
      intro heq
      have hlen0 : paths.1.length = 0 := by rw [heq]; rfl
      have hps1 : paths.1.length = oneLeaves tc := hps.1
      dsimp only [tc] at hps1
      rw [hps1] at hlen0; omega
    have hors := balancedOrAux_spec paths.1 hws_ne (2 * n + paths.2.length) hps.2.1
    set ors := balancedOrAux paths.1 (2 * n + paths.2.length)
    let gsNot := (List.finRange n).map fun i : Fin n => StdGateOp.not i.val
    let rawC : StdCircuit n := ⟨gsNot ++ paths.2 ++ ors.2, ors.1⟩
    let C := compileThm3DT n tc
    have hC_def : C = rawC := rfl
    have hgsNot_len : gsNot.length = n := by simp [gsNot]
    have hraw_wf : rawC.WellFormed := by
      refine StdCircuit.wellFormed_of_forall ?_ ?_
      · dsimp only [rawC]
        simp only [List.length_append, hgsNot_len]
        have := hors.1; omega
      · intro i hi
        dsimp only [rawC] at hi ⊢
        simp only [List.length_append, hgsNot_len] at hi
        by_cases h1 : i < n
        · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
            List.getElem_append_left (by rw [hgsNot_len]; exact h1)]
          simp only [gsNot, List.getElem_map, List.getElem_finRange, Fin.cast_mk, StdGateOp.inputsLt,
            decide_eq_true_eq]
          omega
        · by_cases h2 : i < n + paths.2.length
          · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
              List.getElem_append_right (by rw [hgsNot_len]; omega)]
            have hp := hps.2.2.1 (i - n) (by omega)
            have hid : 2 * n + (i - n) = n + i := by omega
            rw [hid] at hp
            simpa only [hgsNot_len] using hp
          · rw [List.getElem_append_right (by simp only [List.length_append, hgsNot_len]; omega)]
            have ho := hors.2.1 (i - (n + paths.2.length)) (by omega)
            have hid : 2 * n + paths.2.length + (i - (n + paths.2.length)) = n + i := by omega
            rw [hid] at ho
            simpa only [List.length_append, hgsNot_len] using ho
    have hC_wf : C.WellFormed := hraw_wf
    have hnot_eval : ∀ x : Assignment n,
        let vals0 := evalStdGates gsNot (List.ofFn x)
        vals0.length = 2 * n ∧
        (∀ i : Fin n, OracleCircuit.lookup vals0 i.val = x i ∧
          OracleCircuit.lookup vals0 (n + i.val) = !(x i)) ∧
        energyOnAux gsNot (List.ofFn x) ≤ n := by
      intro x
      let vals0 := evalStdGates gsNot (List.ofFn x)
      have hlen0 : vals0.length = 2 * n := by
        dsimp only [vals0]; rw [evalStdGates_length, List.length_ofFn, hgsNot_len]; omega
      have hlits0 : ∀ i : Fin n, OracleCircuit.lookup vals0 i.val = x i ∧
          OracleCircuit.lookup vals0 (n + i.val) = !(x i) := by
        intro i
        constructor
        · dsimp only [vals0]
          rw [evalStdGates_prefix gsNot (List.ofFn x) (by rw [List.length_ofFn]; exact i.isLt)]
          exact lookup_ofFn x i.isLt
        · have hsp : gsNot = gsNot.take i.val ++ gsNot[i.val] :: gsNot.drop (i.val + 1) := by
            have htk := List.take_append_drop i.val gsNot
            rw [List.drop_eq_getElem_cons (by rw [hgsNot_len]; exact i.isLt)] at htk
            exact htk.symm
          dsimp only [vals0]
          conv_lhs => rw [hsp, evalStdGates_append]
          dsimp only [evalStdGates]
          let pfx := evalStdGates (gsNot.take i.val) (List.ofFn x)
          have hpfx_len : pfx.length = n + i.val := by
            dsimp only [pfx]
            rw [evalStdGates_length, List.length_ofFn, List.length_take_of_le (by rw [hgsNot_len]; omega)]
          rw [evalStdGates_prefix (gsNot.drop (i.val + 1)) _ (by
              rw [List.length_append, List.length_singleton, hpfx_len]; omega),
            lookup_append_singleton_eq hpfx_len]
          have hgi : gsNot[i.val]'(by rw [hgsNot_len]; exact i.isLt) = .not i.val := by
            simp [gsNot]
          rw [hgi]; dsimp only [StdGateOp.eval]
          rw [evalStdGates_prefix (gsNot.take i.val) (List.ofFn x) (by rw [List.length_ofFn]; exact i.isLt),
            lookup_ofFn x i.isLt]
      have hen0 : energyOnAux gsNot (List.ofFn x) ≤ n := by
        have hlen_fn : (List.ofFn x).length = n := List.length_ofFn
        have hcard := energyOnAux_eq_card gsNot (List.ofFn x)
        rw [hcard]
        exact (Finset.card_le_univ _).trans (by simp [hgsNot_len])
      exact ⟨hlen0, hlits0, hen0⟩
    have hC_eval : C.Computes f := fun x => by
      obtain ⟨hlen0, hlits0, _⟩ := hnot_eval x
      let vals0 := evalStdGates gsNot (List.ofFn x)
      let vals1 := evalStdGates paths.2 vals0
      have hlen1 : vals1.length = 2 * n + paths.2.length := by
        dsimp only [vals1]; rw [evalStdGates_length, hlen0]
      have hps_x := hps.2.2.2.2 x vals0 hlen0 hlits0
      have hors_x := hors.2.2.2 vals1 hlen1
      dsimp only [StdCircuit.eval, StdCircuit.evalWire]
      rw [hC_def]; dsimp only [rawC]
      rw [evalStdGates_append, evalStdGates_append]
      change OracleCircuit.lookup (evalStdGates ors.2 vals1) ors.1 = f x
      rw [hors_x.1, ← htc_eval x]
      cases htc_e : tc.eval x
      · rw [htc_e] at hps_x
        have hc0 : wireTrueCount vals1 paths.1 = 0 := by
          simpa [optCurVal] using hps_x.1
        apply Bool.eq_false_iff.mpr
        intro ht
        have hp := (wireAny_iff_wireTrueCount_pos vals1 paths.1).mp ht
        omega
      · rw [htc_e] at hps_x
        have hc1 : wireTrueCount vals1 paths.1 = 1 := by
          simpa [optCurVal] using hps_x.1
        exact (wireAny_iff_wireTrueCount_pos vals1 paths.1).mpr (by omega)
    have hC_en : C.energy ≤ n + 2 * detDepth f - 2 := by
      refine C.energy_le_of_forall fun x => ?_
      obtain ⟨hlen0, hlits0, hen0⟩ := hnot_eval x
      let vals0 := evalStdGates gsNot (List.ofFn x)
      let vals1 := evalStdGates paths.2 vals0
      have hlen1 : vals1.length = 2 * n + paths.2.length := by
        dsimp only [vals1]; rw [evalStdGates_length, hlen0]
      have hps_x := hps.2.2.2.2 x vals0 hlen0 hlits0
      have hors_x := hors.2.2.2 vals1 hlen1
      have hcnt1 : wireTrueCount vals1 paths.1 ≤ 1 := by
        have h : wireTrueCount vals1 paths.1 =
            if (optCurVal vals0 none && tc.eval x) = true then 1 else 0 := hps_x.1
        cases hte : tc.eval x <;> (simp [optCurVal, hte] at h; omega)
      have hor_en : energyOnAux ors.2 vals1 ≤ clog2 paths.1.length := by
        have h := hors_x.2 hcnt1
        by_cases ha : (paths.1.any fun w => OracleCircuit.lookup vals1 w) = true
        · simpa [ha] using h
        · simp [ha] at h; omega
      have hclog : clog2 paths.1.length ≤ dtDepth tc - 1 := by
        rw [hps.1]
        exact (clog2_le_iff_le_pow _ _).mpr h1_pow
      have hp_en : energyOnAux paths.2 vals0 ≤ dtDepth tc - 1 := by
        simpa [optCurVal] using hps_x.2
      dsimp only [StdCircuit.energyOn]
      rw [hC_def]; dsimp only [rawC]
      rw [energyOnAux_append, energyOnAux_append, evalStdGates_append]
      change energyOnAux gsNot (List.ofFn x) + energyOnAux paths.2 vals0 +
        energyOnAux ors.2 vals1 ≤ _
      omega
    have hec_le := (energyComplexity_le hC_wf hC_eval).trans hC_en
    refine ⟨hec_le, ?_, ?_⟩
    · omega
    · omega

/-! ## Section 3: `[SSWX19-E2]` Theorem 1 — `EC(f) ≤ D(f) · (D(f) - 1) / 2 + 4 · D(f) - 2` -/

/-- Complete uniform binary decision tree of exact depth `d` over `n` bits. -/
inductive UTree (n : Nat) : Nat → Type
  -- Uniform leaf value at depth `0`.
  | leaf (b : Bool) : UTree n 0
  -- Internal query node at height `d + 1`.
  | node {d : Nat} (q : Fin n) (l r : UTree n d) : UTree n (d + 1)

/-- Evaluate a uniform binary decision tree on assignment `x`. -/
def UTree.eval {n : Nat} : ∀ {d : Nat}, UTree n d → Assignment n → Bool
  | _, .leaf b, _ => b
  | _, .node q l r, x => if x q then r.eval x else l.eval x

/-- Pad any `QueryDT n Bool` with `dtDepth t ≤ d` to a uniform `UTree n d` using dummy query `q₀`. -/
def padToUTree {n : Nat} (q₀ : Fin n) :
    (d : Nat) → (t : QueryDT n Bool) → dtDepth t ≤ d → UTree n d
  | 0, .leaf b, _ => .leaf b
  | 0, .branch _ _, h => False.elim (by simp [dtDepth] at h)
  | d + 1, .leaf b, _ =>
      .node q₀ (padToUTree q₀ d (.leaf b) (by simp [dtDepth]))
        (padToUTree q₀ d (.leaf b) (by simp [dtDepth]))
  | d + 1, .branch q k, h =>
      .node q
        (padToUTree q₀ d (k false) (by
          dsimp only [dtDepth] at h; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ h)))
        (padToUTree q₀ d (k true) (by
          dsimp only [dtDepth] at h; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ h)))

/-- `padToUTree` preserves semantic evaluation on all inputs. -/
theorem padToUTree_eval {n : Nat} (q₀ : Fin n) :
    ∀ (d : Nat) (t : QueryDT n Bool) (h : dtDepth t ≤ d) (x : Assignment n),
      (padToUTree q₀ d t h).eval x = t.eval x
  | 0, .leaf b, _, _ => rfl
  | 0, .branch _ _, h, _ => False.elim (by simp [dtDepth] at h)
  | d + 1, .leaf b, _, x => by
      dsimp only [padToUTree, UTree.eval]
      rw [padToUTree_eval q₀ d (.leaf b) (by simp [dtDepth]) x]
      cases x q₀ <;> rfl
  | d + 1, .branch q k, h, x => by
      dsimp only [padToUTree, UTree.eval, PNP.QueryTFNP.QueryDT.eval]
      cases hxq : x q <;> simp [padToUTree_eval q₀ d]

private def activeBranchTrue {n d : Nat} (vals : List Bool) (x : Assignment n) :
    List (Nat × UTree n (d + 1)) → Bool
  | [] => false
  | (w, .node q _ _) :: rest =>
      (OracleCircuit.lookup vals w && x q) || activeBranchTrue vals x rest

private def activeSubEval {n : Nat} {d : Nat} (vals : List Bool) (x : Assignment n) :
    List (Nat × UTree n d) → Bool
  | [] => false
  | (w, u) :: rest =>
      (OracleCircuit.lookup vals w && u.eval x) || activeSubEval vals x rest

private theorem activeSubEval_congr {n d : Nat} {vals₁ vals₂ : List Bool} {x : Assignment n} :
    ∀ {nodes : List (Nat × UTree n d)},
      (∀ p ∈ nodes, OracleCircuit.lookup vals₁ p.1 = OracleCircuit.lookup vals₂ p.1) →
      activeSubEval vals₁ x nodes = activeSubEval vals₂ x nodes
  | [], _ => rfl
  | p :: ps, h => by
      dsimp only [activeSubEval]
      rw [h p List.mem_cons_self,
        activeSubEval_congr (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem activeBranchTrue_congr {n d : Nat} {vals₁ vals₂ : List Bool} {x : Assignment n} :
    ∀ {nodes : List (Nat × UTree n (d + 1))},
      (∀ p ∈ nodes, OracleCircuit.lookup vals₁ p.1 = OracleCircuit.lookup vals₂ p.1) →
      activeBranchTrue vals₁ x nodes = activeBranchTrue vals₂ x nodes
  | [], _ => rfl
  | (w, .node q l r) :: ps, h => by
      simp only [activeBranchTrue]
      rw [h (w, .node q l r) List.mem_cons_self,
        activeBranchTrue_congr (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem activeBranchTrue_eq_false_of_count_zero {n d : Nat} (vals : List Bool)
    (x : Assignment n) :
    ∀ nodes : List (Nat × UTree n (d + 1)),
      wireTrueCount vals (nodes.map Prod.fst) = 0 → activeBranchTrue vals x nodes = false
  | [], _ => rfl
  | (w, .node q _ _) :: rest, hz => by
      simp only [List.map_cons, wireTrueCount, List.count_cons] at hz
      have hwF : OracleCircuit.lookup vals w = false := by
        cases hv : OracleCircuit.lookup vals w <;> simp [hv] at hz ⊢
      have hrest := activeBranchTrue_eq_false_of_count_zero vals x rest (by
        simpa [wireTrueCount, hwF] using hz)
      simp [activeBranchTrue, hwF, hrest]

private def thm1SelAux {n d : Nat} :
    List (Nat × UTree n (d + 1)) → Nat → List Nat × List StdGateOp
  | [], _ => ([], [])
  | (w, .node q _ _) :: rest, base =>
      let tl := thm1SelAux rest (base + 1)
      (base :: tl.1, .and w q.val :: tl.2)

private theorem thm1SelAux_spec {n d : Nat} :
    ∀ (nodes : List (Nat × UTree n (d + 1))) (base : Nat)
      (_hnodes : ∀ p ∈ nodes, p.1 < base) (_hn_lt : n ≤ base),
      let res := thm1SelAux nodes base
      res.1.length = nodes.length ∧
      res.2.length = nodes.length ∧
      (∀ w ∈ res.1, w < base + res.2.length) ∧
      (∀ (i : Nat) (hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      allMonotoneInner res.2 ∧
      ∀ (x : Assignment n) (vals : List Bool) (_hv : vals.length = base)
        (_hx : ∀ j : Fin n, OracleCircuit.lookup vals j.val = x j),
        let vals' := evalStdGates res.2 vals
        (res.1.any fun w => OracleCircuit.lookup vals' w) = activeBranchTrue vals x nodes ∧
        wireTrueCount vals' res.1 ≤ wireTrueCount vals (nodes.map Prod.fst) ∧
        energyOnAux res.2 vals ≤ wireTrueCount vals (nodes.map Prod.fst)
  | [], base, _, _ => by
      refine ⟨rfl, rfl, (fun _ h => by cases h), (fun _ hi => by cases hi), (fun _ h => by cases h),
        fun _ _ _ _ => ⟨rfl, le_rfl, le_rfl⟩⟩
  | (w, .node q l r) :: rest, base, hnodes, hn_lt => by
      have hw : w < base := hnodes (w, .node q l r) List.mem_cons_self
      have hrest_mem : ∀ p ∈ rest, p.1 < base + 1 := fun p hp =>
        lt_of_lt_of_le (hnodes p (List.mem_cons_of_mem _ hp)) (Nat.le_succ _)
      have ih := thm1SelAux_spec rest (base + 1) hrest_mem (by omega)
      set tl := thm1SelAux rest (base + 1)
      have hdef1 : (thm1SelAux ((w, .node q l r) :: rest) base).1 = base :: tl.1 := rfl
      have hdef2 : (thm1SelAux ((w, .node q l r) :: rest) base).2 = .and w q.val :: tl.2 := rfl
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨by rw [hdef1]; simp [ih.1],
        by rw [hdef2]; simp [ih.2.1], ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [hdef1] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [hdef2, List.length_cons]; omega
        · exact lt_of_lt_of_le (ih.2.2.1 u hu) (by rw [hdef2, List.length_cons]; omega)
      · intro i hi
        cases i with
        | zero => simp [thm1SelAux, StdGateOp.inputsLt, hw, lt_of_lt_of_le q.isLt hn_lt]
        | succ i =>
            simp only [thm1SelAux, List.getElem_cons_succ]
            have hwf := ih.2.2.2.1 i (by simp [thm1SelAux] at hi; exact hi)
            have hid : base + 1 + i = base + (i + 1) := by omega
            exact hid ▸ hwf
      · intro g hg
        simp only [thm1SelAux, List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact ⟨rfl, rfl, rfl⟩
        · exact ih.2.2.2.2.1 g hg
      · intro x vals hv hx
        let vals1 := vals ++ [OracleCircuit.lookup vals w && x q]
        have hv1 : vals1.length = base + 1 := by simp [vals1, hv]
        have hx1 : ∀ j : Fin n, OracleCircuit.lookup vals1 j.val = x j := fun j => by
          dsimp only [vals1]; rw [lookup_append_left_lt (hv.symm ▸ lt_of_lt_of_le j.isLt hn_lt)]; exact hx j
        have ihv := ih.2.2.2.2.2 x vals1 hv1 hx1
        have heval_head : (StdGateOp.and w q.val).eval vals = (OracleCircuit.lookup vals w && x q) := by
          simp [StdGateOp.eval, hx q]
        have hstep_vals : evalStdGates ((.and w q.val) :: tl.2) vals = evalStdGates tl.2 vals1 := by
          simp only [evalStdGates, heval_head, vals1]
        have hrest_agree : ∀ p ∈ rest, OracleCircuit.lookup vals1 p.1 = OracleCircuit.lookup vals p.1 :=
          fun p hp => by
            dsimp only [vals1]
            exact lookup_append_left_lt (hv.symm ▸ hnodes p (List.mem_cons_of_mem _ hp))
        have hbr_eq : activeBranchTrue vals1 x rest = activeBranchTrue vals x rest :=
          activeBranchTrue_congr (fun p hp => hrest_agree p hp)
        have hbase_eq : OracleCircuit.lookup (evalStdGates tl.2 vals1) base =
            (OracleCircuit.lookup vals w && x q) := by
          rw [evalStdGates_prefix tl.2 vals1 (by simp [vals1, hv])]
          exact lookup_append_singleton_eq hv
        have hcnt_rest : wireTrueCount vals1 (rest.map Prod.fst) = wireTrueCount vals (rest.map Prod.fst) :=
          wireTrueCount_congr (fun u hu => by
            rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact hrest_agree p hp)
        refine ⟨?_, ?_, ?_⟩
        · rw [hdef1, hdef2, hstep_vals, List.any_cons, hbase_eq, ihv.1, hbr_eq]
          rfl
        · rw [hdef1, hdef2, hstep_vals]
          unfold wireTrueCount
          simp only [List.map_cons, List.count_cons, hbase_eq]
          have h1 := ihv.2.1
          rw [hcnt_rest] at h1
          unfold wireTrueCount at h1
          have hhd : (if (OracleCircuit.lookup vals w && x q) == true then 1 else 0) ≤
              if OracleCircuit.lookup vals w == true then 1 else 0 := by
            cases OracleCircuit.lookup vals w <;> cases x q <;> decide
          omega
        · rw [hdef2]
          simp only [energyOnAux, heval_head, StdGateOp.isInnerGate]
          have h2 := ihv.2.2
          rw [hcnt_rest] at h2
          unfold wireTrueCount at h2 ⊢
          simp only [List.map_cons, List.count_cons]
          have hvals1_eq : vals ++ [OracleCircuit.lookup vals w && x q] = vals1 := rfl
          rw [hvals1_eq]
          have hhd : (if (true && (OracleCircuit.lookup vals w && x q)) = true then 1 else 0) ≤
              if OracleCircuit.lookup vals w == true then 1 else 0 := by
            cases OracleCircuit.lookup vals w <;> cases x q <;> decide
          omega

private def thm1ChildAux {n d : Nat} (nselW selW : Nat) :
    List (Nat × UTree n (d + 1)) → Nat → List (Nat × UTree n d) × List StdGateOp
  | [], _ => ([], [])
  | (w, .node _ l r) :: rest, base =>
      let tl := thm1ChildAux nselW selW rest (base + 2)
      ((base, l) :: (base + 1, r) :: tl.1, .and w nselW :: .and w selW :: tl.2)

private theorem activeBranchTrue_lookup_eq_of_count_le_one {n d : Nat} (vals : List Bool)
    (x : Assignment n) :
    ∀ (nodes : List (Nat × UTree n (d + 1))),
      wireTrueCount vals (nodes.map Prod.fst) ≤ 1 →
      ∀ w q l r, (w, UTree.node q l r) ∈ nodes → OracleCircuit.lookup vals w = true →
        activeBranchTrue vals x nodes = x q
  | [], _, _, _, _, _, hmem, _ => by cases hmem
  | (w', .node q' l' r') :: rest, h1, w, q, l, r, hmem, hw => by
      simp only [List.map_cons, wireTrueCount, List.count_cons] at h1
      rcases List.mem_cons.mp hmem with heq | hrest
      · injection heq with hw_eq hu_eq
        subst hw_eq
        cases hu_eq
        have hw'F : wireTrueCount vals (rest.map Prod.fst) = 0 := by
          change wireTrueCount vals (rest.map Prod.fst) +
              (if OracleCircuit.lookup vals w == true then 1 else 0) ≤ 1 at h1
          rw [hw] at h1; simp at h1; omega
        have hbr0 := activeBranchTrue_eq_false_of_count_zero vals x rest hw'F
        simp [activeBranchTrue, hw, hbr0]
      · have hpos : 0 < wireTrueCount vals (rest.map Prod.fst) := by
          apply (wireAny_iff_wireTrueCount_pos vals (rest.map Prod.fst)).mp
          rw [List.any_eq_true]
          exact ⟨w, List.mem_map.mpr ⟨(w, .node q l r), hrest, rfl⟩, hw⟩
        have hw'0 : OracleCircuit.lookup vals w' = false := by
          change wireTrueCount vals (rest.map Prod.fst) +
              (if OracleCircuit.lookup vals w' == true then 1 else 0) ≤ 1 at h1
          cases hv' : OracleCircuit.lookup vals w'
          · rfl
          · rw [hv'] at h1; simp at h1; omega
        have hrest_ih := activeBranchTrue_lookup_eq_of_count_le_one vals x rest
          (by change wireTrueCount vals (rest.map Prod.fst) + _ ≤ 1 at h1; omega)
          w q l r hrest hw
        simp [activeBranchTrue, hw'0, hrest_ih]

private theorem thm1ChildAux_spec {n d : Nat} (nselW selW : Nat) :
    ∀ (nodes : List (Nat × UTree n (d + 1))) (base : Nat)
      (_hnodes : ∀ p ∈ nodes, p.1 < base) (_hnsel : nselW < base) (_hsel : selW < base),
      let res := thm1ChildAux nselW selW nodes base
      res.1.length = 2 * nodes.length ∧
      res.2.length = 2 * nodes.length ∧
      (∀ p ∈ res.1, p.1 < base + res.2.length) ∧
      (∀ (i : Nat) (hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      allMonotoneInner res.2 ∧
      ∀ (x : Assignment n) (vals : List Bool) (_hv : vals.length = base)
        (_hcomp : OracleCircuit.lookup vals nselW = !(OracleCircuit.lookup vals selW))
        (_hsel_active : ∀ w q l r, (w, UTree.node q l r) ∈ nodes →
          OracleCircuit.lookup vals w = true → OracleCircuit.lookup vals selW = x q),
        let vals' := evalStdGates res.2 vals
        wireTrueCount vals' (res.1.map Prod.fst) = wireTrueCount vals (nodes.map Prod.fst) ∧
        energyOnAux res.2 vals = wireTrueCount vals (nodes.map Prod.fst) ∧
        activeSubEval vals' x res.1 = activeSubEval vals x nodes
  | [], base, _, _, _ => by
      refine ⟨rfl, rfl, (fun _ h => by cases h), (fun _ hi => by cases hi), (fun _ h => by cases h),
        fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | (w, .node q l r) :: rest, base, hnodes, hnsel, hsel => by
      have hw : w < base := hnodes (w, .node q l r) List.mem_cons_self
      have hrest_mem : ∀ p ∈ rest, p.1 < base + 2 := fun p hp =>
        lt_of_lt_of_le (hnodes p (List.mem_cons_of_mem _ hp)) (Nat.le_add_right _ _)
      have ih := thm1ChildAux_spec nselW selW rest (base + 2) hrest_mem (by omega) (by omega)
      set tl := thm1ChildAux nselW selW rest (base + 2)
      have hdef1 : (thm1ChildAux nselW selW ((w, .node q l r) :: rest) base).1 =
          (base, l) :: (base + 1, r) :: tl.1 := rfl
      have hdef2 : (thm1ChildAux nselW selW ((w, .node q l r) :: rest) base).2 =
          .and w nselW :: .and w selW :: tl.2 := rfl
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨by rw [hdef1]; simp only [List.length_cons, ih.1]; omega,
        by rw [hdef2]; simp only [List.length_cons, ih.2.1]; omega, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [hdef1] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [hdef2, List.length_cons, List.length_cons]; omega
        · rcases List.mem_cons.mp hp with rfl | hp
          · rw [hdef2, List.length_cons, List.length_cons]; omega
          · exact lt_of_lt_of_le (ih.2.2.1 p hp) (by rw [hdef2, List.length_cons, List.length_cons]; omega)
      · intro i hi
        rcases i with _ | (_ | i)
        · simp [thm1ChildAux, StdGateOp.inputsLt, hw, hnsel]
        · simp [thm1ChildAux, StdGateOp.inputsLt, Nat.lt_succ_of_le hw.le,
            Nat.lt_succ_of_le hsel.le]
        · simp only [thm1ChildAux, List.getElem_cons_succ]
          have hwf := ih.2.2.2.1 i (by simp [thm1ChildAux, List.length_cons] at hi; omega)
          have hid : base + 2 + i = base + (i + 2) := by omega
          exact hid ▸ hwf
      · intro g hg
        simp only [thm1ChildAux, List.mem_cons] at hg
        rcases hg with rfl | (rfl | hg)
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ih.2.2.2.2.1 g hg
      · intro x vals hv hcomp hsel_active
        let vw0 := OracleCircuit.lookup vals w
        let vs := OracleCircuit.lookup vals selW
        let vn := OracleCircuit.lookup vals nselW
        let vals1 := vals ++ [vw0 && vn]
        let vals2 := vals1 ++ [vw0 && vs]
        have hstep1 : (.and w nselW : StdGateOp).eval vals = (vw0 && vn) := rfl
        have hstep2 : (.and w selW : StdGateOp).eval vals1 = (vw0 && vs) := by
          dsimp only [StdGateOp.eval, vals1]
          rw [lookup_append_left_lt (hv.symm ▸ hw), lookup_append_left_lt (hv.symm ▸ hsel)]
        have hvals_eq : evalStdGates (.and w nselW :: .and w selW :: tl.2) vals =
            evalStdGates tl.2 vals2 := by
          simp only [evalStdGates, hstep1, hstep2, vals1, vals2]
        have hv2 : vals2.length = base + 2 := by simp [vals2, vals1, hv]
        have hagree2 : ∀ u < base, OracleCircuit.lookup vals2 u = OracleCircuit.lookup vals u :=
          fun u hu => by
            dsimp only [vals2, vals1]
            rw [lookup_append_left_lt (by simp [hv]; omega), lookup_append_left_lt (hv.symm ▸ hu)]
        have hrest_agree : ∀ p ∈ rest, OracleCircuit.lookup vals2 p.1 = OracleCircuit.lookup vals p.1 :=
          fun p hp => hagree2 p.1 (hnodes p (List.mem_cons_of_mem _ hp))
        have hcomp2 : OracleCircuit.lookup vals2 nselW = !(OracleCircuit.lookup vals2 selW) := by
          rw [hagree2 nselW hnsel, hagree2 selW hsel, hcomp]
        have hsel_active2 : ∀ w' q' l' r', (w', UTree.node q' l' r') ∈ rest →
            OracleCircuit.lookup vals2 w' = true → OracleCircuit.lookup vals2 selW = x q' := by
          intro w' q' l' r' hmem hw'2
          rw [hagree2 selW hsel]
          rw [hrest_agree (w', .node q' l' r') hmem] at hw'2
          exact hsel_active w' q' l' r' (List.mem_cons_of_mem _ hmem) hw'2
        have ihv := ih.2.2.2.2.2 x vals2 hv2 hcomp2 hsel_active2
        have hcnt_rest : wireTrueCount vals2 (rest.map Prod.fst) = wireTrueCount vals (rest.map Prod.fst) :=
          wireTrueCount_congr (fun u hu => by
            rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact hrest_agree p hp)
        have hsub_rest : activeSubEval vals2 x rest = activeSubEval vals x rest :=
          activeSubEval_congr (fun p hp => hrest_agree p hp)
        have hb0_val : OracleCircuit.lookup (evalStdGates tl.2 vals2) base = (vw0 && vn) := by
          rw [evalStdGates_prefix tl.2 vals2 (by rw [hv2]; omega)]
          dsimp only [vals2]
          rw [lookup_append_left_lt (by simp [vals1, hv])]
          exact lookup_append_singleton_eq hv
        have hb1_val : OracleCircuit.lookup (evalStdGates tl.2 vals2) (base + 1) = (vw0 && vs) := by
          rw [evalStdGates_prefix tl.2 vals2 (by rw [hv2]; omega)]
          exact lookup_append_singleton_eq (by simp [vals1, hv])
        have hpair_cnt :
            (if (vw0 && vn) == true then 1 else 0) + (if (vw0 && vs) == true then 1 else 0) =
              if vw0 == true then 1 else 0 := by
          have hvn : vn = !vs := hcomp
          rw [hvn]
          cases vw0 <;> cases vs <;> decide
        have hpair_eval :
            ((vw0 && vn) && l.eval x || ((vw0 && vs) && r.eval x || activeSubEval vals x rest)) =
              ((vw0 && (UTree.node q l r).eval x) || activeSubEval vals x rest) := by
          cases hvw0 : vw0
          · simp
          · have hxq : vs = x q := hsel_active w q l r List.mem_cons_self hvw0
            have hvnq : vn = !(x q) := hcomp.trans (congrArg Bool.not hxq)
            dsimp only [UTree.eval]
            rw [hxq, hvnq]
            cases x q <;> simp
        refine ⟨?_, ?_, ?_⟩
        · rw [hdef1, hdef2, hvals_eq]
          dsimp only [wireTrueCount]
          simp only [List.map_cons, List.count_cons, hb0_val, hb1_val]
          have hih : List.count true ((tl.1.map Prod.fst).map fun u =>
              OracleCircuit.lookup (evalStdGates tl.2 vals2) u) =
              List.count true ((rest.map Prod.fst).map fun u =>
                OracleCircuit.lookup vals2 u) := ihv.1
          have hrest : List.count true ((rest.map Prod.fst).map fun u =>
              OracleCircuit.lookup vals2 u) =
              List.count true ((rest.map Prod.fst).map fun u =>
                OracleCircuit.lookup vals u) := hcnt_rest
          rw [hih, hrest, Nat.add_assoc,
            Nat.add_comm (if ((vw0 && vs) == true) = true then 1 else 0), hpair_cnt]
        · rw [hdef2]
          dsimp only [energyOnAux, StdGateOp.isInnerGate]
          rw [hstep1]
          change (if (true && (vw0 && vn)) = true then 1 else 0) +
              ((if (true && StdGateOp.eval vals1 (.and w selW)) = true then 1 else 0) +
                energyOnAux tl.2 (vals1 ++ [StdGateOp.eval vals1 (.and w selW)])) = _
          rw [hstep2]
          change (if (true && (vw0 && vn)) = true then 1 else 0) +
              ((if (true && (vw0 && vs)) = true then 1 else 0) + energyOnAux tl.2 vals2) = _
          rw [ihv.2.1, hcnt_rest]
          have hvn : vn = !vs := hcomp
          have hstep_cnt :
              (if (vw0 && vn) = true then 1 else 0) +
                (if (vw0 && vs) = true then 1 else 0) =
                  if (OracleCircuit.lookup vals w == true) = true then 1 else 0 := by
            have bsplit : ∀ b : Bool, b = false ∨ b = true := Bool.rec (Or.inl rfl) (Or.inr rfl)
            rw [hvn]
            rcases bsplit (OracleCircuit.lookup vals w) with hbw | hbw <;>
              rcases bsplit vs with hvs | hvs <;> simp [vw0, hbw, hvs]
          simp only [Bool.true_and, ← Nat.add_assoc, hstep_cnt]
          simp only [wireTrueCount, List.map_cons, List.count_cons]
          exact Nat.add_comm _ _
        · rw [hdef1, hdef2, hvals_eq]
          simp only [activeSubEval, hb0_val, hb1_val, ihv.2.2, hsub_rest]
          exact hpair_eval

private def thm1Step {n d : Nat} (nodes : List (Nat × UTree n (d + 1))) (base : Nat) :
    List (Nat × UTree n d) × List StdGateOp :=
  let sel := thm1SelAux nodes base
  let base1 := base + sel.2.length
  let selOr := balancedOrAux sel.1 base1
  let base2 := base1 + selOr.2.length
  let nselW := base2
  let child := thm1ChildAux nselW selOr.1 nodes (base2 + 1)
  (child.1, sel.2 ++ selOr.2 ++ [.not selOr.1] ++ child.2)

private theorem thm1Step_spec {n d : Nat} (nodes : List (Nat × UTree n (d + 1))) (base : Nat)
    (hne : nodes ≠ []) (hnodes : ∀ p ∈ nodes, p.1 < base) (hn_lt : n ≤ base) :
    let res := thm1Step nodes base
    res.1.length = 2 * nodes.length ∧
    (∀ p ∈ res.1, p.1 < base + res.2.length) ∧
    (∀ (i : Nat) (hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
    (∀ g ∈ res.2, g.isInnerGate = true ∧ g.isConst = false) ∧
    ∀ (x : Assignment n) (vals : List Bool) (_hv : vals.length = base)
      (_hx : ∀ j : Fin n, OracleCircuit.lookup vals j.val = x j)
      (_h1 : wireTrueCount vals (nodes.map Prod.fst) ≤ 1),
      let vals' := evalStdGates res.2 vals
      wireTrueCount vals' (res.1.map Prod.fst) = wireTrueCount vals (nodes.map Prod.fst) ∧
      activeSubEval vals' x res.1 = activeSubEval vals x nodes ∧
      energyOnAux res.2 vals ≤ clog2 nodes.length + 3 := by
  have hsel := thm1SelAux_spec nodes base hnodes hn_lt
  set sel := thm1SelAux nodes base
  let base1 := base + sel.2.length
  have hsel_ne : sel.1 ≠ [] := by
    intro heq
    have h0 : sel.1.length = 0 := by rw [heq]; rfl
    rw [hsel.1] at h0
    exact hne (List.eq_nil_of_length_eq_zero h0)
  have hor := balancedOrAux_spec sel.1 hsel_ne base1 hsel.2.2.1
  set selOr := balancedOrAux sel.1 base1
  let base2 := base1 + selOr.2.length
  have hnodes2 : ∀ p ∈ nodes, p.1 < base2 + 1 := fun p hp =>
    lt_of_lt_of_le (hnodes p hp) (by dsimp only [base2, base1]; omega)
  have hselOr_lt : selOr.1 < base2 + 1 := Nat.lt_succ_of_lt hor.1
  have hchild := thm1ChildAux_spec base2 selOr.1 nodes (base2 + 1) hnodes2 (Nat.lt_succ_self base2) hselOr_lt
  set child := thm1ChildAux base2 selOr.1 nodes (base2 + 1)
  have hdef : thm1Step nodes base = (child.1, sel.2 ++ selOr.2 ++ [.not selOr.1] ++ child.2) := by
    simp only [thm1Step, sel, base1, selOr, base2, child]
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hdef]
  refine ⟨hchild.1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact lt_of_lt_of_le (hchild.2.2.1 p hp)
      (by simp only [List.length_append, List.length_singleton, base2, base1]; omega)
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h1 : i < sel.2.length
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left h1]
      exact hsel.2.2.2.1 i h1
    · by_cases h2 : i < sel.2.length + selOr.2.length
      · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (Nat.le_of_not_lt h1)]
        have hwf := hor.2.1 (i - sel.2.length) (by omega)
        have hid : base1 + (i - sel.2.length) = base + i := by dsimp only [base1]; omega
        rwa [hid] at hwf
      · by_cases h3 : i = sel.2.length + selOr.2.length
        · subst h3
          let gs := sel.2 ++ selOr.2 ++ [StdGateOp.not selOr.1] ++ child.2
          have hgate :
              gs[sel.2.length + selOr.2.length]'(by
                  simp only [gs, List.length_append, List.length_singleton]; omega) =
                StdGateOp.not selOr.1 := by
            dsimp only [gs]
            rw [List.getElem_append_left (by
                  simp only [List.length_append, List.length_singleton]; omega),
              List.getElem_append_right (by simp only [List.length_append]; omega)]
            simp [List.length_append]
          change StdGateOp.inputsLt (base + (sel.2.length + selOr.2.length))
            (gs[sel.2.length + selOr.2.length]'(by
              simp only [gs, List.length_append, List.length_singleton]; omega)) = true
          rw [hgate]
          have hlt := hor.1
          dsimp only [base1] at hlt
          simp [StdGateOp.inputsLt]; omega
        · rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
          have hwf := hchild.2.2.2.1 (i - (sel.2.length + selOr.2.length + 1)) (by omega)
          have hid : base2 + 1 + (i - (sel.2.length + selOr.2.length + 1)) = base + i := by
            dsimp only [base2, base1]; omega
          rw [hid] at hwf
          simpa only [List.length_append, List.length_singleton] using hwf
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg1 | hg2) | rfl) | hg4
    · have h := hsel.2.2.2.2.1 g hg1; exact ⟨h.1, h.2.2⟩
    · have h := hor.2.2.1 g hg2; exact ⟨h.1, h.2.2⟩
    · exact ⟨rfl, rfl⟩
    · have h := hchild.2.2.2.2.1 g hg4; exact ⟨h.1, h.2.2⟩
  · intro x vals hv hx h1
    let vals1 := evalStdGates sel.2 vals
    let vals2 := evalStdGates selOr.2 vals1
    let vals3 := vals2 ++ [!(OracleCircuit.lookup vals2 selOr.1)]
    let vals4 := evalStdGates child.2 vals3
    have hv1 : vals1.length = base1 := by dsimp only [vals1, base1]; rw [evalStdGates_length, hv]
    have hv2 : vals2.length = base2 := by dsimp only [vals2, base2]; rw [evalStdGates_length, hv1]
    have hv3 : vals3.length = base2 + 1 := by simp [vals3, hv2]
    have hsel_x := hsel.2.2.2.2.2 x vals hv hx
    have hor_x := hor.2.2.2 vals1 hv1
    have hagree21 : ∀ p ∈ nodes, OracleCircuit.lookup vals2 p.1 = OracleCircuit.lookup vals p.1 :=
      fun p hp => by
        dsimp only [vals2, vals1]
        rw [evalStdGates_prefix selOr.2 _ (by
            rw [hv1]; exact lt_of_lt_of_le (hnodes p hp) (by dsimp only [base1]; omega)),
          evalStdGates_prefix sel.2 _ (hv.symm ▸ hnodes p hp)]
    have hagree31 : ∀ p ∈ nodes, OracleCircuit.lookup vals3 p.1 = OracleCircuit.lookup vals p.1 :=
      fun p hp => by
        dsimp only [vals3]
        rw [lookup_append_left_lt (by
          rw [hv2]; exact lt_of_lt_of_le (hnodes p hp) (by dsimp only [base2, base1]; omega))]
        exact hagree21 p hp
    have hselOr3_eq : OracleCircuit.lookup vals3 selOr.1 = activeBranchTrue vals x nodes := by
      dsimp only [vals3]
      rw [lookup_append_left_lt (by rw [hv2]; exact hor.1)]
      rw [hor_x.1, hsel_x.1]
    have hcomp3 : OracleCircuit.lookup vals3 base2 = !(OracleCircuit.lookup vals3 selOr.1) := by
      dsimp only [vals3]
      rw [lookup_append_singleton_eq hv2, lookup_append_left_lt (by rw [hv2]; exact hor.1)]
    have hcnt3 : wireTrueCount vals3 (nodes.map Prod.fst) = wireTrueCount vals (nodes.map Prod.fst) :=
      wireTrueCount_congr (fun u hu => by
        rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact hagree31 p hp)
    have hsub3 : activeSubEval vals3 x nodes = activeSubEval vals x nodes :=
      activeSubEval_congr (fun p hp => hagree31 p hp)
    have hbr3 : activeBranchTrue vals3 x nodes = activeBranchTrue vals x nodes :=
      activeBranchTrue_congr (fun p hp => hagree31 p hp)
    have hsel_active3 : ∀ w q l r, (w, UTree.node q l r) ∈ nodes →
        OracleCircuit.lookup vals3 w = true → OracleCircuit.lookup vals3 selOr.1 = x q := by
      intro w q l r hmem hw3
      rw [hselOr3_eq, ← hbr3]
      exact activeBranchTrue_lookup_eq_of_count_le_one vals3 x nodes (by omega) w q l r hmem hw3
    have hchild_x := hchild.2.2.2.2.2 x vals3 hv3 hcomp3 hsel_active3
    have hvals_app : evalStdGates (sel.2 ++ selOr.2 ++ [.not selOr.1] ++ child.2) vals = vals4 := by
      dsimp only [vals4, vals3, vals2, vals1]
      rw [evalStdGates_append, evalStdGates_append, evalStdGates_append]
      rfl
    have hor_en : energyOnAux selOr.2 vals1 ≤ clog2 nodes.length := by
      have hcnt1 : wireTrueCount vals1 sel.1 ≤ 1 := hsel_x.2.1.trans h1
      have h := hor_x.2 hcnt1
      rw [hsel.1] at h
      split_ifs at h <;> omega
    have hnot_en : energyOnAux [.not selOr.1] vals2 ≤ 1 := by
      simp [energyOnAux, StdGateOp.isInnerGate]
      split_ifs <;> omega
    have hchild_en : energyOnAux child.2 vals3 ≤ 1 := by rw [hchild_x.2.1, hcnt3]; exact h1
    have hsel_en : energyOnAux sel.2 vals ≤ 1 := hsel_x.2.2.trans h1
    refine ⟨?_, ?_, ?_⟩
    · rw [hvals_app]; exact hchild_x.1.trans hcnt3
    · rw [hvals_app]; exact hchild_x.2.2.trans hsub3
    · rw [energyOnAux_append, energyOnAux_append, energyOnAux_append,
        evalStdGates_append, evalStdGates_append, evalStdGates_append]
      change energyOnAux sel.2 vals + energyOnAux selOr.2 vals1 +
        energyOnAux [.not selOr.1] vals2 + energyOnAux child.2 vals3 ≤ _
      omega

private def thm1EnergySum : Nat → Nat → Nat
  | _, 0 => 0
  | k, d + 1 => (k + 3) + thm1EnergySum (k + 1) d

private theorem two_mul_thm1EnergySum : ∀ (k d : Nat),
    2 * thm1EnergySum k d = d * (2 * k + d + 5)
  | _, 0 => by simp [thm1EnergySum]
  | k, d + 1 => by
      dsimp only [thm1EnergySum]
      have ih := two_mul_thm1EnergySum (k + 1) d
      have harith : 2 * (k + 3) + d * (2 * (k + 1) + d + 5) = (d + 1) * (2 * k + (d + 1) + 5) := by ring
      omega

private theorem thm1Energy_formula (d : Nat) :
    1 + thm1EnergySum 1 d + (d + 1) = (d + 1) * d / 2 + 4 * (d + 1) - 2 := by
  have h2 := two_mul_thm1EnergySum 1 d
  have heven : 2 ∣ (d + 1) * d := by
    rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨(d + 1) * m, ?_⟩; subst hm; ring
    · refine ⟨(m + 1) * d, ?_⟩; subst hm; ring
  rcases heven with ⟨q, hq⟩
  have hdiv : (d + 1) * d / 2 = q := by rw [hq, Nat.mul_div_cancel_left _ (by decide)]
  rw [hdiv]
  have hq2 : (d + 1) * d = 2 * q := hq
  have hsum2 : 2 * thm1EnergySum 1 d = d * (d + 7) := by rw [h2]; ring
  have hmul : 2 * thm1EnergySum 1 d = 2 * q + 6 * d := by nlinarith
  have hexp : 2 * (1 + thm1EnergySum 1 d + (d + 1)) = 2 * (q + 4 * (d + 1) - 2) := by
    have hq_ge : 2 ≤ q + 4 * (d + 1) := by omega
    omega
  omega

private def thm1Levels {n : Nat} :
    ∀ {d : Nat}, List (Nat × UTree n d) → Nat → List (Nat × UTree n 0) × List StdGateOp
  | 0, nodes, _ => (nodes, [])
  | _ + 1, nodes, base =>
      let st := thm1Step nodes base
      let tail := thm1Levels st.1 (base + st.2.length)
      (tail.1, st.2 ++ tail.2)

private theorem thm1Levels_spec {n : Nat} :
    ∀ (d k : Nat) (nodes : List (Nat × UTree n d)) (base : Nat)
      (_hpow : nodes.length = 2 ^ k) (_hk : 1 ≤ k)
      (_hnodes : ∀ p ∈ nodes, p.1 < base) (_hn_lt : n ≤ base),
      let res := thm1Levels nodes base
      res.1.length = 2 ^ (k + d) ∧
      (∀ p ∈ res.1, p.1 < base + res.2.length) ∧
      (∀ (i : Nat) (hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      ∀ (x : Assignment n) (vals : List Bool) (_hv : vals.length = base)
        (_hx : ∀ j : Fin n, OracleCircuit.lookup vals j.val = x j)
        (_h1 : wireTrueCount vals (nodes.map Prod.fst) ≤ 1),
        let vals' := evalStdGates res.2 vals
        wireTrueCount vals' (res.1.map Prod.fst) = wireTrueCount vals (nodes.map Prod.fst) ∧
        activeSubEval vals' x res.1 = activeSubEval vals x nodes ∧
        energyOnAux res.2 vals ≤ thm1EnergySum k d
  | 0, k, nodes, base, hpow, _, hnodes, _ => by
      simp only [thm1Levels, Nat.add_zero]
      refine ⟨hpow, (fun p hp => hnodes p hp), (fun _ hi => by cases hi),
        fun _ _ _ _ _ => ⟨rfl, rfl, by simp [thm1EnergySum, energyOnAux]⟩⟩
  | d + 1, k, nodes, base, hpow, hk, hnodes, hn_lt => by
      have hne : nodes ≠ [] := by
        intro heq; have h0 : nodes.length = 0 := by rw [heq]; rfl
        rw [hpow] at h0; exact (Nat.one_le_pow k 2 (by decide)).not_gt (by omega)
      have hst := thm1Step_spec nodes base hne hnodes hn_lt
      set st := thm1Step nodes base
      have hpow' : st.1.length = 2 ^ (k + 1) := by rw [hst.1, hpow, Nat.pow_succ, Nat.mul_comm]
      have ih := thm1Levels_spec d (k + 1) st.1 (base + st.2.length) hpow' (by omega) hst.2.1 (by omega)
      set tail := thm1Levels st.1 (base + st.2.length)
      have hdef : thm1Levels nodes base = (tail.1, st.2 ++ tail.2) := by
        simp only [thm1Levels, st, tail]
      change _ ∧ _ ∧ _ ∧ _
      rw [hdef]
      refine ⟨by rw [ih.1, show k + 1 + d = k + (d + 1) by omega], ?_, ?_, ?_⟩
      · intro p hp; exact lt_of_lt_of_le (ih.2.1 p hp) (by simp only [List.length_append]; omega)
      · intro i hi
        simp only [List.length_append] at hi
        by_cases h1 : i < st.2.length
        · rw [List.getElem_append_left h1]; exact hst.2.2.1 i h1
        · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
          have hwf := ih.2.2.1 (i - st.2.length) (by omega)
          have hid : base + st.2.length + (i - st.2.length) = base + i := by omega
          simpa only [hid] using hwf
      · intro x vals hv hx h1
        let vals1 := evalStdGates st.2 vals
        have hv1 : vals1.length = base + st.2.length := by dsimp only [vals1]; rw [evalStdGates_length, hv]
        have hx1 : ∀ j : Fin n, OracleCircuit.lookup vals1 j.val = x j := fun j => by
          dsimp only [vals1]; rw [evalStdGates_prefix st.2 vals (hv.symm ▸ lt_of_lt_of_le j.isLt hn_lt)]; exact hx j
        have hst_x := hst.2.2.2.2 x vals hv hx h1
        have ih_x := ih.2.2.2 x vals1 hv1 hx1 (by rw [hst_x.1]; exact h1)
        have hclog_k : clog2 nodes.length = k := by rw [hpow, clog2_two_pow]
        have hst_en := hst_x.2.2
        rw [hclog_k] at hst_en
        refine ⟨?_, ?_, ?_⟩
        · rw [evalStdGates_append]; exact ih_x.1.trans hst_x.1
        · rw [evalStdGates_append]; exact ih_x.2.1.trans hst_x.2.1
        · rw [energyOnAux_append]
          have htail_eq : energyOnAux tail.2 (evalStdGates st.2 vals) = energyOnAux tail.2 vals1 := rfl
          rw [htail_eq]; dsimp only [thm1EnergySum]; omega

private def collectTrueLeafWires {n : Nat} : List (Nat × UTree n 0) → List Nat
  | [] => []
  | (w, .leaf b) :: rest => if b then w :: collectTrueLeafWires rest else collectTrueLeafWires rest

private theorem collectTrueLeafWires_spec {n : Nat} :
    ∀ (leaves : List (Nat × UTree n 0)) (vals : List Bool) (x : Assignment n),
      (collectTrueLeafWires leaves).length ≤ leaves.length ∧
      (∀ w ∈ collectTrueLeafWires leaves, ∃ p ∈ leaves, p.1 = w) ∧
      wireTrueCount vals (collectTrueLeafWires leaves) ≤ wireTrueCount vals (leaves.map Prod.fst) ∧
      ((collectTrueLeafWires leaves).any fun w => OracleCircuit.lookup vals w) = activeSubEval vals x leaves
  | [], _, _ => ⟨le_rfl, (fun _ h => by cases h), le_rfl, rfl⟩
  | (w, .leaf b) :: rest, vals, x => by
      have ih := collectTrueLeafWires_spec rest vals x
      cases b
      · simp only [collectTrueLeafWires, Bool.false_eq_true, ↓reduceIte, activeSubEval, UTree.eval,
          Bool.and_false, Bool.false_or, List.map_cons, wireTrueCount, List.count_cons]
        refine ⟨ih.1.trans (Nat.le_succ _), fun u hu => ?_, ?_, ih.2.2.2⟩
        · obtain ⟨p, hp, rfl⟩ := ih.2.1 u hu; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
        · have := ih.2.2.1; simp only [wireTrueCount] at this; omega
      · simp only [collectTrueLeafWires, ↓reduceIte, List.length_cons, List.any_cons, activeSubEval,
          UTree.eval, Bool.and_true, List.map_cons, wireTrueCount, List.count_cons]
        refine ⟨Nat.succ_le_succ ih.1, fun u hu => ?_, ?_, by rw [ih.2.2.2]⟩
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨(u, .leaf true), List.mem_cons_self, rfl⟩
          · obtain ⟨p, hp, rfl⟩ := ih.2.1 u hu; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
        · have := ih.2.2.1; simp only [wireTrueCount] at this ⊢; omega

/-- Explicit `StdCircuit n` compiler realizing `[SSWX19-E2]` (`Theorem 1`) for any `UTree n (d + 1)`. -/
def compileThm1DT (n d : Nat) : UTree n (d + 1) → StdCircuit n
  | .node q l r =>
      let gs0 : List StdGateOp := [.not q.val]
      let lvl := thm1Levels [(n, l), (q.val, r)] (n + 1)
      let leafWs := collectTrueLeafWires lvl.1
      let baseF := n + 1 + lvl.2.length
      let ors := balancedOrAux leafWs baseF
      ⟨gs0 ++ lvl.2 ++ ors.2, ors.1⟩

/-- **`[SSWX19-E2]` Theorem 1 (`sswx19_thm1_energy_le_dt_sq`):**
Every constant Boolean function has zero circuit energy complexity, and every nonconstant Boolean
function `f : Assignment n → Bool` satisfies `EC(f) ≤ D(f) · (D(f) - 1) / 2 + 4 · D(f) - 2`. -/
theorem sswx19_thm1_energy_le_dt_sq {n : Nat} (f : Assignment n → Bool) :
    (detDepth f = 0 → energyComplexity f = 0) ∧
    (0 < detDepth f →
      energyComplexity f ≤ detDepth f * (detDepth f - 1) / 2 + 4 * detDepth f - 2) := by
  constructor
  · exact (sswx19_thm3_energy_le_n_plus_two_dt f).1
  · intro hd_pos
    obtain ⟨t, ht_dep, ht_eval⟩ := hasDTDepth_detDepth f
    have hd_le_n : detDepth f ≤ n := detDepth_le (hasDTDepth_n f)
    have hn_pos : 0 < n := by omega
    let q₀ : Fin n := ⟨0, hn_pos⟩
    let d := detDepth f - 1
    have hd_eq : detDepth f = d + 1 := by omega
    let ut : UTree n (d + 1) := padToUTree q₀ (d + 1) t (hd_eq ▸ ht_dep)
    have hut_eval : ∀ x, ut.eval x = f x := fun x =>
      (padToUTree_eval q₀ (d + 1) t (hd_eq ▸ ht_dep) x).trans (ht_eval x)
    have hex_true : ∃ x₀ : Assignment n, f x₀ = true := by
      by_contra hno
      push Not at hno
      have hfalse : ∀ x : Assignment n, f x = false := fun x => Bool.eq_false_iff.mpr (hno x)
      have hd0 := detDepth_le (hasDTDepth_const fun x y => (hfalse x).trans (hfalse y).symm)
      omega
    cases hut : ut with
    | node q l r =>
        let gs0 : List StdGateOp := [.not q.val]
        let lvl := thm1Levels [(n, l), (q.val, r)] (n + 1)
        let leafWs := collectTrueLeafWires lvl.1
        let baseF := n + 1 + lvl.2.length
        let ors := balancedOrAux leafWs baseF
        let rawC : StdCircuit n := ⟨gs0 ++ lvl.2 ++ ors.2, ors.1⟩
        let C := compileThm1DT n d (.node q l r)
        have hC_def : C = rawC := rfl
        have hlvl := thm1Levels_spec d 1 [(n, l), (q.val, r)] (n + 1) rfl (le_rfl)
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · simp
            · rcases List.mem_cons.mp hp with rfl | hp <;> [exact Nat.lt_succ_of_lt q.isLt; cases hp])
          (Nat.le_succ n)
        have hleafWs_ne : leafWs ≠ [] := by
          obtain ⟨x₀, hx0⟩ := hex_true
          intro heq
          let vals0 := evalStdGates gs0 (List.ofFn x₀)
          have hv0 : vals0.length = n + 1 := by simp [vals0, gs0, evalStdGates_length]
          have hx0_l : ∀ j : Fin n, OracleCircuit.lookup vals0 j.val = x₀ j := fun j => by
            dsimp only [vals0, gs0]; rw [evalStdGates_prefix _ _ (by rw [List.length_ofFn]; exact j.isLt)]
            exact lookup_ofFn x₀ j.isLt
          have hcnt0 : wireTrueCount vals0 ([(n, l), (q.val, r)].map Prod.fst) ≤ 1 := by
            have hn0 : OracleCircuit.lookup vals0 n = !(x₀ q) := by
              dsimp only [vals0, gs0, evalStdGates, StdGateOp.eval]
              rw [lookup_append_singleton_eq (List.length_ofFn), lookup_ofFn x₀ q.isLt]
            have hq0 : OracleCircuit.lookup vals0 q.val = x₀ q := hx0_l q
            simp [wireTrueCount, hn0, hq0]
          have hlvl_x := hlvl.2.2.2 x₀ vals0 hv0 hx0_l hcnt0
          let valsL := evalStdGates lvl.2 vals0
          have hcol := collectTrueLeafWires_spec lvl.1 valsL x₀
          have hany : (leafWs.any fun w => OracleCircuit.lookup valsL w) = false := by
            simp [leafWs, heq]
          rw [hcol.2.2.2] at hany
          have hact0 : activeSubEval vals0 x₀ [(n, l), (q.val, r)] = true := by
            have hn0 : OracleCircuit.lookup vals0 n = !(x₀ q) := by
              dsimp only [vals0, gs0, evalStdGates, StdGateOp.eval]
              rw [lookup_append_singleton_eq (List.length_ofFn), lookup_ofFn x₀ q.isLt]
            have hq0 : OracleCircuit.lookup vals0 q.val = x₀ q := hx0_l q
            have hut0 : (UTree.node q l r).eval x₀ = true := by rw [← hut, hut_eval x₀, hx0]
            dsimp only [UTree.eval] at hut0
            dsimp only [activeSubEval]
            rw [hn0, hq0]; cases hxq : x₀ q <;> simp_all
          rw [hlvl_x.2.1, hact0] at hany; cases hany
        have hleaf_mem : ∀ w ∈ leafWs, w < baseF := fun w hw => by
          obtain ⟨p, hp, rfl⟩ := (collectTrueLeafWires_spec lvl.1 [] (fun _ => false)).2.1 w hw
          exact hlvl.2.1 p hp
        have hors := balancedOrAux_spec leafWs hleafWs_ne baseF hleaf_mem
        have hraw_wf : rawC.WellFormed := by
          refine StdCircuit.wellFormed_of_forall ?_ ?_
          · dsimp only [rawC]
            have hors_len : ors.1 < baseF + ors.2.length := hors.1
            simp only [List.length_append, gs0, List.length_singleton, baseF] at hors_len ⊢
            omega
          · intro i hi
            dsimp only [rawC] at hi ⊢
            simp only [List.length_append, gs0, List.length_singleton] at hi
            rcases i with _ | i
            · simp [gs0, StdGateOp.inputsLt]
            · by_cases h1 : i < lvl.2.length
              · rw [List.getElem_append_left (by
                    simp only [List.length_append, gs0, List.length_singleton]; omega)]
                have hwf := hlvl.2.2.1 i h1
                have hid : n + 1 + i = n + (i + 1) := by omega
                simpa only [gs0, List.cons_append, List.nil_append, List.getElem_cons_succ,
                  hid] using hwf
              · rw [List.getElem_append_right (by
                    simp only [List.length_append, gs0, List.length_singleton]; omega)]
                have hors_wf : ∀ j (hj : j < ors.2.length), ors.2[j].inputsLt (baseF + j) = true :=
                  hors.2.1
                have hwf := hors_wf (i + 1 - (1 + lvl.2.length)) (by omega)
                have hid : baseF + (i + 1 - (1 + lvl.2.length)) = n + (i + 1) := by
                  dsimp only [baseF]; omega
                rw [hid] at hwf
                simpa only [List.length_append, gs0, List.length_singleton] using hwf
        have hC_wf : C.WellFormed := hraw_wf
        have hC_eval : C.Computes f := fun x => by
          let vals0 := evalStdGates gs0 (List.ofFn x)
          have hv0 : vals0.length = n + 1 := by simp [vals0, gs0, evalStdGates_length]
          have hx_l : ∀ j : Fin n, OracleCircuit.lookup vals0 j.val = x j := fun j => by
            dsimp only [vals0, gs0]; rw [evalStdGates_prefix _ _ (by rw [List.length_ofFn]; exact j.isLt)]
            exact lookup_ofFn x j.isLt
          have hn0 : OracleCircuit.lookup vals0 n = !(x q) := by
            dsimp only [vals0, gs0, evalStdGates, StdGateOp.eval]
            rw [lookup_append_singleton_eq (List.length_ofFn), lookup_ofFn x q.isLt]
          have hq0 : OracleCircuit.lookup vals0 q.val = x q := hx_l q
          have hcnt0 : wireTrueCount vals0 ([(n, l), (q.val, r)].map Prod.fst) ≤ 1 := by
            simp [wireTrueCount, hn0, hq0]
          have hlvl_x := hlvl.2.2.2 x vals0 hv0 hx_l hcnt0
          let valsL := evalStdGates lvl.2 vals0
          have hvL : valsL.length = baseF := by dsimp only [valsL, baseF]; rw [evalStdGates_length, hv0]
          have hors_x := hors.2.2.2 valsL hvL
          have hcol := collectTrueLeafWires_spec lvl.1 valsL x
          dsimp only [StdCircuit.eval, StdCircuit.evalWire]
          rw [hC_def]; dsimp only [rawC]
          rw [evalStdGates_append, evalStdGates_append]
          change OracleCircuit.lookup (evalStdGates ors.2 valsL) ors.1 = f x
          rw [hors_x.1, hcol.2.2.2, hlvl_x.2.1, ← hut_eval x, hut]
          dsimp only [activeSubEval, UTree.eval]
          rw [hn0, hq0]; cases x q <;> simp
        have hC_en : C.energy ≤ detDepth f * (detDepth f - 1) / 2 + 4 * detDepth f - 2 := by
          refine C.energy_le_of_forall fun x => ?_
          let vals0 := evalStdGates gs0 (List.ofFn x)
          have hv0 : vals0.length = n + 1 := by simp [vals0, gs0, evalStdGates_length]
          have hx_l : ∀ j : Fin n, OracleCircuit.lookup vals0 j.val = x j := fun j => by
            dsimp only [vals0, gs0]; rw [evalStdGates_prefix _ _ (by rw [List.length_ofFn]; exact j.isLt)]
            exact lookup_ofFn x j.isLt
          have hn0 : OracleCircuit.lookup vals0 n = !(x q) := by
            dsimp only [vals0, gs0, evalStdGates, StdGateOp.eval]
            rw [lookup_append_singleton_eq (List.length_ofFn), lookup_ofFn x q.isLt]
          have hq0 : OracleCircuit.lookup vals0 q.val = x q := hx_l q
          have hcnt0 : wireTrueCount vals0 ([(n, l), (q.val, r)].map Prod.fst) ≤ 1 := by
            simp [wireTrueCount, hn0, hq0]
          have hlvl_x := hlvl.2.2.2 x vals0 hv0 hx_l hcnt0
          let valsL := evalStdGates lvl.2 vals0
          have hvL : valsL.length = baseF := by dsimp only [valsL, baseF]; rw [evalStdGates_length, hv0]
          have hors_x := hors.2.2.2 valsL hvL
          have hcol := collectTrueLeafWires_spec lvl.1 valsL x
          have hcntL : wireTrueCount valsL leafWs ≤ 1 := hcol.2.2.1.trans (hlvl_x.1.le.trans hcnt0)
          have hor_en : energyOnAux ors.2 valsL ≤ d + 1 := by
            have h := hors_x.2 hcntL
            change energyOnAux ors.2 valsL ≤
              if leafWs.any (fun w => OracleCircuit.lookup valsL w) = true then clog2 leafWs.length else 0 at h
            have hclog : clog2 leafWs.length ≤ d + 1 := by
              have hlen_le : leafWs.length ≤ 2 ^ (d + 1) := by
                have := hcol.1; rw [hlvl.1, Nat.add_comm] at this; exact this
              exact (clog2_le_iff_le_pow _ _).mpr hlen_le
            split_ifs at h <;> omega
          have hgs0_en : energyOnAux gs0 (List.ofFn x) ≤ 1 := by
            simp [gs0, energyOnAux, StdGateOp.isInnerGate]; split_ifs <;> omega
          have hlvl_en : energyOnAux lvl.2 vals0 ≤ thm1EnergySum 1 d := hlvl_x.2.2
          dsimp only [StdCircuit.energyOn]
          rw [hC_def]; dsimp only [rawC]
          rw [energyOnAux_append, energyOnAux_append, evalStdGates_append]
          calc energyOnAux gs0 (List.ofFn x) + energyOnAux lvl.2 vals0 +
              energyOnAux ors.2 valsL
              ≤ 1 + thm1EnergySum 1 d + (d + 1) := by omega
            _ = (d + 1) * d / 2 + 4 * (d + 1) - 2 := thm1Energy_formula d
            _ = detDepth f * (detDepth f - 1) / 2 + 4 * detDepth f - 2 := by rw [hd_eq]; rfl
        exact (energyComplexity_le hC_wf hC_eval).trans hC_en

end PNP.SSWX19DecisionTreeEnergyUB

