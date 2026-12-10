/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SB22QBFGadgetCostAndTreeQEFStrategyCore

/-!
# Concrete Hard `QU-Res` Families, `[SB22-E1]` Cyclic 2-CNF, Treelike `Q-Res`/`QU-Res` `Theorem 27`, & `NC_DOM_04`

This module instantiates the concrete and random hard `QU-Res` QBF families of Agnes Schleitzer and
Olaf Beyersdorff (*"Classes of Hard Formulas for QBF Resolution"*, *SAT 2022*, LIPIcs Vol. 236,
Art. 5, `https://doi.org/10.4230/LIPIcs.SAT.2022.5`; *JAIR* 77, 2023,
`https://doi.org/10.1613/jair.1.14710`) and completes the inline `Theorem 27` treelike lower-bound
engine for `TreeQResProof` and `TreeQUResProof` with the `[P2-SB22-E1]` `NC_DOM_04` witness:

1. **Concrete Propositional Bases & Hard `Σ^b_3` QBF Families (`Ex. 14–17`, `Prop. 22`, `Cor. 24`):**
   - `eqFormula n` (`EQ_n = SC^{EQ}_n`), `icEQFormula n` (`n ≥ 2`), `ecEQFormula n`,
     `scXORFormula n`, general heterogeneous `F_{a_i, b_i}` random composition (`Proposition 22`),
     and `scRGFormula n F hnc` (`Example 23` / `Corollary 24`, `4 n + 1` clauses).
   - **`[SB22-E1]` Implication-Chain Repair:** Proves `icCritClauses n` (`n ≥ 2`) contains width-`1`
     unit clauses `[t_0]` and `[¬t_{n-2}]` (refuting the strict 2-CNF claim, alongside the `n = 1`
     negative index `t_{-1}`), and constructs the strict width-`2`, distinct-variable, minimally
     unsatisfiable cyclic 2-CNF companion `strictCyclic2CNF m` (`m ≥ 2`, `m + 2` clauses) together
     with its `2 ^ (m + 2)` `QU-Res` / `TreeQEF` hardness (`strictCyclic2CNFEQ m`).
2. **Inline `Theorem 27` for Treelike `Q-Res` & `QU-Res` (`TreeQResProof`, `TreeQUResProof`):**
   - Formalizes `TreeQResDeriv`, `TreeQResProof Φ`, and `TreeQUResProof Φ` matching `QBFResStep`,
     proving `qbfTotalCost Φ ≤ π.root.univRedCount + 1 ≤ π.size` 100% inline and choice-free via
     post-order pruned-subtree extraction with literal-inheriting fallback
     `!decide (⟨u, true⟩ ∈ t.clause)`.
   - **`[P2-SB22-E1]` Formal `NC_DOM_04` Counterexample:** On the 4-variable non-monotone false QBF
     `∃ e_0 ∀ u_1 ∃ e_2 ∀ u_3 · (¬e_0 ∨ u_1 ∨ ¬u_3) ∧ (e_0 ∨ ¬u_3)` with a valid 5-node
     `TreeQResProof` reducing `u_1` before `u_3`, proves the naive `cb = false` fallback strategy
     loses on `e_0 = true`, while our post-order pruned-subtree extractor wins on all plays.
-/

set_option autoImplicit false

namespace PNP.SB22HardFamiliesAndTreeQResCore

open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFCostAndCapacityCore
open PNP.QBFCapacityQResLowerBounds
open PNP.SB22QBFGadgetCostAndTreeQEFStrategyCore

/-! ## Section 1: Disjoint Gadget Packing, Propositional Bases, & `Ex. 14–17` / `Prop. 22` / `Cor. 24` -/

/-- Pack `n` variable-disjoint copies of a single gadget `g` into blocks `[i * step, (i+1) * step)`. -/
def repeatDisjointGadget (n step : Nat) (g : Sigma2Gadget)
    (hbound : ∀ v ∈ g.varsX ++ g.varsU, v < step) : DisjointGadgetFamily n where
  gadgets i := renameGadget (fun v => i.val * step + v) (fun _ _ h => by omega) g
  disjoint i j hij v hvi hvj := by
    dsimp only [renameGadget] at hvi hvj
    rw [← List.map_append] at hvi hvj
    obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hvi
    obtain ⟨v₂, hv₂, heq⟩ := List.mem_map.mp hvj
    have h1 := hbound v₁ hv₁
    have h2 := hbound v₂ hv₂
    have hdiv : i.val = j.val := by
      by_cases hlt : i.val < j.val
      · have hle : (i.val + 1) * step ≤ j.val * step := Nat.mul_le_mul_right step hlt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      · by_cases hgt : j.val < i.val
        · have hle : (j.val + 1) * step ≤ i.val * step := Nat.mul_le_mul_right step hgt
          rw [Nat.add_mul, Nat.one_mul] at hle
          omega
        · omega
    exact hij (Fin.ext hdiv)

/-- All variables of `repeatDisjointGadget n step g hbound` lie strictly below `n * step`. -/
theorem repeatDisjointGadget_vars_lt (n step : Nat) (g : Sigma2Gadget)
    (hbound : ∀ v ∈ g.varsX ++ g.varsU, v < step) :
    ∀ v ∈ (repeatDisjointGadget n step g hbound).allVarsX ++
          (repeatDisjointGadget n step g hbound).allVarsU, v < n * step := by
  intro v hv
  have hmem_one : ∀ i : Fin n, ∀ w ∈ ((repeatDisjointGadget n step g hbound).gadgets i).varsX ++
      ((repeatDisjointGadget n step g hbound).gadgets i).varsU, w < n * step := by
    intro i w hw
    dsimp only [repeatDisjointGadget, renameGadget] at hw
    rw [← List.map_append] at hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    have hu_lt := hbound u hu
    have hle : (i.val + 1) * step ≤ n * step := Nat.mul_le_mul_right step i.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  rcases List.mem_append.mp hv with hX | hU
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hX
    exact hmem_one i v (List.mem_append_left _ hi)
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hU
    exact hmem_one i v (List.mem_append_right _ hi)

/-- `repeatDisjointGadget` inherits `HasDisjointWinningPair` from `g`. -/
theorem repeatDisjointGadget_disjointPair (n step : Nat) (g : Sigma2Gadget)
    (hbound : ∀ v ∈ g.varsX ++ g.varsU, v < step) (hdp : HasDisjointWinningPair g) :
    ∀ i : Fin n, HasDisjointWinningPair ((repeatDisjointGadget n step g hbound).gadgets i) :=
  fun i => renameGadget_hasHellyHittingSet (fun v => i.val * step + v) (fun _ _ h => by omega) hdp

/-- Prefix-sum variable offset `∑_{j < k} width j` for heterogeneous gadget families. -/
def prefixOffset (width : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => prefixOffset width k + width k

private theorem prefixOffset_mono (width : Nat → Nat) :
    ∀ {a b : Nat}, a ≤ b → prefixOffset width a ≤ prefixOffset width b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem prefixOffset_lt_of_lt (width : Nat → Nat) {i j : Nat} (hlt : i < j) :
    prefixOffset width i + width i ≤ prefixOffset width j :=
  prefixOffset_mono width hlt

/-- Pack `n` heterogeneous `Sigma2Gadget`s into pairwise disjoint variable intervals using
prefix-sum offsets `prefixOffset width`. -/
def packHeteroGadgets (n : Nat) (gs : Fin n → Sigma2Gadget) (width : Nat → Nat)
    (hbound : ∀ i : Fin n, ∀ v ∈ (gs i).varsX ++ (gs i).varsU, v < width i.val) :
    DisjointGadgetFamily n where
  gadgets i := renameGadget (fun v => prefixOffset width i.val + v) (fun _ _ h => by omega) (gs i)
  disjoint i j hij v hvi hvj := by
    dsimp only [renameGadget] at hvi hvj
    rw [← List.map_append] at hvi hvj
    obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hvi
    obtain ⟨v₂, hv₂, heq⟩ := List.mem_map.mp hvj
    have h1 := hbound i v₁ hv₁
    have h2 := hbound j v₂ hv₂
    by_cases hlt : i.val < j.val
    · have := prefixOffset_lt_of_lt width hlt; omega
    · by_cases hgt : j.val < i.val
      · have := prefixOffset_lt_of_lt width hgt; omega
      · exact hij (Fin.ext (by omega))

/-- All variables of `packHeteroGadgets` lie strictly below `prefixOffset width n`. -/
theorem packHeteroGadgets_vars_lt (n : Nat) (gs : Fin n → Sigma2Gadget) (width : Nat → Nat)
    (hbound : ∀ i : Fin n, ∀ v ∈ (gs i).varsX ++ (gs i).varsU, v < width i.val) :
    ∀ v ∈ (packHeteroGadgets n gs width hbound).allVarsX ++
          (packHeteroGadgets n gs width hbound).allVarsU, v < prefixOffset width n := by
  intro v hv
  have hmem_one : ∀ i : Fin n, ∀ w ∈ ((packHeteroGadgets n gs width hbound).gadgets i).varsX ++
      ((packHeteroGadgets n gs width hbound).gadgets i).varsU, w < prefixOffset width n := by
    intro i w hw
    dsimp only [packHeteroGadgets, renameGadget] at hw
    rw [← List.map_append] at hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    have hu_lt := hbound i u hu
    have hle := prefixOffset_lt_of_lt width i.isLt
    omega
  rcases List.mem_append.mp hv with hX | hU
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hX
    exact hmem_one i v (List.mem_append_left _ hi)
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hU
    exact hmem_one i v (List.mem_append_right _ hi)

/-- Variable list `[offset, offset + 1, ..., offset + m - 1]`. -/
def shiftedRange (offset m : Nat) : List Nat :=
  (List.range m).map (offset + ·)

/-- `shiftedRange offset m` is always duplicate-free. -/
theorem shiftedRange_nodup (offset m : Nat) : (shiftedRange offset m).Nodup :=
  nodup_map_of_inj List.nodup_range (fun _ _ h => by omega)

/-- Membership in `shiftedRange offset m` iff `offset ≤ v < offset + m`. -/
theorem mem_shiftedRange_iff {offset m v : Nat} :
    v ∈ shiftedRange offset m ↔ offset ≤ v ∧ v < offset + m := by
  constructor
  · intro hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    have := List.mem_range.mp hk; omega
  · rintro ⟨h1, h2⟩
    exact List.mem_map.mpr ⟨v - offset, List.mem_range.mpr (by omega), by omega⟩

/-! ### Propositional Base Formulas: `SC_n`, `IC_n`, `[SB22-E1]` `strictCyclic2CNF`, & `EC_n` -/

/-- Critical clauses `[[¬t_0], ..., [¬t_{n-1}]]` of `SC_n` shifted by `offset`. -/
def scCritClauses (n offset : Nat) : List QClause :=
  (List.range n).map fun i => [⟨offset + i, false⟩]

/-- Remaining positive clause `[[t_0, ..., t_{n-1}]]` of `SC_n` shifted by `offset`. -/
def scRemClauses (n offset : Nat) : List QClause :=
  [(List.range n).map fun i => ⟨offset + i, true⟩]

/-- `SC_n` satisfies `IsCriticalSet` for every `n` and `offset`. -/
theorem sc_isCriticalSet (n offset : Nat) :
    IsCriticalSet (scCritClauses n offset) (scRemClauses n offset) := by
  refine ⟨fun a => ?_, fun i hi => ?_⟩
  · cases hev : evalMatrix (scCritClauses n offset ++ scRemClauses n offset) a with
    | false => rfl
    | true =>
        exfalso
        have hall := (evalMatrix_eq_true_iff _ a).mp hev
        have hpos := hall _ (List.mem_append_right _ List.mem_cons_self)
        obtain ⟨l, hl, hlev⟩ := (QClause.eval_eq_true_iff _ a).mp hpos
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
        have hneg := hall [⟨offset + k, false⟩]
          (List.mem_append_left _ (List.mem_map_of_mem hk))
        simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false] at hneg hlev
        cases ha : a (offset + k) <;> simp [ha] at hneg hlev
  · rw [scCritClauses, List.length_map, List.length_range] at hi
    refine ⟨fun v => decide (v = offset + i), fun j hj hne => ?_, ?_⟩
    · rw [scCritClauses, List.length_map, List.length_range] at hj
      simp only [scCritClauses, List.getElem_map, List.getElem_range, QClause.eval, List.any_cons,
        List.any_nil, QLit.eval, Bool.or_false, beq_iff_eq, decide_eq_false_iff_not]
      omega
    · refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
      obtain rfl := List.mem_singleton.mp hc
      exact (QClause.eval_eq_true_iff _ _).mpr
        ⟨⟨offset + i, true⟩, List.mem_map_of_mem (List.mem_range.mpr hi), by simp [QLit.eval]⟩

/-- **Example 7 (`IC_n`, guarded `n ≥ 2`):** Implication-chain clauses
`[¬t_i, t_{i+1}]` (`0 ≤ i < n - 2`) plus boundary unit clauses `[t_0]` and `[¬t_{n-2}]`. -/
def icCritClauses (n offset : Nat) : List QClause :=
  ((List.range (n - 2)).map fun i => [⟨offset + i, false⟩, ⟨offset + (i + 1), true⟩]) ++
  [[⟨offset, true⟩], [⟨offset + (n - 2), false⟩]]

/-- `icCritClauses n offset` has exact length `n` for `2 ≤ n`. -/
theorem icCritClauses_length {n : Nat} (hn : 2 ≤ n) (offset : Nat) :
    (icCritClauses n offset).length = n := by
  simp only [icCritClauses, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  omega

/-- `IC_n` (`2 ≤ n`) is minimally unsatisfiable (`IsCriticalSet (icCritClauses n offset) []`). -/
theorem ic_isCriticalSet {n : Nat} (hn : 2 ≤ n) (offset : Nat) :
    IsCriticalSet (icCritClauses n offset) [] := by
  refine ⟨fun a => ?_, fun i hi => ?_⟩
  · cases hev : evalMatrix (icCritClauses n offset ++ []) a with
    | false => rfl
    | true =>
        exfalso
        rw [List.append_nil] at hev
        have hall := (evalMatrix_eq_true_iff _ a).mp hev
        have hstep : ∀ k ≤ n - 2, a (offset + k) = true := by
          intro k
          induction k with
          | zero =>
              intro _
              have h0 := hall [⟨offset, true⟩] (List.mem_append_right _ List.mem_cons_self)
              simpa [QClause.eval, QLit.eval] using h0
          | succ k ih =>
              intro hk
              have hprev := ih (by omega)
              have himp := hall [⟨offset + k, false⟩, ⟨offset + (k + 1), true⟩]
                (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega))))
              simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false,
                hprev] at himp
              simpa using himp
        have hlast := hstep (n - 2) (Nat.le_refl _)
        have hbot := hall [⟨offset + (n - 2), false⟩]
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp [QClause.eval, QLit.eval, hlast] at hbot
  · have hi' : i < n := (icCritClauses_length hn offset) ▸ hi
    have hget : ∀ (j : Nat) (hj : j < (icCritClauses n offset).length),
        (j < n - 2 ∧ GetElem.getElem (icCritClauses n offset) j hj =
          [⟨offset + j, false⟩, ⟨offset + (j + 1), true⟩]) ∨
        (j = n - 2 ∧ GetElem.getElem (icCritClauses n offset) j hj = [⟨offset, true⟩]) ∨
        (j = n - 1 ∧ GetElem.getElem (icCritClauses n offset) j hj = [⟨offset + (n - 2), false⟩]) := by
      intro j hj
      have hj' : j < n := (icCritClauses_length hn offset) ▸ hj
      let L : List QClause := (List.range (n - 2)).map fun k =>
        [⟨offset + k, false⟩, ⟨offset + (k + 1), true⟩]
      let R : List QClause := [[⟨offset, true⟩], [⟨offset + (n - 2), false⟩]]
      have hlenL : L.length = n - 2 := by simp [L]
      have hdef : icCritClauses n offset = L ++ R := rfl
      have hge : GetElem.getElem (icCritClauses n offset) j hj =
          GetElem.getElem (L ++ R) j (hdef ▸ hj) := by
        cases hdef; rfl
      rw [hge]
      by_cases hjlt : j < n - 2
      · left
        refine ⟨hjlt, ?_⟩
        rw [List.getElem_append_left (by omega)]
        simp [L]
      · rw [List.getElem_append_right (by omega)]
        by_cases hj0 : j = n - 2
        · right; left
          have hsub : j - L.length = 0 := by omega
          exact ⟨hj0, by simp [hsub, R]⟩
        · right; right
          have hsub : j - L.length = 1 := by omega
          exact ⟨by omega, by simp [hsub, R]⟩
    by_cases hlt : i < n - 2
    · refine ⟨fun v => decide (offset ≤ v ∧ v ≤ offset + i), fun j hj hne => ?_, rfl⟩
      rcases hget j hj with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
      · rw [hcl]
        simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq]
        by_cases hji : j < i
        · right; exact decide_eq_true (⟨by omega, by omega⟩ : offset ≤ offset + (j + 1) ∧ _)
        · left; exact decide_eq_false (by omega)
      · rw [hcl]
        simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false, beq_iff_eq]
        exact decide_eq_true (⟨Nat.le_refl _, by omega⟩ : offset ≤ offset ∧ _)
      · rw [hcl]
        simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false, beq_iff_eq]
        exact decide_eq_false (by omega)
    · by_cases hi0 : i = n - 2
      · refine ⟨fun _ => false, fun j hj hne => ?_, rfl⟩
        rcases hget j hj with ⟨_, hcl⟩ | ⟨hj0, _⟩ | ⟨_, hcl⟩
        · rw [hcl]; simp [QClause.eval, QLit.eval]
        · exact False.elim (hne (hj0.trans hi0.symm))
        · rw [hcl]; simp [QClause.eval, QLit.eval]
      · have hi1 : i = n - 1 := by omega
        refine ⟨fun _ => true, fun j hj hne => ?_, rfl⟩
        rcases hget j hj with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨hj1, _⟩
        · rw [hcl]; simp [QClause.eval, QLit.eval]
        · rw [hcl]; simp [QClause.eval, QLit.eval]
        · exact False.elim (hne (hj1.trans hi1.symm))

/-- **`[SB22-E1]` Formal Witness of `IC_n` Width-`1` Unit Clauses & `n = 1` Boundary:**
For every `n ≥ 2`, `icCritClauses n offset` contains two width-`1` unit clauses `[t_0]` and
`[¬t_{n-2}]` (refuting a pure 2-CNF claim), while at `n = 1` the boundary index `n - 2` is
strictly negative (`(1 : Int) - 2 = -1 < 0`). -/
theorem sb22_e1_ic_has_unit_clauses (n : Nat) (_hn : 2 ≤ n) (offset : Nat) :
    [⟨offset, true⟩] ∈ icCritClauses n offset ∧
    ([⟨offset, true⟩] : QClause).length = 1 ∧
    [⟨offset + (n - 2), false⟩] ∈ icCritClauses n offset ∧
    ([⟨offset + (n - 2), false⟩] : QClause).length = 1 ∧
    ((1 : Int) - 2 < 0) :=
  ⟨List.mem_append_right _ List.mem_cons_self, rfl,
   List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, by decide⟩

/-- **`[SB22-E1]` Strict Width-`2` Minimally Unsatisfiable Cyclic 2-CNF (`strictCyclic2CNF`):**
For every `m ≥ 2`, builds `m + 2` clauses on `m` variables `offset .. offset + m - 1` where EVERY
clause has exact width `2` and two distinct variables:
`{t_0, t_1}, {¬t_0, t_1}`, `{¬t_i, t_{i+1}}` (`1 ≤ i ≤ m - 2`), `{¬t_{m-1}, t_0}, {¬t_{m-1}, ¬t_0}`. -/
def strictCyclic2CNF (m offset : Nat) : List QClause :=
  [[⟨offset, true⟩, ⟨offset + 1, true⟩], [⟨offset, false⟩, ⟨offset + 1, true⟩]] ++
  ((List.range (m - 2)).map fun i => [⟨offset + (i + 1), false⟩, ⟨offset + (i + 2), true⟩]) ++
  [[⟨offset + (m - 1), false⟩, ⟨offset, true⟩], [⟨offset + (m - 1), false⟩, ⟨offset, false⟩]]

/-- `strictCyclic2CNF m offset` has exact length `m + 2` for `2 ≤ m`. -/
theorem strictCyclic2CNF_length {m : Nat} (hm : 2 ≤ m) (offset : Nat) :
    (strictCyclic2CNF m offset).length = m + 2 := by
  simp only [strictCyclic2CNF, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  omega

/-- Every clause of `strictCyclic2CNF m offset` (`2 ≤ m`) has exact width `2`, two distinct
variables, and is non-tautological. -/
theorem strictCyclic2CNF_strict_width_two {m : Nat} (hm : 2 ≤ m) (offset : Nat) :
    ∀ c ∈ strictCyclic2CNF m offset,
      c.length = 2 ∧ isNonTaut c = true ∧
      ∃ l₁ l₂ : QLit, c = [l₁, l₂] ∧ l₁.var ≠ l₂.var := by
  have hnt2 : ∀ (v₁ v₂ : Nat) (s₁ s₂ : Bool), v₁ ≠ v₂ →
      isNonTaut [⟨v₁, s₁⟩, ⟨v₂, s₂⟩] = true := by
    intro v₁ v₂ s₁ s₂ hne
    have hne' : v₂ ≠ v₁ := Ne.symm hne
    cases s₁ <;> cases s₂ <;> simp [isNonTaut, isTautology, hne, hne']
  intro c hc
  dsimp only [strictCyclic2CNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact ⟨rfl, hnt2 _ _ _ _ (by omega), ⟨offset, true⟩, ⟨offset + 1, true⟩, rfl, by dsimp; omega⟩
      · obtain rfl := List.mem_singleton.mp h1'
        exact ⟨rfl, hnt2 _ _ _ _ (by omega), ⟨offset, false⟩, ⟨offset + 1, true⟩, rfl, by dsimp; omega⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      exact ⟨rfl, hnt2 _ _ _ _ (by omega), ⟨offset + (i + 1), false⟩, ⟨offset + (i + 2), true⟩,
        rfl, by dsimp; omega⟩
  · rcases List.mem_cons.mp h3 with rfl | h3'
    · exact ⟨rfl, hnt2 _ _ _ _ (by omega), ⟨offset + (m - 1), false⟩, ⟨offset, true⟩, rfl,
        by dsimp; omega⟩
    · obtain rfl := List.mem_singleton.mp h3'
      exact ⟨rfl, hnt2 _ _ _ _ (by omega), ⟨offset + (m - 1), false⟩, ⟨offset, false⟩, rfl,
        by dsimp; omega⟩

/-- `strictCyclic2CNF m offset` (`2 ≤ m`) is minimally unsatisfiable (`IsCriticalSet`). -/
theorem strictCyclic2CNF_isCriticalSet {m : Nat} (hm : 2 ≤ m) (offset : Nat) :
    IsCriticalSet (strictCyclic2CNF m offset) [] := by
  refine ⟨fun a => ?_, fun i hi => ?_⟩
  · cases hev : evalMatrix (strictCyclic2CNF m offset ++ []) a with
    | false => rfl
    | true =>
        exfalso
        rw [List.append_nil] at hev
        have hall := (evalMatrix_eq_true_iff _ a).mp hev
        have h01 := hall [⟨offset, true⟩, ⟨offset + 1, true⟩]
          (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
        have h02 := hall [⟨offset, false⟩, ⟨offset + 1, true⟩]
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have ht1 : a (offset + 1) = true := by
          cases h0 : a offset <;> cases h1 : a (offset + 1) <;>
            simp [QClause.eval, QLit.eval, h0, h1] at h01 h02 ⊢
        have hchain : ∀ k ≤ m - 2, a (offset + (k + 1)) = true := by
          intro k; induction k with
          | zero => intro _; exact ht1
          | succ k ih =>
              intro hk
              have hprev := ih (by omega)
              have himp := hall [⟨offset + (k + 1), false⟩, ⟨offset + (k + 2), true⟩]
                (List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map_of_mem (List.mem_range.mpr (by omega)))))
              simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false,
                hprev] at himp
              simpa using himp
        have hlast : a (offset + (m - 1)) = true := by
          have := hchain (m - 2) (Nat.le_refl _)
          rwa [show m - 2 + 1 = m - 1 from by omega] at this
        have he1 := hall [⟨offset + (m - 1), false⟩, ⟨offset, true⟩]
          (List.mem_append_right _ List.mem_cons_self)
        have he2 := hall [⟨offset + (m - 1), false⟩, ⟨offset, false⟩]
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases h0 : a offset <;> simp [QClause.eval, QLit.eval, hlast, h0] at he1 he2
  · have hi' : i < m + 2 := (strictCyclic2CNF_length hm offset) ▸ hi
    let F := strictCyclic2CNF m offset
    have hidx : ∀ (j : Nat) (hj : j < F.length),
        (j = 0 ∧ F[j]'hj = [⟨offset, true⟩, ⟨offset + 1, true⟩]) ∨
        (j = 1 ∧ F[j]'hj = [⟨offset, false⟩, ⟨offset + 1, true⟩]) ∨
        (2 ≤ j ∧ j < m ∧ F[j]'hj = [⟨offset + (j - 1), false⟩, ⟨offset + j, true⟩]) ∨
        (j = m ∧ F[j]'hj = [⟨offset + (m - 1), false⟩, ⟨offset, true⟩]) ∨
        (j = m + 1 ∧ F[j]'hj = [⟨offset + (m - 1), false⟩, ⟨offset, false⟩]) := by
      intro j hj
      have hj' : j < m + 2 := (strictCyclic2CNF_length hm offset) ▸ hj
      let L1 : List QClause := [[⟨offset, true⟩, ⟨offset + 1, true⟩], [⟨offset, false⟩, ⟨offset + 1, true⟩]]
      let L2 : List QClause := (List.range (m - 2)).map fun k =>
        [⟨offset + (k + 1), false⟩, ⟨offset + (k + 2), true⟩]
      let L3 : List QClause := [[⟨offset + (m - 1), false⟩, ⟨offset, true⟩],
        [⟨offset + (m - 1), false⟩, ⟨offset, false⟩]]
      have hlen1 : L1.length = 2 := rfl
      have hlen2 : L2.length = m - 2 := by simp [L2]
      have hdef : F = (L1 ++ L2) ++ L3 := rfl
      have hge : F[j]'hj = GetElem.getElem ((L1 ++ L2) ++ L3) j (hdef ▸ hj) := by cases hdef; rfl
      rw [hge]
      by_cases h0 : j = 0
      · subst h0; left; exact ⟨rfl, rfl⟩
      · by_cases h1 : j = 1
        · subst h1; right; left; exact ⟨rfl, rfl⟩
        · by_cases hmid : j < m
          · right; right; left
            refine ⟨by omega, hmid, ?_⟩
            rw [List.getElem_append_left (by simp [hlen1, hlen2]; omega),
              List.getElem_append_right (by omega)]
            simp only [hlen1, L2, List.getElem_map, List.getElem_range]
            have hsub1 : j - 2 + 1 = j - 1 := by omega
            have hsub2 : j - 2 + 2 = j := by omega
            rw [hsub1, hsub2]
          · rw [List.getElem_append_right (by simp [hlen1, hlen2]; omega)]
            by_cases hm0 : j = m
            · right; right; right; left
              have hsub : j - (L1 ++ L2).length = 0 := by simp [hlen1, hlen2]; omega
              refine ⟨hm0, ?_⟩
              simp only [hsub, L3, List.getElem_cons_zero]
            · have hm1 : j = m + 1 := by omega
              right; right; right; right
              have hsub : j - (L1 ++ L2).length = 1 := by simp [hlen1, hlen2]; omega
              refine ⟨hm1, ?_⟩
              simp only [hsub, L3, List.getElem_cons_succ, List.getElem_cons_zero]
    by_cases hi0 : i = 0
    · refine ⟨fun _ => false, fun j hj hne => ?_, rfl⟩
      rcases hidx j hj with ⟨rfl, _⟩ | ⟨_, hcl⟩ | ⟨_, _, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
      · exact False.elim (hne hi0.symm)
      · rw [hcl]; simp [QClause.eval, QLit.eval]
      · rw [hcl]; simp [QClause.eval, QLit.eval]
      · rw [hcl]; simp [QClause.eval, QLit.eval]
      · rw [hcl]; simp [QClause.eval, QLit.eval]
    · by_cases hi1 : i = 1
      · refine ⟨fun v => decide (v = offset), fun j hj hne => ?_, rfl⟩
        rcases hidx j hj with ⟨_, hcl⟩ | ⟨rfl, _⟩ | ⟨h2, _, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
        · rw [hcl]; simp [QClause.eval, QLit.eval]
        · exact False.elim (hne hi1.symm)
        · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq]; left; exact decide_eq_false (by omega)
        · rw [hcl]; simp [QClause.eval, QLit.eval]
        · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq]; left; exact decide_eq_false (by omega)
      · by_cases himid : i < m
        · refine ⟨fun v => decide (offset + 1 ≤ v ∧ v ≤ offset + (i - 1)), fun j hj hne => ?_, rfl⟩
          rcases hidx j hj with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨h2, hjm, hcl⟩ | ⟨_, hcl⟩ | ⟨_, hcl⟩
          · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
              Bool.or_false, Bool.or_eq_true, beq_iff_eq]
            right; exact decide_eq_true (⟨Nat.le_refl _, by omega⟩ : offset + 1 ≤ offset + 1 ∧ _)
          · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
              Bool.or_false, Bool.or_eq_true, beq_iff_eq]
            right; exact decide_eq_true (⟨Nat.le_refl _, by omega⟩ : offset + 1 ≤ offset + 1 ∧ _)
          · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
              Bool.or_false, Bool.or_eq_true, beq_iff_eq]
            by_cases hji : j < i
            · right; exact decide_eq_true (⟨by omega, by omega⟩ : offset + 1 ≤ offset + j ∧ _)
            · left; exact decide_eq_false (by omega)
          · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
              Bool.or_false, Bool.or_eq_true, beq_iff_eq]
            left; exact decide_eq_false (by omega)
          · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
              Bool.or_false, Bool.or_eq_true, beq_iff_eq]
            left; exact decide_eq_false (by omega)
        · by_cases him : i = m
          · refine ⟨fun v => decide (offset + 1 ≤ v ∧ v < offset + m), fun j hj hne => ?_, rfl⟩
            rcases hidx j hj with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨h2, hjm, hcl⟩ | ⟨rfl, _⟩ | ⟨_, hcl⟩
            · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
                Bool.or_false, Bool.or_eq_true, beq_iff_eq]
              right; exact decide_eq_true (⟨Nat.le_refl _, by omega⟩ : offset + 1 ≤ offset + 1 ∧ _)
            · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
                Bool.or_false, Bool.or_eq_true, beq_iff_eq]
              right; exact decide_eq_true (⟨Nat.le_refl _, by omega⟩ : offset + 1 ≤ offset + 1 ∧ _)
            · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
                Bool.or_false, Bool.or_eq_true, beq_iff_eq]
              right; exact decide_eq_true (⟨by omega, by omega⟩ : offset + 1 ≤ offset + j ∧ _)
            · exact False.elim (hne him.symm)
            · rw [hcl]; simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval,
                Bool.or_false, Bool.or_eq_true, beq_iff_eq]
              right; exact decide_eq_false (by omega)
          · have him1 : i = m + 1 := by omega
            refine ⟨fun _ => true, fun j hj hne => ?_, rfl⟩
            rcases hidx j hj with ⟨_, hcl⟩ | ⟨_, hcl⟩ | ⟨_, _, hcl⟩ | ⟨_, hcl⟩ | ⟨rfl, _⟩
            · rw [hcl]; simp [QClause.eval, QLit.eval]
            · rw [hcl]; simp [QClause.eval, QLit.eval]
            · rw [hcl]; simp [QClause.eval, QLit.eval]
            · rw [hcl]; simp [QClause.eval, QLit.eval]
            · exact False.elim (hne him1.symm)

/-- **Example 8 (`EC_n`):** Critical clauses `C_i = [¬t_i, t_{i+1}]` for `i < n`. -/
def ecCritClauses (n offset : Nat) : List QClause :=
  (List.range n).map fun i => [⟨offset + i, false⟩, ⟨offset + (i + 1), true⟩]

/-- Remaining clauses of `EC_n`: `D_i = [t_i, ¬t_{i+1}]` (`i < n`), `[t_0, t_n]`, `[¬t_0, ¬t_n]`. -/
def ecRemClauses (n offset : Nat) : List QClause :=
  ((List.range n).map fun i => [⟨offset + i, true⟩, ⟨offset + (i + 1), false⟩]) ++
  [[⟨offset, true⟩, ⟨offset + n, true⟩], [⟨offset, false⟩, ⟨offset + n, false⟩]]

/-- `EC_n` satisfies `IsCriticalSet` for every `n` and `offset`. -/
theorem ec_isCriticalSet (n offset : Nat) :
    IsCriticalSet (ecCritClauses n offset) (ecRemClauses n offset) := by
  refine ⟨fun a => ?_, fun i hi => ?_⟩
  · cases hev : evalMatrix (ecCritClauses n offset ++ ecRemClauses n offset) a with
    | false => rfl
    | true =>
        exfalso
        have hall := (evalMatrix_eq_true_iff _ a).mp hev
        have heq_chain : ∀ k ≤ n, a (offset + k) = a offset := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih =>
              intro hk
              have hprev := ih (by omega)
              have hc := hall [⟨offset + k, false⟩, ⟨offset + (k + 1), true⟩]
                (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega))))
              have hd := hall [⟨offset + k, true⟩, ⟨offset + (k + 1), false⟩]
                (List.mem_append_right _ (List.mem_append_left _
                  (List.mem_map_of_mem (List.mem_range.mpr (by omega)))))
              cases h0 : a (offset + k) <;> cases h1 : a (offset + (k + 1)) <;>
                simp [QClause.eval, QLit.eval, h0, h1] at hc hd
              · rw [← hprev, h0]
              · rw [← hprev, h0]
        have hn_eq := heq_chain n (Nat.le_refl n)
        have hpos := hall [⟨offset, true⟩, ⟨offset + n, true⟩]
          (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
        have hneg := hall [⟨offset, false⟩, ⟨offset + n, false⟩]
          (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
        cases h0 : a offset <;> simp [QClause.eval, QLit.eval, hn_eq, h0] at hpos hneg
  · rw [ecCritClauses, List.length_map, List.length_range] at hi
    refine ⟨fun v => decide (offset ≤ v ∧ v ≤ offset + i), fun j hj hne => ?_, ?_⟩
    · rw [ecCritClauses, List.length_map, List.length_range] at hj
      simp only [ecCritClauses, List.getElem_map, List.getElem_range, QClause.eval, List.any_cons,
        List.any_nil, QLit.eval, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
      by_cases hji : j < i
      · right; exact decide_eq_true (⟨by omega, by omega⟩ : offset ≤ offset + (j + 1) ∧ _)
      · left; exact decide_eq_false (by omega)
    · refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
      dsimp only [ecRemClauses] at hc
      rcases List.mem_append.mp hc with hD | hEnd
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hD
        simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq]
        by_cases hji : j ≤ i
        · left; exact decide_eq_true (⟨by omega, by omega⟩ : offset ≤ offset + j ∧ _)
        · right; exact decide_eq_false (by omega)
      · rcases List.mem_cons.mp hEnd with rfl | hEnd'
        · simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq]
          left; exact decide_eq_true (⟨Nat.le_refl _, by omega⟩ : offset ≤ offset ∧ _)
        · obtain rfl := List.mem_singleton.mp hEnd'
          simp only [QClause.eval, List.any_cons, List.any_nil, QLit.eval, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq]
          right; exact decide_eq_false (by omega)

/-! ### Concrete Hard `Σ^b_3` QBF Families (`Ex. 14–17`, `Prop. 22`, `Ex. 23`, `Cor. 24`) -/

private theorem eqGadget_vars_lt2 : ∀ v ∈ eqGadget.varsX ++ eqGadget.varsU, v < 2 := by
  intro v hv
  simp only [eqGadget, rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
  rcases hv with h | ⟨j, hj, rfl⟩ <;> omega

private theorem xorGadget_vars_lt3 : ∀ v ∈ xorGadget.varsX ++ xorGadget.varsU, v < 3 := by
  intro v hv
  simp only [xorGadget, rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
  rcases hv with h | ⟨j, hj, rfl⟩ <;> omega

private theorem sc_wf_vars (n offset : Nat) :
    ∀ c ∈ scCritClauses n offset ++ scRemClauses n offset,
      ∀ l ∈ c, l.var ∈ shiftedRange offset n := by
  intro c hc l hl
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
    obtain rfl := List.mem_singleton.mp hl
    have := List.mem_range.mp hi
    exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  · obtain rfl := List.mem_singleton.mp h2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have := List.mem_range.mp hi
    exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩

private theorem ic_wf_vars (n : Nat) (hn : 2 ≤ n) (offset : Nat) :
    ∀ c ∈ icCritClauses n offset ++ [],
      ∀ l ∈ c, l.var ∈ shiftedRange offset (n - 1) := by
  intro c hc l hl
  rw [List.append_nil] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
    have hi' := List.mem_range.mp hi
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · obtain rfl := List.mem_singleton.mp hl'
      exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  · rcases List.mem_cons.mp h2 with rfl | h2'
    · obtain rfl := List.mem_singleton.mp hl
      exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · obtain rfl := List.mem_singleton.mp h2'
      obtain rfl := List.mem_singleton.mp hl
      exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩

private theorem strictCyclic2CNF_wf_vars (m : Nat) (hm : 2 ≤ m) (offset : Nat) :
    ∀ c ∈ strictCyclic2CNF m offset ++ [],
      ∀ l ∈ c, l.var ∈ shiftedRange offset m := by
  intro c hc l hl
  rw [List.append_nil] at hc
  dsimp only [strictCyclic2CNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp hl with rfl | hl'
        · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
        · obtain rfl := List.mem_singleton.mp hl'
          exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      · obtain rfl := List.mem_singleton.mp h1'
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
        · obtain rfl := List.mem_singleton.mp hl'
          exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
      have hi' := List.mem_range.mp hi
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      · obtain rfl := List.mem_singleton.mp hl'
        exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  · rcases List.mem_cons.mp h3 with rfl | h3'
    · rcases List.mem_cons.mp hl with rfl | hl'
      · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      · obtain rfl := List.mem_singleton.mp hl'
        exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · obtain rfl := List.mem_singleton.mp h3'
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      · obtain rfl := List.mem_singleton.mp hl'
        exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩

private theorem ec_wf_vars (n offset : Nat) :
    ∀ c ∈ ecCritClauses n offset ++ ecRemClauses n offset,
      ∀ l ∈ c, l.var ∈ shiftedRange offset (n + 1) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hC | hR
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
    have hi' := List.mem_range.mp hi
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · obtain rfl := List.mem_singleton.mp hl'
      exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  · dsimp only [ecRemClauses] at hR
    rcases List.mem_append.mp hR with hD | hE
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hD
      have hi' := List.mem_range.mp hi
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      · obtain rfl := List.mem_singleton.mp hl'
        exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · rcases List.mem_cons.mp hE with rfl | hE'
      · rcases List.mem_cons.mp hl with rfl | hl'
        · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
        · obtain rfl := List.mem_singleton.mp hl'
          exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      · obtain rfl := List.mem_singleton.mp hE'
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
        · obtain rfl := List.mem_singleton.mp hl'
          exact mem_shiftedRange_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩

/-- **Example 14 (`EQ_n = SC^{EQ}_n`):** Equality formula as `SC_n` composed with `n` `EQ` gadgets. -/
def eqFormula (n : Nat) : PCNF :=
  chiGadgetCompose (repeatDisjointGadget n 2 eqGadget eqGadget_vars_lt2)
    (scCritClauses n (2 * n)) (scRemClauses n (2 * n))
    (by simp [scCritClauses]) (shiftedRange (2 * n) n) (shiftedRange_nodup (2 * n) n)
    (fun v hv hm => by
      have h1 := repeatDisjointGadget_vars_lt n 2 eqGadget eqGadget_vars_lt2 v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (sc_wf_vars n (2 * n))

/-- **`Example 14` Hardness (`EQ_n`):** `evalPCNF = false`, `qbfCost ≥ 2 ^ n`, and every `QU-Res`,
`Q-Res`, and `TreeQEFProof` refutation of `eqFormula n` has size `≥ 2 ^ n`. -/
theorem sb22_example14_eq_quRes_lower_bound (n : Nat) :
    evalPCNF (eqFormula n) = false ∧
    (1 ≤ n → 2 ^ n ≤ qbfCost (eqFormula n)) ∧
    (∀ π : QUResProof (eqFormula n), 2 ^ n ≤ π.size) ∧
    (∀ π : QResProof (eqFormula n), 2 ^ n ≤ π.size) ∧
    (∀ π : TreeQEFProof (eqFormula n), 2 ^ n ≤ π.size) := by
  have h := sb22_theorem12_quRes_exp_lower_bound
    (repeatDisjointGadget n 2 eqGadget eqGadget_vars_lt2)
    (repeatDisjointGadget_disjointPair n 2 eqGadget eqGadget_vars_lt2 eqGadget_xorGadget_disjoint.1)
    (scCritClauses n (2 * n)) (scRemClauses n (2 * n)) (by simp [scCritClauses])
    (sc_isCriticalSet n (2 * n)) (shiftedRange (2 * n) n) (shiftedRange_nodup (2 * n) n)
    (fun v hv hm => by
      have h1 := repeatDisjointGadget_vars_lt n 2 eqGadget eqGadget_vars_lt2 v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (sc_wf_vars n (2 * n))
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun π => ?_⟩
  cases n with
  | zero => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) π.root.univRedCount_succ_le_size
  | succ m =>
      exact Nat.le_trans (h.2.1 (Nat.succ_pos m)) (sb22_theorem27_treeQEF_size_ge_qbfTotalCost π).2.1

/-- **Example 15 (`IC^{EQ}_n`, `2 ≤ n`):** Circle formulas from `IC_n` + `EQ` gadgets. -/
def icEQFormula (n : Nat) (hn : 2 ≤ n) : PCNF :=
  chiGadgetCompose (repeatDisjointGadget n 2 eqGadget eqGadget_vars_lt2)
    (icCritClauses n (2 * n)) [] (icCritClauses_length hn (2 * n))
    (shiftedRange (2 * n) (n - 1)) (shiftedRange_nodup (2 * n) (n - 1))
    (fun v hv hm => by
      have h1 := repeatDisjointGadget_vars_lt n 2 eqGadget eqGadget_vars_lt2 v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (ic_wf_vars n hn (2 * n))

/-- **`Example 15` Hardness (`IC^{EQ}_n`, `2 ≤ n`):** `evalPCNF = false`, `qbfCost ≥ 2 ^ n`,
and `QU-Res` / `Q-Res` / `TreeQEFProof` refutation size `≥ 2 ^ n`. -/
theorem sb22_example15_ic_quRes_lower_bound (n : Nat) (hn : 2 ≤ n) :
    evalPCNF (icEQFormula n hn) = false ∧
    2 ^ n ≤ qbfCost (icEQFormula n hn) ∧
    (∀ π : QUResProof (icEQFormula n hn), 2 ^ n ≤ π.size) ∧
    (∀ π : QResProof (icEQFormula n hn), 2 ^ n ≤ π.size) ∧
    (∀ π : TreeQEFProof (icEQFormula n hn), 2 ^ n ≤ π.size) := by
  have h := sb22_theorem12_quRes_exp_lower_bound
    (repeatDisjointGadget n 2 eqGadget eqGadget_vars_lt2)
    (repeatDisjointGadget_disjointPair n 2 eqGadget eqGadget_vars_lt2 eqGadget_xorGadget_disjoint.1)
    (icCritClauses n (2 * n)) [] (icCritClauses_length hn (2 * n))
    (ic_isCriticalSet hn (2 * n)) (shiftedRange (2 * n) (n - 1)) (shiftedRange_nodup (2 * n) (n - 1))
    (fun v hv hm => by
      have h1 := repeatDisjointGadget_vars_lt n 2 eqGadget eqGadget_vars_lt2 v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (ic_wf_vars n hn (2 * n))
  have hcost := h.2.1 (by omega)
  exact ⟨h.1, hcost, h.2.2.1, h.2.2.2, fun π =>
    Nat.le_trans hcost (sb22_theorem27_treeQEF_size_ge_qbfTotalCost π).2.1⟩

/-- **`[SB22-E1]` Strict Width-`2` Cyclic 2-CNF Companion (`strictCyclic2CNFEQ m`, `2 ≤ m`):**
Composes `strictCyclic2CNF m` (`m + 2` strict width-`2` clauses) with `m + 2` `EQ` gadgets. -/
def strictCyclic2CNFEQ (m : Nat) (hm : 2 ≤ m) : PCNF :=
  chiGadgetCompose (repeatDisjointGadget (m + 2) 2 eqGadget eqGadget_vars_lt2)
    (strictCyclic2CNF m (2 * (m + 2))) [] (strictCyclic2CNF_length hm (2 * (m + 2)))
    (shiftedRange (2 * (m + 2)) m) (shiftedRange_nodup (2 * (m + 2)) m)
    (fun v hv hm' => by
      have h1 := repeatDisjointGadget_vars_lt (m + 2) 2 eqGadget eqGadget_vars_lt2 v hv
      have h2 := mem_shiftedRange_iff.mp hm'; omega)
    (strictCyclic2CNF_wf_vars m hm (2 * (m + 2)))

/-- **`[SB22-E1]` Hardness of `strictCyclic2CNFEQ m` (`2 ≤ m`):** `qbfCost ≥ 2 ^ (m + 2)` and
every `QU-Res` / `Q-Res` / `TreeQEFProof` refutation has size `≥ 2 ^ (m + 2)`. -/
theorem sb22_e1_strictCyclic2CNF_quRes_lower_bound (m : Nat) (hm : 2 ≤ m) :
    evalPCNF (strictCyclic2CNFEQ m hm) = false ∧
    2 ^ (m + 2) ≤ qbfCost (strictCyclic2CNFEQ m hm) ∧
    (∀ π : QUResProof (strictCyclic2CNFEQ m hm), 2 ^ (m + 2) ≤ π.size) ∧
    (∀ π : TreeQEFProof (strictCyclic2CNFEQ m hm), 2 ^ (m + 2) ≤ π.size) := by
  have h := sb22_theorem12_quRes_exp_lower_bound
    (repeatDisjointGadget (m + 2) 2 eqGadget eqGadget_vars_lt2)
    (repeatDisjointGadget_disjointPair (m + 2) 2 eqGadget eqGadget_vars_lt2
      eqGadget_xorGadget_disjoint.1)
    (strictCyclic2CNF m (2 * (m + 2))) [] (strictCyclic2CNF_length hm (2 * (m + 2)))
    (strictCyclic2CNF_isCriticalSet hm (2 * (m + 2)))
    (shiftedRange (2 * (m + 2)) m) (shiftedRange_nodup (2 * (m + 2)) m)
    (fun v hv hm' => by
      have h1 := repeatDisjointGadget_vars_lt (m + 2) 2 eqGadget eqGadget_vars_lt2 v hv
      have h2 := mem_shiftedRange_iff.mp hm'; omega)
    (strictCyclic2CNF_wf_vars m hm (2 * (m + 2)))
  have hcost := h.2.1 (by omega)
  exact ⟨h.1, hcost, h.2.2.1, fun π =>
    Nat.le_trans hcost (sb22_theorem27_treeQEF_size_ge_qbfTotalCost π).2.1⟩

/-- **Example 16 (`EC^{EQ}_n`):** Equivalence formulas from `EC_n` + `EQ` gadgets. -/
def ecEQFormula (n : Nat) : PCNF :=
  chiGadgetCompose (repeatDisjointGadget n 2 eqGadget eqGadget_vars_lt2)
    (ecCritClauses n (2 * n)) (ecRemClauses n (2 * n))
    (by simp [ecCritClauses]) (shiftedRange (2 * n) (n + 1)) (shiftedRange_nodup (2 * n) (n + 1))
    (fun v hv hm => by
      have h1 := repeatDisjointGadget_vars_lt n 2 eqGadget eqGadget_vars_lt2 v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (ec_wf_vars n (2 * n))

/-- **`Example 16` Hardness (`EC^{EQ}_n`):** `evalPCNF = false`, `qbfCost ≥ 2 ^ n`, and
`QU-Res` / `Q-Res` / `TreeQEFProof` refutation size `≥ 2 ^ n`. -/
theorem sb22_example16_ec_quRes_lower_bound (n : Nat) :
    evalPCNF (ecEQFormula n) = false ∧
    (1 ≤ n → 2 ^ n ≤ qbfCost (ecEQFormula n)) ∧
    (∀ π : QUResProof (ecEQFormula n), 2 ^ n ≤ π.size) ∧
    (∀ π : TreeQEFProof (ecEQFormula n), 2 ^ n ≤ π.size) := by
  have h := sb22_theorem12_quRes_exp_lower_bound
    (repeatDisjointGadget n 2 eqGadget eqGadget_vars_lt2)
    (repeatDisjointGadget_disjointPair n 2 eqGadget eqGadget_vars_lt2 eqGadget_xorGadget_disjoint.1)
    (ecCritClauses n (2 * n)) (ecRemClauses n (2 * n)) (by simp [ecCritClauses])
    (ec_isCriticalSet n (2 * n)) (shiftedRange (2 * n) (n + 1)) (shiftedRange_nodup (2 * n) (n + 1))
    (fun v hv hm => by
      have h1 := repeatDisjointGadget_vars_lt n 2 eqGadget eqGadget_vars_lt2 v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (ec_wf_vars n (2 * n))
  refine ⟨h.1, h.2.1, h.2.2.1, fun π => ?_⟩
  cases n with
  | zero => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) π.root.univRedCount_succ_le_size
  | succ m =>
      exact Nat.le_trans (h.2.1 (Nat.succ_pos m)) (sb22_theorem27_treeQEF_size_ge_qbfTotalCost π).2.1

/-- **Example 17 (`SC^{XOR}_n`):** `SC_n` composed with `n` `XOR` gadgets. -/
def scXORFormula (n : Nat) : PCNF :=
  chiGadgetCompose (repeatDisjointGadget n 3 xorGadget xorGadget_vars_lt3)
    (scCritClauses n (3 * n)) (scRemClauses n (3 * n))
    (by simp [scCritClauses]) (shiftedRange (3 * n) n) (shiftedRange_nodup (3 * n) n)
    (fun v hv hm => by
      have h1 := repeatDisjointGadget_vars_lt n 3 xorGadget xorGadget_vars_lt3 v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (sc_wf_vars n (3 * n))

/-- **`Example 17` Hardness (`SC^{XOR}_n`):** `evalPCNF = false`, `qbfCost ≥ 2 ^ n`, and
`QU-Res` / `TreeQEFProof` refutation size `≥ 2 ^ n`. -/
theorem sb22_example17_scXOR_quRes_lower_bound (n : Nat) :
    evalPCNF (scXORFormula n) = false ∧
    (1 ≤ n → 2 ^ n ≤ qbfCost (scXORFormula n)) ∧
    (∀ π : QUResProof (scXORFormula n), 2 ^ n ≤ π.size) ∧
    (∀ π : TreeQEFProof (scXORFormula n), 2 ^ n ≤ π.size) := by
  have h := sb22_theorem12_quRes_exp_lower_bound
    (repeatDisjointGadget n 3 xorGadget xorGadget_vars_lt3)
    (repeatDisjointGadget_disjointPair n 3 xorGadget xorGadget_vars_lt3 eqGadget_xorGadget_disjoint.2)
    (scCritClauses n (3 * n)) (scRemClauses n (3 * n)) (by simp [scCritClauses])
    (sc_isCriticalSet n (3 * n)) (shiftedRange (3 * n) n) (shiftedRange_nodup (3 * n) n)
    (fun v hv hm => by
      have h1 := repeatDisjointGadget_vars_lt n 3 xorGadget xorGadget_vars_lt3 v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (sc_wf_vars n (3 * n))
  refine ⟨h.1, h.2.1, h.2.2.1, fun π => ?_⟩
  cases n with
  | zero => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) π.root.univRedCount_succ_le_size
  | succ m =>
      exact Nat.le_trans (h.2.1 (Nat.succ_pos m)) (sb22_theorem27_treeQEF_size_ge_qbfTotalCost π).2.1

/-- **SB '22 Proposition 22 (Random `(a_i, b_i)`-Gadgets + Minimally Unsatisfiable Base `χ_n`):**
For ANY `n`, ANY arities `a, b : Fin n → Nat`, ANY non-constant Boolean functions
`F i : (Fin (a i) → Bool) → (Fin (b i) → Bool)` packed into disjoint variable intervals, and ANY
minimally unsatisfiable CNF `χ` of length `n` on disjoint existential variables `varsT`, the
composed QBF `χ^{RG}_n` is false and requires `qbfCost ≥ 2 ^ n` (for `1 ≤ n`), `QU-Res ≥ 2 ^ n`,
and `TreeQEFProof ≥ 2 ^ n`. -/
theorem sb22_proposition22_random_rg_quRes_lower_bound {n : Nat}
    (a b : Fin n → Nat)
    (F : ∀ i : Fin n, (Fin (a i) → Bool) → (Fin (b i) → Bool))
    (hnc : ∀ i : Fin n, ∃ x₀ x₁ : Fin (a i) → Bool, F i x₀ ≠ F i x₁)
    (χ : List QClause) (hlen : χ.length = n) (hmu : IsMinUnsatQCNF χ)
    (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈
      (packHeteroGadgets n (fun i => rgGadget (a i) (b i) (F i) (hnc i))
        (fun k => if hk : k < n then a ⟨k, hk⟩ + b ⟨k, hk⟩ else 0)
        (fun i v hv => by
          rcases i with ⟨iv, hiv⟩
          simp only [hiv, ↓reduceDIte]
          simp only [rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
          rcases hv with h | ⟨j, hj, rfl⟩ <;> omega)).allVarsX ++
      (packHeteroGadgets n (fun i => rgGadget (a i) (b i) (F i) (hnc i))
        (fun k => if hk : k < n then a ⟨k, hk⟩ + b ⟨k, hk⟩ else 0)
        (fun i v hv => by
          rcases i with ⟨iv, hiv⟩
          simp only [hiv, ↓reduceDIte]
          simp only [rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
          rcases hv with h | ⟨j, hj, rfl⟩ <;> omega)).allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ χ ++ [], ∀ l ∈ c, l.var ∈ varsT) :
    let Φ := packHeteroGadgets n (fun i => rgGadget (a i) (b i) (F i) (hnc i))
      (fun k => if hk : k < n then a ⟨k, hk⟩ + b ⟨k, hk⟩ else 0)
      (fun i v hv => by
        rcases i with ⟨iv, hiv⟩
        simp only [hiv, ↓reduceDIte]
        simp only [rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
        rcases hv with h | ⟨j, hj, rfl⟩ <;> omega)
    let Ψ := chiGadgetCompose Φ χ [] hlen varsT hndT hdisjT hwf_chi
    evalPCNF Ψ = false ∧
    (1 ≤ n → 2 ^ n ≤ qbfCost Ψ) ∧
    (∀ π : QUResProof Ψ, 2 ^ n ≤ π.size) ∧
    (∀ π : TreeQEFProof Ψ, 2 ^ n ≤ π.size) := by
  intro Φ Ψ
  have hdp : ∀ i : Fin n, HasDisjointWinningPair (Φ.gadgets i) := fun i =>
    renameGadget_hasHellyHittingSet _ (fun _ _ h => by omega)
      (sb22_lemma20_rgGadget (a i) (b i) (F i) (hnc i)).2.1
  have h := sb22_theorem12_quRes_exp_lower_bound Φ hdp χ [] hlen
    (isCriticalSet_of_minUnsat hmu) varsT hndT hdisjT hwf_chi
  refine ⟨h.1, h.2.1, h.2.2.1, fun π => ?_⟩
  cases n with
  | zero => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) π.root.univRedCount_succ_le_size
  | succ m =>
      exact Nat.le_trans (h.2.1 (Nat.succ_pos m)) (sb22_theorem27_treeQEF_size_ge_qbfTotalCost π).2.1

/-- **Example 23 (`SC^{RG}_n`):** `SC_n` composed with `n` arbitrary non-constant `F_{2,1}`-gadgets
(`14` choices per index per `[SB22-E2]`, total `4 * n + 1` clauses). -/
def scRGFormula (n : Nat)
    (F : Fin n → (Fin 2 → Bool) → (Fin 1 → Bool))
    (hnc : ∀ i : Fin n, ∃ x₀ x₁ : Fin 2 → Bool, F i x₀ ≠ F i x₁) : PCNF :=
  let Φ := packHeteroGadgets n (fun i => rgGadget 2 1 (F i) (hnc i)) (fun _ => 3)
    (fun _ v hv => by
      simp only [rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
      rcases hv with h | ⟨j, hj, rfl⟩ <;> omega)
  chiGadgetCompose Φ (scCritClauses n (prefixOffset (fun _ => 3) n))
    (scRemClauses n (prefixOffset (fun _ => 3) n)) (by simp [scCritClauses])
    (shiftedRange (prefixOffset (fun _ => 3) n) n)
    (shiftedRange_nodup (prefixOffset (fun _ => 3) n) n)
    (fun v hv hm => by
      have h1 := packHeteroGadgets_vars_lt n (fun i => rgGadget 2 1 (F i) (hnc i)) (fun _ => 3)
        (fun _ v hv => by
          simp only [rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
          rcases hv with h | ⟨j, hj, rfl⟩ <;> omega) v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (sc_wf_vars n (prefixOffset (fun _ => 3) n))

/-- **SB '22 Corollary 24 (`SC^{RG}_n` Clause Count & `2 ^ n` Hardness):**
For every `n` and every choice of `n` non-constant `F_{2,1}` functions, `scRGFormula n F hnc` has
exact clause count `4 * n + 1`, evaluates to `false`, and requires `qbfCost ≥ 2 ^ n` (`1 ≤ n`),
`QU-Res ≥ 2 ^ n`, and `TreeQEFProof ≥ 2 ^ n`. -/
theorem sb22_corollary24_scRG_quRes_lower_bound (n : Nat)
    (F : Fin n → (Fin 2 → Bool) → (Fin 1 → Bool))
    (hnc : ∀ i : Fin n, ∃ x₀ x₁ : Fin 2 → Bool, F i x₀ ≠ F i x₁) :
    (scRGFormula n F hnc).matrix.length = 4 * n + 1 ∧
    evalPCNF (scRGFormula n F hnc) = false ∧
    (1 ≤ n → 2 ^ n ≤ qbfCost (scRGFormula n F hnc)) ∧
    (∀ π : QUResProof (scRGFormula n F hnc), 2 ^ n ≤ π.size) ∧
    (∀ π : TreeQEFProof (scRGFormula n F hnc), 2 ^ n ≤ π.size) := by
  let Φ := packHeteroGadgets n (fun i => rgGadget 2 1 (F i) (hnc i)) (fun _ => 3)
    (fun _ v hv => by
      simp only [rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
      rcases hv with h | ⟨j, hj, rfl⟩ <;> omega)
  have hlen_mat : (scRGFormula n F hnc).matrix.length = 4 * n + 1 := by
    dsimp only [scRGFormula, chiGadgetCompose, scRemClauses]
    rw [List.length_append, List.length_singleton]
    have hflat : ∀ (is : List (Fin n)) (f : Fin n → QClause),
        (is.flatMap fun i => clauseProduct (Φ.gadgets i).matrix (f i)).length = 4 * is.length := by
      intro is f; induction is with
      | nil => rfl
      | cons i rest ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
          have h4 : (clauseProduct (Φ.gadgets i).matrix (f i)).length = 4 := by
            simp only [clauseProduct, List.length_map, Φ, packHeteroGadgets, renameGadget,
              rgGadget, rgMatrix_length]
            rfl
          rw [h4]; omega
    exact congrArg (· + 1) (by
      simpa only [Φ, List.length_finRange] using hflat (List.finRange n)
        (fun i => GetElem.getElem (scCritClauses n (prefixOffset (fun _ => 3) n)) i.val
          (by simp [scCritClauses])))
  have hdp : ∀ i : Fin n, HasDisjointWinningPair (Φ.gadgets i) := fun i =>
    renameGadget_hasHellyHittingSet _ (fun _ _ h => by omega)
      (sb22_lemma20_rgGadget 2 1 (F i) (hnc i)).2.1
  have h := sb22_theorem12_quRes_exp_lower_bound Φ hdp
    (scCritClauses n (prefixOffset (fun _ => 3) n))
    (scRemClauses n (prefixOffset (fun _ => 3) n)) (by simp [scCritClauses])
    (sc_isCriticalSet n (prefixOffset (fun _ => 3) n))
    (shiftedRange (prefixOffset (fun _ => 3) n) n)
    (shiftedRange_nodup (prefixOffset (fun _ => 3) n) n)
    (fun v hv hm => by
      have h1 := packHeteroGadgets_vars_lt n (fun i => rgGadget 2 1 (F i) (hnc i)) (fun _ => 3)
        (fun _ v hv => by
          simp only [rgGadget, List.mem_append, List.mem_range, List.mem_map] at hv
          rcases hv with h | ⟨j, hj, rfl⟩ <;> omega) v hv
      have h2 := mem_shiftedRange_iff.mp hm; omega)
    (sc_wf_vars n (prefixOffset (fun _ => 3) n))
  refine ⟨hlen_mat, h.1, h.2.1, h.2.2.1, fun π => ?_⟩
  cases n with
  | zero => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) π.root.univRedCount_succ_le_size
  | succ m =>
      exact Nat.le_trans (h.2.1 (Nat.succ_pos m)) (sb22_theorem27_treeQEF_size_ge_qbfTotalCost π).2.1

/-! ## Section 2: Inline `Theorem 27` for Treelike `Q-Res` / `QU-Res` & `[P2-SB22-E1]` `NC_DOM_04` -/

/-- Treelike `Q-Res` / `QU-Res` derivation tree over `QClause` (with internal `.trueLeaf` pruned
leaf disallowed in user proofs). -/
inductive TreeQResDeriv where
  | trueLeaf (c : QClause) : TreeQResDeriv
  | axiomClause (c : QClause) : TreeQResDeriv
  | resolve (piv : Nat) (left right : TreeQResDeriv) (c : QClause) : TreeQResDeriv
  | univRed (u : Nat) (child : TreeQResDeriv) (c : QClause) : TreeQResDeriv
  deriving DecidableEq, Repr

/-- Clause derived at the root of a `TreeQResDeriv`. -/
def TreeQResDeriv.clause : TreeQResDeriv → QClause
  | .trueLeaf c | .axiomClause c | .resolve _ _ _ c | .univRed _ _ c => c

/-- Node count of a `TreeQResDeriv`. -/
def TreeQResDeriv.size : TreeQResDeriv → Nat
  | .trueLeaf _ | .axiomClause _ => 1
  | .resolve _ l r _ => 1 + l.size + r.size
  | .univRed _ ch _ => 1 + ch.size

/-- Number of `.univRed` nodes in a `TreeQResDeriv`. -/
def TreeQResDeriv.univRedCount : TreeQResDeriv → Nat
  | .trueLeaf _ | .axiomClause _ => 0
  | .resolve _ l r _ => l.univRedCount + r.univRedCount
  | .univRed _ ch _ => 1 + ch.univRedCount

/-- Every `TreeQResDeriv` satisfies `t.univRedCount + 1 ≤ t.size`. -/
theorem TreeQResDeriv.univRedCount_succ_le_size : ∀ t : TreeQResDeriv, t.univRedCount + 1 ≤ t.size
  | .trueLeaf _ | .axiomClause _ => Nat.le_refl 1
  | .resolve _ l r _ => by
      have hl := l.univRedCount_succ_le_size
      have hr := r.univRedCount_succ_le_size
      dsimp only [univRedCount, size]; omega
  | .univRed _ ch _ => by
      have hc := ch.univRedCount_succ_le_size
      dsimp only [univRedCount, size]; omega

/-- Local syntactic validity of a `TreeQResDeriv` (`allowUniv = false` gives `Tree-Q-Res`;
`true` gives `Tree-QU-Res`), matching `QBFResStep.isValid` verbatim. -/
def TreeQResDeriv.isValid (allowUniv : Bool) (Φ : PCNF) : TreeQResDeriv → Bool
  | .trueLeaf _ => false
  | .axiomClause c => decide (c ∈ Φ.matrix) && isNonTaut c
  | .resolve piv l r c =>
      let pivotOk :=
        if allowUniv then decide (piv ∈ prefixVars Φ.qprefix)
        else quantOf Φ.qprefix piv == some .exist
      l.isValid allowUniv Φ && r.isValid allowUniv Φ &&
      pivotOk &&
      decide (({ var := piv, sign := true } : QLit) ∈ l.clause) &&
      decide (({ var := piv, sign := false } : QLit) ∈ r.clause) &&
      l.clause.all (fun x => decide (x = ⟨piv, true⟩) || decide (x ∈ c)) &&
      r.clause.all (fun x => decide (x = ⟨piv, false⟩) || decide (x ∈ c)) &&
      c.all (fun x =>
        (decide (x ∈ l.clause) && decide (x ≠ ⟨piv, true⟩)) ||
        (decide (x ∈ r.clause) && decide (x ≠ ⟨piv, false⟩))) &&
      isNonTaut c
  | .univRed u ch c =>
      ch.isValid allowUniv Φ &&
      (quantOf Φ.qprefix u == some .univ) &&
      ch.clause.all (fun l => !(quantOf Φ.qprefix l.var == some .exist) ||
        decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) &&
      ch.clause.all (fun l => decide (l.var = u) || decide (l ∈ c)) &&
      c.all (fun l => decide (l ∈ ch.clause) && decide (l.var ≠ u)) &&
      isNonTaut c

/-- **Treelike `Q-Res` Refutation (`TreeQResProof Φ`):** Tree-structured `Q-Res` deriving `[]`. -/
structure TreeQResProof (Φ : PCNF) where
  root : TreeQResDeriv
  valid : root.isValid false Φ = true
  concludes_nil : root.clause = []

/-- Node count of a `TreeQResProof Φ`. -/
def TreeQResProof.size {Φ : PCNF} (π : TreeQResProof Φ) : Nat := π.root.size

/-- **Treelike `QU-Res` Refutation (`TreeQUResProof Φ`):** Tree-structured `QU-Res` deriving `[]`. -/
structure TreeQUResProof (Φ : PCNF) where
  root : TreeQResDeriv
  valid : root.isValid true Φ = true
  concludes_nil : root.clause = []

/-- Node count of a `TreeQUResProof Φ`. -/
def TreeQUResProof.size {Φ : PCNF} (π : TreeQUResProof Φ) : Nat := π.root.size

/-- Evaluate only those literals of `c` whose quantifier level in `P` lies strictly below `k`. -/
def evalPrefixClause (P : Prefix) (k : Nat) (c : QClause) (a : QAssign) : Bool :=
  c.any fun l => decide (levelOf P l.var < k) && l.eval a

/-- Post-order listing (deepest first) of all `(concl, child)` pairs of `.univRed u child concl`
nodes in `t`. -/
def TreeQResDeriv.postorderUnivReds (u : Nat) : TreeQResDeriv → List (QClause × TreeQResDeriv)
  | .trueLeaf _ | .axiomClause _ => []
  | .resolve _ l r _ => l.postorderUnivReds u ++ r.postorderUnivReds u
  | .univRed v ch c => ch.postorderUnivReds u ++ if v = u then [(c, ch)] else []

/-- Prune every `.univRed u ch c` in `t` into `.trueLeaf c`, preserving `.clause` identically. -/
def TreeQResDeriv.pruneU (u : Nat) : TreeQResDeriv → TreeQResDeriv
  | .trueLeaf c => .trueLeaf c
  | .axiomClause c => .axiomClause c
  | .resolve piv l r c => .resolve piv (l.pruneU u) (r.pruneU u) c
  | .univRed v ch c => if v = u then .trueLeaf c else .univRed v (ch.pruneU u) c

private theorem TreeQResDeriv.clause_pruneU (u : Nat) :
    ∀ t : TreeQResDeriv, (t.pruneU u).clause = t.clause
  | .trueLeaf _ | .axiomClause _ | .resolve _ _ _ _ => rfl
  | .univRed v _ _ => by dsimp only [pruneU]; split_ifs <;> rfl

/-- Exact tree-partition identity for `TreeQResDeriv.univRedCount`. -/
theorem TreeQResDeriv.univRedCount_pruneU_add_postorder (u : Nat) :
    ∀ t : TreeQResDeriv,
      (t.pruneU u).univRedCount +
        ((t.postorderUnivReds u).map fun p => (p.2.pruneU u).univRedCount + 1).sum =
      t.univRedCount
  | .trueLeaf _ | .axiomClause _ => rfl
  | .resolve _ l r _ => by
      have hl := univRedCount_pruneU_add_postorder u l
      have hr := univRedCount_pruneU_add_postorder u r
      dsimp only [pruneU, postorderUnivReds, univRedCount]
      rw [List.map_append, List.sum_append]; omega
  | .univRed v ch c => by
      have hc := univRedCount_pruneU_add_postorder u ch
      dsimp only [pruneU, postorderUnivReds, univRedCount]
      by_cases hvu : v = u
      · simp only [hvu, ↓reduceIte, univRedCount, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · simp only [hvu, ↓reduceIte, univRedCount, List.append_nil]
        omega

/-- Choice of bit falsifying any literal of universal variable `u` in non-tautological clause `c`. -/
def falsifyUnivLitBit (u : Nat) (c : QClause) : Bool :=
  !decide (({ var := u, sign := true } : QLit) ∈ c)

/-- Single universal-round step of our post-order pruned-subtree `TreeQRes` / `TreeQURes`
strategy extractor (inherits literal polarity via `falsifyUnivLitBit` on non-monotone trees!). -/
def treeQResStep (P : Prefix) (k u : Nat) (cur : QAssign) (t : TreeQResDeriv) :
    Bool × TreeQResDeriv :=
  match (t.postorderUnivReds u).find? (fun p => !evalPrefixClause P k p.1 cur) with
  | some (_, ch) => (falsifyUnivLitBit u ch.clause, ch.pruneU u)
  | none => (falsifyUnivLitBit u t.clause, t.pruneU u)

/-- Prefix-ordered execution of the post-order pruned-subtree `TreeQRes` / `TreeQURes` extractor. -/
def runTreeQRes (PFull : Prefix) :
    Nat → Prefix → QAssign → TreeQResDeriv → QAssign → QAssign × TreeQResDeriv × List Bool
  | _, [], cur, t, _ => (cur, t, [])
  | k, (.exist, x) :: rest, cur, t, e =>
      runTreeQRes PFull (k + 1) rest (updateAssign cur x (e x)) t e
  | k, (.univ, u) :: rest, cur, t, e =>
      let st := treeQResStep PFull k u cur t
      let res := runTreeQRes PFull (k + 1) rest (updateAssign cur u st.1) st.2 e
      (res.1, res.2.1, st.1 :: res.2.2)

/-- Finite response-vector cover for `runTreeQRes`, independent of existential play `e`. -/
def qresRespCover : Prefix → TreeQResDeriv → List (List Bool)
  | [], _ => [[]]
  | (.exist, _) :: rest, t => qresRespCover rest t
  | (.univ, u) :: rest, t =>
      ((qresRespCover rest (t.pruneU u)).map (falsifyUnivLitBit u t.clause :: ·)) ++
      ((t.postorderUnivReds u).flatMap fun p =>
        (qresRespCover rest (p.2.pruneU u)).map (falsifyUnivLitBit u p.2.clause :: ·))

private theorem qresRespCover_length_le :
    ∀ (P : Prefix) (t : TreeQResDeriv), (qresRespCover P t).length ≤ t.univRedCount + 1
  | [], _ => Nat.succ_le_succ (Nat.zero_le _)
  | (.exist, _) :: rest, t => qresRespCover_length_le rest t
  | (.univ, u) :: rest, t => by
      dsimp only [qresRespCover]
      rw [List.length_append, List.length_map]
      have h1 := qresRespCover_length_le rest (t.pruneU u)
      have h2 : ∀ ps : List (QClause × TreeQResDeriv),
          (ps.flatMap fun p =>
            (qresRespCover rest (p.2.pruneU u)).map (falsifyUnivLitBit u p.2.clause :: ·)).length ≤
          (ps.map fun p => (p.2.pruneU u).univRedCount + 1).sum := by
        intro ps; induction ps with
        | nil => exact Nat.le_refl 0
        | cons p ps ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons]
            exact Nat.add_le_add (qresRespCover_length_le rest (p.2.pruneU u)) ih
      have hpart := TreeQResDeriv.univRedCount_pruneU_add_postorder u t
      have h2' := h2 (t.postorderUnivReds u)
      omega

private theorem runTreeQRes_mem_cover (PFull : Prefix) :
    ∀ (k : Nat) (P : Prefix) (cur : QAssign) (t : TreeQResDeriv) (e : QAssign),
      (runTreeQRes PFull k P cur t e).2.2 ∈ qresRespCover P t
  | _, [], _, _, _ => List.mem_cons_self
  | k, (.exist, x) :: rest, cur, t, e =>
      runTreeQRes_mem_cover PFull (k + 1) rest (updateAssign cur x (e x)) t e
  | k, (.univ, u) :: rest, cur, t, e => by
      dsimp only [runTreeQRes, treeQResStep, qresRespCover]
      cases hf : (t.postorderUnivReds u).find? (fun p => !evalPrefixClause PFull k p.1 cur) with
      | none =>
          exact List.mem_append_left _ (List.mem_map_of_mem
            (runTreeQRes_mem_cover PFull (k + 1) rest
              (updateAssign cur u (falsifyUnivLitBit u t.clause)) (t.pruneU u) e))
      | some p =>
          have hpm := List.mem_of_find?_eq_some hf
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨p, hpm, List.mem_map_of_mem
              (runTreeQRes_mem_cover PFull (k + 1) rest
                (updateAssign cur u (falsifyUnivLitBit u p.2.clause)) (p.2.pruneU u) e)⟩)

private theorem runTreeQRes_append (PFull : Prefix) (k : Nat) (P₁ P₂ : Prefix)
    (cur : QAssign) (t : TreeQResDeriv) (e : QAssign) :
    let r₁ := runTreeQRes PFull k P₁ cur t e
    let r₂ := runTreeQRes PFull (k + P₁.length) P₂ r₁.1 r₁.2.1 e
    runTreeQRes PFull k (P₁ ++ P₂) cur t e = (r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2) := by
  induction P₁ generalizing k cur t with
  | nil => simp [runTreeQRes]
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      have hlen : k + 1 + rest.length = k + ((q, v) :: rest).length := by simp; omega
      cases q with
      | exist =>
          dsimp only [List.cons_append, runTreeQRes]
          have h := ih (k + 1) (updateAssign cur v (e v)) t
          simpa only [hlen] using h
      | univ =>
          dsimp only [List.cons_append, runTreeQRes]
          have h := ih (k + 1) (updateAssign cur v (treeQResStep PFull k v cur t).1)
            (treeQResStep PFull k v cur t).2
          dsimp only at h
          rw [hlen] at h
          rw [h]

private theorem runTreeQRes_congr_exist (PFull : Prefix) (k : Nat) (P : Prefix)
    (cur : QAssign) (t : TreeQResDeriv) {e₁ e₂ : QAssign}
    (hag : ∀ x, (.exist, x) ∈ P → e₁ x = e₂ x) :
    runTreeQRes PFull k P cur t e₁ = runTreeQRes PFull k P cur t e₂ := by
  induction P generalizing k cur t with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      cases q with
      | exist =>
          dsimp only [runTreeQRes]
          rw [hag v List.mem_cons_self]
          exact ih (k + 1) _ _ fun x hx => hag x (List.mem_cons_of_mem _ hx)
      | univ =>
          dsimp only [runTreeQRes]
          rw [ih (k + 1) _ _ fun x hx => hag x (List.mem_cons_of_mem _ hx)]

private theorem runTreeQRes_preserves_other (PFull : Prefix) (k : Nat) (P : Prefix)
    (cur : QAssign) (t : TreeQResDeriv) (e : QAssign) {v : Nat} (hv : v ∉ prefixVars P) :
    (runTreeQRes PFull k P cur t e).1 v = cur v := by
  induction P generalizing k cur t with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      have hvw : v ≠ w := fun h => hv (h ▸ List.mem_cons_self)
      have hrest : v ∉ prefixVars rest := fun h => hv (List.mem_cons_of_mem _ h)
      cases q with
      | exist =>
          dsimp only [runTreeQRes]
          rw [ih (k + 1) _ _ hrest, updateAssign_ne cur hvw]
      | univ =>
          dsimp only [runTreeQRes]
          rw [ih (k + 1) _ _ hrest, updateAssign_ne cur hvw]

private theorem find?_postorderUnivReds_qres_minimal {u : Nat}
    {pred : QClause × TreeQResDeriv → Bool} :
    ∀ {t : TreeQResDeriv} {c : QClause} {ch : TreeQResDeriv},
      (t.postorderUnivReds u).find? pred = some (c, ch) →
      ∀ q ∈ ch.postorderUnivReds u, pred q = false
  | .trueLeaf _, _, _, h | .axiomClause _, _, _, h => by cases h
  | .resolve _ l r _, _, _, h => by
      dsimp only [TreeQResDeriv.postorderUnivReds] at h
      rw [List.find?_append] at h
      cases hl : (l.postorderUnivReds u).find? pred with
      | some p => rw [hl] at h; cases h; exact find?_postorderUnivReds_qres_minimal hl
      | none => rw [hl] at h; exact find?_postorderUnivReds_qres_minimal h
  | .univRed v ch₀ c₀, _, _, h => by
      dsimp only [TreeQResDeriv.postorderUnivReds] at h
      rw [List.find?_append] at h
      cases hc : (ch₀.postorderUnivReds u).find? pred with
      | some p => rw [hc] at h; cases h; exact find?_postorderUnivReds_qres_minimal hc
      | none =>
          rw [hc] at h
          by_cases hvu : v = u
          · simp only [hvu, ↓reduceIte, List.find?] at h
            cases hp : pred (c₀, ch₀) with
            | false => rw [hp] at h; cases h
            | true =>
                rw [hp] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                intro q hq
                have hn := List.find?_eq_none.mp hc q hq
                cases hq' : pred q with
                | false => rfl
                | true => rw [hq'] at hn; exact False.elim (hn rfl)
          · simp [hvu] at h

/-- Internal pruned-tree semantic invariant for `TreeQResDeriv` at quantifier level `k`. -/
def QResPrunedValid (Φ : PCNF) (k : Nat) (cur : QAssign) : TreeQResDeriv → Prop
  | .trueLeaf c =>
      isNonTaut c = true ∧ (∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix) ∧
      evalPrefixClause Φ.qprefix k c cur = true
  | .axiomClause c => c ∈ Φ.matrix ∧ isNonTaut c = true
  | .resolve piv l r c =>
      QResPrunedValid Φ k cur l ∧ QResPrunedValid Φ k cur r ∧
      isNonTaut c = true ∧
      (∀ l' ∈ l.clause, l' = ⟨piv, true⟩ ∨ l' ∈ c) ∧
      (∀ l' ∈ r.clause, l' = ⟨piv, false⟩ ∨ l' ∈ c) ∧
      (∀ l' ∈ c, (l' ∈ l.clause ∧ l' ≠ ⟨piv, true⟩) ∨ (l' ∈ r.clause ∧ l' ≠ ⟨piv, false⟩))
  | .univRed u ch c =>
      QResPrunedValid Φ k cur ch ∧
      quantOf Φ.qprefix u = some .univ ∧
      k ≤ levelOf Φ.qprefix u ∧
      isNonTaut c = true ∧
      (∀ l ∈ ch.clause, quantOf Φ.qprefix l.var = some .exist →
        levelOf Φ.qprefix l.var < levelOf Φ.qprefix u) ∧
      (∀ l ∈ ch.clause, l.var = u ∨ l ∈ c) ∧
      (∀ l ∈ c, l ∈ ch.clause ∧ l.var ≠ u)

private theorem qresPrunedValid_of_isValid {allowUniv : Bool} {Φ : PCNF} {cur : QAssign} :
    ∀ {t : TreeQResDeriv}, t.isValid allowUniv Φ = true → QResPrunedValid Φ 0 cur t
  | .trueLeaf _, hv => by cases hv
  | .axiomClause c, hv => by
      simp only [TreeQResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv
  | .resolve piv l r c, hv => by
      simp only [TreeQResDeriv.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hr⟩, _⟩, _⟩, _⟩, hsL⟩, hsR⟩, hsub⟩, hnt⟩ := hv
      exact ⟨qresPrunedValid_of_isValid hl, qresPrunedValid_of_isValid hr, hnt, hsL, hsR, hsub⟩
  | .univRed u ch c, hv => by
      simp only [TreeQResDeriv.isValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨hch, hqu⟩, hlev⟩, hsub1⟩, hsub2⟩, hnt⟩ := hv
      refine ⟨qresPrunedValid_of_isValid hch, hqu, Nat.zero_le _, hnt, fun l hl hqe => ?_, hsub1, hsub2⟩
      rcases hlev l hl with hne | hlt
      · rw [hqe] at hne; cases hne
      · exact hlt

private theorem qresPrunedValid_clause_props {Φ : PCNF} {k : Nat} {cur : QAssign} :
    ∀ {t : TreeQResDeriv}, QResPrunedValid Φ k cur t →
      isNonTaut t.clause = true ∧ ∀ l ∈ t.clause, l.var ∈ prefixVars Φ.qprefix
  | .trueLeaf _, ⟨hnt, hwf, _⟩ => ⟨hnt, hwf⟩
  | .axiomClause c, ⟨hmem, hnt⟩ => ⟨hnt, Φ.wf_matrix c hmem⟩
  | .resolve _ l r _, ⟨hl, hr, hnt, _, _, hsub⟩ => by
      refine ⟨hnt, fun x hx => ?_⟩
      rcases hsub x hx with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (qresPrunedValid_clause_props hl).2 x h1
      · exact (qresPrunedValid_clause_props hr).2 x h2
  | .univRed _ ch _, ⟨hch, _, _, hnt, _, _, hsub⟩ =>
      ⟨hnt, fun x hx => (qresPrunedValid_clause_props hch).2 x (hsub x hx).1⟩

private theorem evalPrefixClause_step_update {P : Prefix} {k w : Nat} {b : Bool} {cur : QAssign}
    (hw_ge : k ≤ levelOf P w) {c : QClause} (ht : evalPrefixClause P k c cur = true) :
    evalPrefixClause P (k + 1) c (updateAssign cur w b) = true := by
  simp only [evalPrefixClause, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  obtain ⟨l, hl, hlt, hev⟩ := ht
  have hne : l.var ≠ w := by intro h; subst h; omega
  refine ⟨l, hl, by omega, ?_⟩
  simp only [QLit.eval, updateAssign_ne cur hne b]
  exact hev

private theorem qresPrunedValid_step_update {Φ : PCNF} {k w : Nat} {b : Bool} {cur : QAssign}
    (hw_ge : k ≤ levelOf Φ.qprefix w)
    {t : TreeQResDeriv} (ht : QResPrunedValid Φ k cur t)
    (hno_k : ∀ v, quantOf Φ.qprefix v = some .univ → levelOf Φ.qprefix v = k →
      t.postorderUnivReds v = []) :
    QResPrunedValid Φ (k + 1) (updateAssign cur w b) t := by
  induction t with
  | trueLeaf c =>
      exact ⟨ht.1, ht.2.1, evalPrefixClause_step_update hw_ge ht.2.2⟩
  | axiomClause _ => exact ht
  | resolve piv l r c ihl ihr =>
      obtain ⟨hl, hr, hnt, hsL, hsR, hsub⟩ := ht
      refine ⟨ihl hl fun v hqv hlv => ?_, ihr hr fun v hqv hlv => ?_, hnt, hsL, hsR, hsub⟩
      · exact (List.append_eq_nil_iff.mp (hno_k v hqv hlv)).1
      · exact (List.append_eq_nil_iff.mp (hno_k v hqv hlv)).2
  | univRed v ch c ih =>
      obtain ⟨hch, hqv, hlev, hnt, hlt, hsub1, hsub2⟩ := ht
      have hne_k : levelOf Φ.qprefix v ≠ k := by
        intro heq
        have h := hno_k v hqv heq
        simp only [TreeQResDeriv.postorderUnivReds, ↓reduceIte] at h
        cases (List.append_eq_nil_iff.mp h).2
      refine ⟨ih hch fun v' hqv' hlv' => ?_, hqv, by omega, hnt, hlt, hsub1, hsub2⟩
      exact (List.append_eq_nil_iff.mp (hno_k v' hqv' hlv')).1

private theorem qresPrunedValid_pruneU {Φ : PCNF} {k : Nat} {cur : QAssign} {u : Nat} :
    ∀ {t : TreeQResDeriv}, QResPrunedValid Φ k cur t →
      (∀ p ∈ t.postorderUnivReds u, evalPrefixClause Φ.qprefix k p.1 cur = true) →
      QResPrunedValid Φ k cur (t.pruneU u) ∧ (t.pruneU u).postorderUnivReds u = []
  | .trueLeaf _, ht, _ => ⟨ht, rfl⟩
  | .axiomClause _, ht, _ => ⟨ht, rfl⟩
  | .resolve piv l r c, ⟨hl, hr, hnt, hsL, hsR, hsub⟩, htrue => by
      obtain ⟨hl', hnl⟩ := qresPrunedValid_pruneU hl fun p hp =>
        htrue p (List.mem_append_left _ hp)
      obtain ⟨hr', hnr⟩ := qresPrunedValid_pruneU hr fun p hp =>
        htrue p (List.mem_append_right _ hp)
      refine ⟨⟨hl', hr', hnt, by rw [TreeQResDeriv.clause_pruneU]; exact hsL,
        by rw [TreeQResDeriv.clause_pruneU]; exact hsR,
        by rw [TreeQResDeriv.clause_pruneU, TreeQResDeriv.clause_pruneU]; exact hsub⟩, ?_⟩
      simp [TreeQResDeriv.pruneU, TreeQResDeriv.postorderUnivReds, hnl, hnr]
  | .univRed v ch c, ⟨hch, hqv, hlev, hnt, hlt, hsub1, hsub2⟩, htrue => by
      dsimp only [TreeQResDeriv.pruneU]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        have hev := htrue (c, ch) (by simp [TreeQResDeriv.postorderUnivReds])
        have hwf : ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix :=
          fun l hl => (qresPrunedValid_clause_props hch).2 l (hsub2 l hl).1
        exact ⟨⟨hnt, hwf, hev⟩, rfl⟩
      · simp only [hvu, ↓reduceIte]
        obtain ⟨hch', hnch⟩ := qresPrunedValid_pruneU hch fun p hp =>
          htrue p (List.mem_append_left _ hp)
        refine ⟨⟨hch', hqv, hlev, hnt, by rw [TreeQResDeriv.clause_pruneU]; exact hlt,
          by rw [TreeQResDeriv.clause_pruneU]; exact hsub1,
          by rw [TreeQResDeriv.clause_pruneU]; exact hsub2⟩, ?_⟩
        simp [TreeQResDeriv.postorderUnivReds, hvu, hnch]

private theorem qresPrunedValid_mem_postorder {Φ : PCNF} {k : Nat} {cur : QAssign} {u : Nat} :
    ∀ {t : TreeQResDeriv}, QResPrunedValid Φ k cur t →
      ∀ {c : QClause} {ch : TreeQResDeriv}, (c, ch) ∈ t.postorderUnivReds u →
        QResPrunedValid Φ k cur ch ∧
        (∀ l ∈ ch.clause, quantOf Φ.qprefix l.var = some .exist →
          levelOf Φ.qprefix l.var < levelOf Φ.qprefix u) ∧
        (∀ l ∈ ch.clause, l.var = u ∨ l ∈ c)
  | .trueLeaf _, _, _, _, h | .axiomClause _, _, _, _, h => by cases h
  | .resolve _ l r _, ⟨hl, hr, _, _, _, _⟩, _, _, hmem => by
      rcases List.mem_append.mp hmem with h1 | h2
      · exact qresPrunedValid_mem_postorder hl h1
      · exact qresPrunedValid_mem_postorder hr h2
  | .univRed v ch₀ c₀, ⟨hch₀, _, _, _, hlt₀, hsub1₀, _⟩, _, _, hmem => by
      rcases List.mem_append.mp hmem with h1 | h2
      · exact qresPrunedValid_mem_postorder hch₀ h1
      · by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl⟩
          exact ⟨hch₀, hlt₀, hsub1₀⟩
        · simp [hvu] at h2

private theorem qresPrunedValid_end_sound {Φ : PCNF} {cur : QAssign}
    (hmat : evalMatrix Φ.matrix cur = true) :
    ∀ {t : TreeQResDeriv}, QResPrunedValid Φ Φ.qprefix.length cur t →
      QClause.eval t.clause cur = true
  | .trueLeaf c, ⟨_, _, hev⟩ => by
      simp only [evalPrefixClause, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hev
      obtain ⟨l, hl, _, hlev⟩ := hev
      exact (QClause.eval_eq_true_iff c cur).mpr ⟨l, hl, hlev⟩
  | .axiomClause c, ⟨hmem, _⟩ => (evalMatrix_eq_true_iff Φ.matrix cur).mp hmat c hmem
  | .resolve piv l r c, ⟨hl, hr, _, hsL, hsR, _⟩ => by
      have hle := qresPrunedValid_end_sound hmat hl
      have hre := qresPrunedValid_end_sound hmat hr
      obtain ⟨x, hxL, hxev⟩ := (QClause.eval_eq_true_iff l.clause cur).mp hle
      obtain ⟨y, hyR, hyev⟩ := (QClause.eval_eq_true_iff r.clause cur).mp hre
      rcases hsL x hxL with rfl | hxC
      · rcases hsR y hyR with rfl | hyC
        · dsimp only [QLit.eval] at hxev hyev
          cases h : cur piv <;> simp [h] at hxev hyev
        · exact (QClause.eval_eq_true_iff c cur).mpr ⟨y, hyC, hyev⟩
      · exact (QClause.eval_eq_true_iff c cur).mpr ⟨x, hxC, hxev⟩
  | .univRed u _ _, ⟨_, hqu, hlev, _, _, _, _⟩ => by
      have hlt := levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hqu)
      omega

private theorem prefix_split_at_var_qres {P : Prefix} {q : Quant} {u : Nat}
    (hq : quantOf P u = some q) :
    P = prefixBeforeVar u P ++ (q, u) :: prefixAfterVar u P ∧
    u ∉ prefixVars (prefixBeforeVar u P) ∧
    (prefixBeforeVar u P).length = levelOf P u := by
  induction P with
  | nil => cases hq
  | cons hd rest ih =>
      rcases hd with ⟨q', v⟩
      dsimp only [quantOf] at hq
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, Option.some.injEq] at hq
        subst hq
        refine ⟨by simp [prefixBeforeVar, prefixAfterVar], by simp [prefixBeforeVar, prefixVars], ?_⟩
        simp [prefixBeforeVar, levelOf]
      · simp only [huv, ↓reduceIte] at hq
        obtain ⟨hsplit, hnin, hlen⟩ := ih hq
        have hvne : v ≠ u := Ne.symm huv
        refine ⟨?_, ?_, ?_⟩
        · simp only [prefixBeforeVar, prefixAfterVar, hvne, ↓reduceIte, List.cons_append]
          exact congrArg ((q', v) :: ·) hsplit
        · simp only [prefixBeforeVar, hvne, ↓reduceIte, prefixVars, List.map_cons, List.mem_cons,
            not_or]
          exact ⟨huv, hnin⟩
        · simp only [prefixBeforeVar, hvne, ↓reduceIte, List.length_cons, levelOf, huv]
          omega

private theorem prefix_before_mem_lt_qres {P₁ P₂ : Prefix} (hnd : (prefixVars (P₁ ++ P₂)).Nodup)
    {q : Quant} {v : Nat} (hv : (q, v) ∈ P₁) :
    quantOf (P₁ ++ P₂) v = some q ∧ levelOf (P₁ ++ P₂) v < P₁.length := by
  induction P₁ with
  | nil => cases hv
  | cons hd rest ih =>
      rcases hd with ⟨q', w⟩
      simp only [List.cons_append, prefixVars, List.map_cons] at hnd ⊢
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hv with heq | hmem
      · cases heq
        exact ⟨by simp [quantOf], by simp [levelOf]⟩
      · have hvw : v ≠ w := by
          intro h; subst h
          exact hw_nin (by
            simp only [List.map_append]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨(q, v), hmem, rfl⟩))
        obtain ⟨hq', hlt⟩ := ih hrest_nd hmem
        refine ⟨by simp [quantOf, hvw, hq'], ?_⟩
        simp only [levelOf, hvw, ↓reduceIte, List.length_cons]
        omega

/-- Causal universal winning strategy extracted from a `TreeQResDeriv` (`Tree-Q-Res` or
`Tree-QU-Res`) via post-order pruned-subtree traversal with literal-inheriting fallback. -/
def extractTreeQResStrategy {Φ : PCNF} (root : TreeQResDeriv) : UnivStrategy Φ where
  resp u e :=
    let preP := prefixBeforeVar u Φ.qprefix
    let pre := runTreeQRes Φ.qprefix 0 preP (fun _ => false) root e
    (treeQResStep Φ.qprefix preP.length u pre.1 pre.2.1).1
  respects_prefix u hu a₁ a₂ hag := by
    obtain ⟨hsplit, _, hlen⟩ := prefix_split_at_var_qres hu
    have hcongr : runTreeQRes Φ.qprefix 0 (prefixBeforeVar u Φ.qprefix) (fun _ => false) root a₁ =
        runTreeQRes Φ.qprefix 0 (prefixBeforeVar u Φ.qprefix) (fun _ => false) root a₂ := by
      refine runTreeQRes_congr_exist Φ.qprefix 0 _ _ _ fun x hx => ?_
      have hnd := hsplit ▸ Φ.wf_prefix
      obtain ⟨hqx, hlt⟩ := prefix_before_mem_lt_qres hnd hx
      rw [← hsplit] at hqx hlt
      exact hag x hqx (hlen ▸ hlt)
    dsimp only
    rw [hcongr]

private theorem extractTreeQResStrategy_matches_run {Φ : PCNF} (root : TreeQResDeriv) (e : QAssign) :
    ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ →
      let r₁ := runTreeQRes Φ.qprefix 0 P₁ (fun _ => false) root e
      let r₂ := runTreeQRes Φ.qprefix P₁.length P₂ r₁.1 r₁.2.1 e
      (∀ v ∈ prefixVars P₂, r₂.1 v = (extractTreeQResStrategy (Φ := Φ) root).playAssign e v) ∧
      r₂.2.2 = strategyBlockResponse (extractTreeQResStrategy (Φ := Φ) root) (univVars P₂) e := by
  intro P₁ P₂
  induction P₂ generalizing P₁ with
  | nil => intro _; exact ⟨fun _ h => (by cases h), rfl⟩
  | cons hd rest ih =>
      intro hsplit
      rcases hd with ⟨q, w⟩
      have hnd : (prefixVars (P₁ ++ (q, w) :: rest)).Nodup := hsplit ▸ Φ.wf_prefix
      have hsplit' : Φ.qprefix = (P₁ ++ [(q, w)]) ++ rest := by simp [hsplit]
      have hqw : quantOf Φ.qprefix w = some q := by
        have := (prefix_before_mem_lt_qres (hsplit' ▸ Φ.wf_prefix)
          (List.mem_append_right _ List.mem_cons_self)).1
        rwa [← hsplit'] at this
      have hw_nin_P₁ : w ∉ prefixVars P₁ := by
        rw [prefixVars, List.map_append, List.map_cons] at hnd
        intro hm; exact (List.nodup_append.mp hnd).2.2 w hm w List.mem_cons_self rfl
      have hw_nin_rest : w ∉ prefixVars rest := by
        rw [prefixVars, List.map_append, List.map_cons] at hnd
        exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hih := ih (P₁ ++ [(q, w)]) hsplit'
      have happ := runTreeQRes_append Φ.qprefix 0 P₁ [(q, w)] (fun _ => false) root e
      have hlen' : (P₁ ++ [(q, w)]).length = P₁.length + 1 := by simp
      have h0len : 0 + P₁.length = P₁.length := Nat.zero_add _
      rw [h0len] at happ
      cases q with
      | exist =>
          dsimp only [runTreeQRes, List.append_nil] at happ hih ⊢
          rw [happ, hlen'] at hih
          refine ⟨fun v hv => ?_, hih.2⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · rw [runTreeQRes_preserves_other _ _ rest _ _ e hw_nin_rest, updateAssign_self]
            simp [UnivStrategy.playAssign, hqw]
          · exact hih.1 v hv'
      | univ =>
          have hpre_eq : prefixBeforeVar w Φ.qprefix = P₁ := by
            have haux : ∀ (A B : Prefix), w ∉ prefixVars A →
                prefixBeforeVar w (A ++ (Quant.univ, w) :: B) = A := by
              intro A B hnin; induction A with
              | nil => simp [prefixBeforeVar]
              | cons p ps iha =>
                  rcases p with ⟨qp, vp⟩
                  have hne : vp ≠ w := fun h => hnin (h ▸ List.mem_cons_self)
                  simp [prefixBeforeVar, hne, iha (fun h => hnin (List.mem_cons_of_mem _ h))]
            rw [hsplit]; exact haux P₁ rest hw_nin_P₁
          dsimp only [runTreeQRes, List.append_nil] at happ hih ⊢
          rw [happ, hlen'] at hih
          have hresp_w : (extractTreeQResStrategy (Φ := Φ) root).resp w e =
              (treeQResStep Φ.qprefix P₁.length w
                (runTreeQRes Φ.qprefix 0 P₁ (fun _ => false) root e).1
                (runTreeQRes Φ.qprefix 0 P₁ (fun _ => false) root e).2.1).1 := by
            dsimp only [extractTreeQResStrategy]
            rw [hpre_eq]
          refine ⟨fun v hv => ?_, ?_⟩
          · rcases List.mem_cons.mp hv with rfl | hv'
            · rw [runTreeQRes_preserves_other _ _ rest _ _ e hw_nin_rest, updateAssign_self]
              simp [UnivStrategy.playAssign, hqw, hresp_w]
            · exact hih.1 v hv'
          · have huv : univVars ((Quant.univ, w) :: rest) = w :: univVars rest := by
              simp [univVars]
            rw [huv]
            simp only [strategyBlockResponse, List.map_cons, hresp_w]
            exact congrArg (_ :: ·) hih.2

private theorem runTreeQRes_maintains_inv {Φ : PCNF} (e : QAssign) :
    ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ →
      ∀ (cur : QAssign) (t : TreeQResDeriv),
        QResPrunedValid Φ P₁.length cur t →
        evalPrefixClause Φ.qprefix P₁.length t.clause cur = false →
        (∀ l ∈ t.clause, quantOf Φ.qprefix l.var = some .exist →
          levelOf Φ.qprefix l.var < P₁.length) →
        let res := runTreeQRes Φ.qprefix P₁.length P₂ cur t e
        QResPrunedValid Φ Φ.qprefix.length res.1 res.2.1 ∧
        evalPrefixClause Φ.qprefix Φ.qprefix.length res.2.1.clause res.1 = false := by
  intro P₁ P₂
  induction P₂ generalizing P₁ with
  | nil =>
      intro hsplit cur t hval hfal _
      rw [List.append_nil] at hsplit
      have hlen : Φ.qprefix.length = P₁.length := congrArg List.length hsplit
      dsimp only [runTreeQRes]
      rw [hlen]; exact ⟨hval, hfal⟩
  | cons hd rest ih =>
      intro hsplit cur t hval hfal hexist
      rcases hd with ⟨q, w⟩
      have hsplit' : Φ.qprefix = (P₁ ++ [(q, w)]) ++ rest := by simp [hsplit]
      have hnd : (prefixVars (P₁ ++ (q, w) :: rest)).Nodup := hsplit ▸ Φ.wf_prefix
      have hw_nin : w ∉ prefixVars P₁ := by
        rw [prefixVars, List.map_append, List.map_cons] at hnd
        intro hm; exact (List.nodup_append.mp hnd).2.2 w hm w List.mem_cons_self rfl
      have hw_lev : levelOf Φ.qprefix w = P₁.length := by
        rw [hsplit, levelOf_append_right hw_nin]; simp [levelOf]
      have hw_q : quantOf Φ.qprefix w = some q := by
        have := (prefix_before_mem_lt_qres (hsplit' ▸ Φ.wf_prefix)
          (List.mem_append_right _ List.mem_cons_self)).1
        rwa [← hsplit'] at this
      have hlen' : (P₁ ++ [(q, w)]).length = P₁.length + 1 := by simp
      have hstep_fal : ∀ (c : QClause) (b : Bool),
          isNonTaut c = true →
          (∀ l ∈ c, l.var = w → l.eval (updateAssign cur w b) = false) →
          (∀ l ∈ c, l.var ≠ w → levelOf Φ.qprefix l.var < P₁.length → l.eval cur = false) →
          evalPrefixClause Φ.qprefix (P₁.length + 1) c (updateAssign cur w b) = false := by
        intro c b _ hfw hfo
        cases hev : evalPrefixClause Φ.qprefix (P₁.length + 1) c (updateAssign cur w b) with
        | false => rfl
        | true =>
            exfalso
            simp only [evalPrefixClause, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hev
            obtain ⟨l, hl, hlt, hlev⟩ := hev
            by_cases hlw : l.var = w
            · rw [hfw l hl hlw] at hlev; cases hlev
            · have hlev_ne : levelOf Φ.qprefix l.var ≠ P₁.length := by
                intro heq
                have hm_l : l.var ∈ prefixVars Φ.qprefix :=
                  levelOf_lt_length_iff_mem_vars.mp (by
                    have : P₁.length < Φ.qprefix.length := by rw [hsplit]; simp
                    omega)
                exact hlw (levelOf_inj_of_nodup Φ.wf_prefix hm_l
                  (mem_vars_of_quantOf_eq_some hw_q) (heq.trans hw_lev.symm))
              have hlt' : levelOf Φ.qprefix l.var < P₁.length := by omega
              have hfo' := hfo l hl hlw hlt'
              dsimp only [QLit.eval] at hlev hfo'
              rw [updateAssign_ne cur hlw b] at hlev
              rw [hfo'] at hlev; cases hlev
      cases q with
      | exist =>
          dsimp only [runTreeQRes]
          have hval' : QResPrunedValid Φ (P₁ ++ [(Quant.exist, w)]).length
              (updateAssign cur w (e w)) t := by
            rw [hlen']
            refine qresPrunedValid_step_update (hw_lev ▸ Nat.le_refl _) hval fun v hqv hlv => ?_
            have hvw : v = w := levelOf_inj_of_nodup Φ.wf_prefix
              (mem_vars_of_quantOf_eq_some hqv) (mem_vars_of_quantOf_eq_some hw_q)
              (hlv.trans hw_lev.symm)
            rw [hvw, hw_q] at hqv; cases hqv
          have hfal' : evalPrefixClause Φ.qprefix (P₁ ++ [(Quant.exist, w)]).length
              t.clause (updateAssign cur w (e w)) = false := by
            rw [hlen']
            refine hstep_fal t.clause (e w) (qresPrunedValid_clause_props hval).1
              (fun l hl hlw => False.elim (by
                have := hexist l hl (hlw ▸ hw_q)
                rw [hlw, hw_lev] at this; omega))
              (fun l hl _ hlt => by
                cases hev : l.eval cur with
                | false => rfl
                | true =>
                    exfalso
                    have htrue : evalPrefixClause Φ.qprefix P₁.length t.clause cur = true :=
                      List.any_eq_true.mpr ⟨l, hl, by simp [hlt, hev]⟩
                    rw [hfal] at htrue; cases htrue)
          have hres := ih (P₁ ++ [(Quant.exist, w)]) hsplit' _ _ hval' hfal'
            (fun l hl hqe => by rw [hlen']; exact Nat.lt_succ_of_lt (hexist l hl hqe))
          simpa only [hlen'] using hres
      | univ =>
          dsimp only [runTreeQRes, treeQResStep]
          have hbit_fal : ∀ (c : QClause), isNonTaut c = true →
              ∀ l ∈ c, l.var = w →
                l.eval (updateAssign cur w (falsifyUnivLitBit w c)) = false := by
            intro c hnt l hl hlw
            rcases l with ⟨lv, ls⟩
            dsimp only at hlw; subst hlw
            dsimp only [QLit.eval, falsifyUnivLitBit]
            rw [updateAssign_self]
            cases ls with
            | true => simp [hl]
            | false =>
                by_cases hpos : ({ var := lv, sign := true } : QLit) ∈ c
                · exact False.elim (nonTaut_no_complementary hnt hpos hl)
                · simp [hpos]
          cases hf : (t.postorderUnivReds w).find? (fun p =>
              !evalPrefixClause Φ.qprefix P₁.length p.1 cur) with
          | none =>
              have hall_true : ∀ p ∈ t.postorderUnivReds w,
                  evalPrefixClause Φ.qprefix P₁.length p.1 cur = true := by
                intro p hp
                have hn := List.find?_eq_none.mp hf p hp
                cases hev : evalPrefixClause Φ.qprefix P₁.length p.1 cur with
                | true => rfl
                | false => rw [hev] at hn; exact False.elim (hn rfl)
              obtain ⟨hpr_val, hpr_no⟩ := qresPrunedValid_pruneU hval hall_true
              have hval' : QResPrunedValid Φ (P₁ ++ [(Quant.univ, w)]).length
                  (updateAssign cur w (falsifyUnivLitBit w t.clause)) (t.pruneU w) := by
                rw [hlen']
                refine qresPrunedValid_step_update (hw_lev ▸ Nat.le_refl _) hpr_val
                  fun v hqv hlv => ?_
                have hvw : v = w := levelOf_inj_of_nodup Φ.wf_prefix
                  (mem_vars_of_quantOf_eq_some hqv) (mem_vars_of_quantOf_eq_some hw_q)
                  (hlv.trans hw_lev.symm)
                subst hvw; exact hpr_no
              have hfal' : evalPrefixClause Φ.qprefix (P₁ ++ [(Quant.univ, w)]).length
                  (t.pruneU w).clause (updateAssign cur w (falsifyUnivLitBit w t.clause)) = false := by
                rw [TreeQResDeriv.clause_pruneU, hlen']
                have hnt := (qresPrunedValid_clause_props hval).1
                refine hstep_fal t.clause (falsifyUnivLitBit w t.clause) hnt
                  (hbit_fal t.clause hnt) (fun l hl _ hlt => by
                    cases hev : l.eval cur with
                    | false => rfl
                    | true =>
                        exfalso
                        have htrue : evalPrefixClause Φ.qprefix P₁.length t.clause cur = true :=
                          List.any_eq_true.mpr ⟨l, hl, by simp [hlt, hev]⟩
                        rw [hfal] at htrue; cases htrue)
              have hres := ih (P₁ ++ [(Quant.univ, w)]) hsplit' _ _ hval' hfal'
                (fun l hl hqe => by
                  rw [TreeQResDeriv.clause_pruneU] at hl
                  rw [hlen']; exact Nat.lt_succ_of_lt (hexist l hl hqe))
              simpa only [hlen'] using hres
          | some p =>
              rcases p with ⟨c, ch⟩
              have hp_mem := List.mem_of_find?_eq_some hf
              have hp_fal : evalPrefixClause Φ.qprefix P₁.length c cur = false := by
                have hs := List.find?_some (p := fun p : QClause × TreeQResDeriv =>
                  !evalPrefixClause Φ.qprefix P₁.length p.1 cur) hf
                simpa only [Bool.not_eq_true'] using hs
              obtain ⟨hch_val, hch_ex, hch_sub⟩ := qresPrunedValid_mem_postorder hval hp_mem
              have hch_true : ∀ q ∈ ch.postorderUnivReds w,
                  evalPrefixClause Φ.qprefix P₁.length q.1 cur = true := by
                intro q hq
                have hmin := find?_postorderUnivReds_qres_minimal hf q hq
                simpa only [Bool.not_eq_false'] using hmin
              obtain ⟨hpr_val, hpr_no⟩ := qresPrunedValid_pruneU hch_val hch_true
              have hval' : QResPrunedValid Φ (P₁ ++ [(Quant.univ, w)]).length
                  (updateAssign cur w (falsifyUnivLitBit w ch.clause)) (ch.pruneU w) := by
                rw [hlen']
                refine qresPrunedValid_step_update (hw_lev ▸ Nat.le_refl _) hpr_val
                  fun v hqv hlv => ?_
                have hvw : v = w := levelOf_inj_of_nodup Φ.wf_prefix
                  (mem_vars_of_quantOf_eq_some hqv) (mem_vars_of_quantOf_eq_some hw_q)
                  (hlv.trans hw_lev.symm)
                subst hvw; exact hpr_no
              have hfal' : evalPrefixClause Φ.qprefix (P₁ ++ [(Quant.univ, w)]).length
                  (ch.pruneU w).clause (updateAssign cur w (falsifyUnivLitBit w ch.clause)) = false := by
                rw [TreeQResDeriv.clause_pruneU, hlen']
                have hnt := (qresPrunedValid_clause_props hch_val).1
                refine hstep_fal ch.clause (falsifyUnivLitBit w ch.clause) hnt
                  (hbit_fal ch.clause hnt) (fun l hl hne hlt => by
                    have hlC : l ∈ c := (hch_sub l hl).resolve_left hne
                    cases hev : l.eval cur with
                    | false => rfl
                    | true =>
                        exfalso
                        have htrue : evalPrefixClause Φ.qprefix P₁.length c cur = true :=
                          List.any_eq_true.mpr ⟨l, hlC, by simp [hlt, hev]⟩
                        rw [hp_fal] at htrue; cases htrue)
              have hres := ih (P₁ ++ [(Quant.univ, w)]) hsplit' _ _ hval' hfal'
                (fun l hl hqe => by
                  rw [TreeQResDeriv.clause_pruneU] at hl
                  rw [hlen', ← hw_lev]; exact Nat.lt_succ_of_lt (hch_ex l hl hqe))
              simpa only [hlen'] using hres

private theorem treeQResDeriv_size_ge_qbfTotalCost {allowUniv : Bool} {Φ : PCNF}
    (root : TreeQResDeriv) (hval : root.isValid allowUniv Φ = true) (hnil : root.clause = []) :
    (extractTreeQResStrategy (Φ := Φ) root).falsifies ∧
    evalPCNF Φ = false ∧
    qbfCost Φ ≤ root.size ∧
    qbfTotalCost Φ ≤ root.univRedCount + 1 ∧
    qbfTotalCost Φ ≤ root.size := by
  let S := extractTreeQResStrategy (Φ := Φ) root
  have hS_win : S.falsifies := by
    intro e
    have hmatch := extractTreeQResStrategy_matches_run root e [] Φ.qprefix rfl
    have hinv := runTreeQRes_maintains_inv e [] Φ.qprefix rfl (fun _ => false) root
      (qresPrunedValid_of_isValid hval)
      (by rw [hnil]; rfl)
      (by rw [hnil]; intro _ h; cases h)
    dsimp only [runTreeQRes, List.length_nil] at hmatch hinv
    cases hmat : evalMatrix Φ.matrix (S.playAssign e) with
    | false => rfl
    | true =>
        exfalso
        have hmat_run : evalMatrix Φ.matrix
            (runTreeQRes Φ.qprefix 0 Φ.qprefix (fun _ => false) root e).1 = true := by
          rw [← hmat]
          apply evalMatrix_congr
          intro c hc l hl
          exact hmatch.1 l.var (Φ.wf_matrix c hc l hl)
        have hsound := qresPrunedValid_end_sound hmat_run hinv.1
        obtain ⟨l, hl, hlev⟩ := (QClause.eval_eq_true_iff _ _).mp hsound
        have hlt := levelOf_lt_length_iff_mem_vars.mpr ((qresPrunedValid_clause_props hinv.1).2 l hl)
        have htrue : evalPrefixClause Φ.qprefix Φ.qprefix.length
            (runTreeQRes Φ.qprefix 0 Φ.qprefix (fun _ => false) root e).2.1.clause
            (runTreeQRes Φ.qprefix 0 Φ.qprefix (fun _ => false) root e).1 = true :=
          List.any_eq_true.mpr ⟨l, hl, by simp [hlt, hlev]⟩
        rw [hinv.2] at htrue; cases htrue
  have hfal : evalPCNF Φ = false := (evalPCNF_eq_false_iff_exists_strategy Φ).mpr ⟨S, hS_win⟩
  have hcov : ∀ e : QAssign,
      strategyBlockResponse S (univVars Φ.qprefix) e ∈ qresRespCover Φ.qprefix root := by
    intro e
    have hmatch := extractTreeQResStrategy_matches_run root e [] Φ.qprefix rfl
    dsimp only [runTreeQRes] at hmatch
    rw [← hmatch.2]
    exact runTreeQRes_mem_cover Φ.qprefix 0 Φ.qprefix (fun _ => false) root e
  have hcap := qbfTotalCost_le_of_winning_total_capacity hS_win
    (qresRespCover_length_le Φ.qprefix root) hcov
  have hsz := root.univRedCount_succ_le_size
  exact ⟨hS_win, hfal, Nat.le_trans hcap.1 hsz, hcap.2, Nat.le_trans hcap.2 hsz⟩

/-- **SB '22 Theorem 27 — Treelike `Q-Res` Strategy-Size Lower Bound (Inline, Choice-Free):**
Every `π : TreeQResProof Φ` certifies `evalPCNF Φ = false` and
`qbfCost Φ ≤ qbfTotalCost Φ ≤ π.root.univRedCount + 1 ≤ π.size`. -/
theorem sb22_theorem27_treeQRes_size_ge_qbfTotalCost {Φ : PCNF} (π : TreeQResProof Φ) :
    evalPCNF Φ = false ∧
    qbfCost Φ ≤ π.size ∧
    qbfTotalCost Φ ≤ π.root.univRedCount + 1 ∧
    qbfTotalCost Φ ≤ π.size :=
  (treeQResDeriv_size_ge_qbfTotalCost π.root π.valid π.concludes_nil).2

/-- **SB '22 Theorem 27 — Treelike `QU-Res` Strategy-Size Lower Bound (Inline, Choice-Free):**
Every `π : TreeQUResProof Φ` certifies `evalPCNF Φ = false` and
`qbfCost Φ ≤ qbfTotalCost Φ ≤ π.root.univRedCount + 1 ≤ π.size`. -/
theorem sb22_theorem27_treeQURes_size_ge_qbfTotalCost {Φ : PCNF} (π : TreeQUResProof Φ) :
    evalPCNF Φ = false ∧
    qbfCost Φ ≤ π.size ∧
    qbfTotalCost Φ ≤ π.root.univRedCount + 1 ∧
    qbfTotalCost Φ ≤ π.size :=
  (treeQResDeriv_size_ge_qbfTotalCost π.root π.valid π.concludes_nil).2

/-! ### `[P2-SB22-E1]` Formal `NC_DOM_04` Non-Monotone `∀-Red` Counterexample Witness -/

/-- **`NC_DOM_04` 4-Variable Non-Monotone QBF (`[P2-SB22-E1]`):**
`∃ e_0 ∀ u_1 ∃ e_2 ∀ u_3 · (¬e_0 ∨ u_1 ∨ ¬u_3) ∧ (e_0 ∨ ¬u_3)`. -/
def ncDom04PCNF : PCNF where
  qprefix := [(.exist, 0), (.univ, 1), (.exist, 2), (.univ, 3)]
  matrix := [[⟨0, false⟩, ⟨1, true⟩, ⟨3, false⟩], [⟨0, true⟩, ⟨3, false⟩]]
  wf_prefix := by decide
  wf_matrix := by decide

/-- Valid 5-node non-monotone `TreeQResProof ncDom04PCNF` reducing `u_1` BEFORE `u_3` (`[P2-SB22-E1]`). -/
def ncDom04Proof : TreeQResProof ncDom04PCNF where
  root :=
    .univRed 3
      (.resolve 0
        (.axiomClause [⟨0, true⟩, ⟨3, false⟩])
        (.univRed 1
          (.axiomClause [⟨0, false⟩, ⟨1, true⟩, ⟨3, false⟩])
          [⟨0, false⟩, ⟨3, false⟩])
        [⟨3, false⟩])
      []
  valid := by decide
  concludes_nil := rfl

/-- Naive fallback `TreeQRes` extractor (`cb = false` whenever no `∀-Red u` appears in the current
subtree), matching the `[P2-SB22-E1]` defect. -/
def ncDom04NaiveStep (k u : Nat) (cur : QAssign) (t : TreeQResDeriv) : Bool × TreeQResDeriv :=
  match (t.postorderUnivReds u).find? (fun p => !evalPrefixClause ncDom04PCNF.qprefix k p.1 cur) with
  | some (_, ch) => (falsifyUnivLitBit u ch.clause, ch.pruneU u)
  | none => (false, t.pruneU u)

/-- **`[P2-SB22-E1]` Formal `NC_DOM_04` Witness:**
On `ncDom04PCNF` and its valid non-monotone 5-node proof `ncDom04Proof` (`u_1` reduced before `u_3`):
1. Under `e_0 = true`, the naive `cb = false` fallback produces `(u_1, u_3) = (false, false)`, which
   **SATISFIES** every matrix clause (`evalMatrix = true`, NOT a winning strategy!).
2. Our post-order literal-inheriting extractor `extractTreeQResStrategy ncDom04Proof.root` produces
   `(u_1, u_3) = (false, true)` under `e_0 = true`, **WINS** on all plays (`falsifies`), and
   certifies `evalPCNF ncDom04PCNF = false` and `qbfTotalCost ncDom04PCNF ≤ 3`. -/
theorem sb22_p2_e1_nc_dom_04_witness :
    let eTrue : QAssign := fun v => decide (v = 0)
    -- (1) Naive `cb = false` fallback outputs `(u_1 = false, u_3 = false)` and FAILS to falsify:
    let st1 := ncDom04NaiveStep 1 1 (updateAssign (fun _ => false) 0 (eTrue 0)) ncDom04Proof.root
    let cur2 := updateAssign (updateAssign (fun _ => false) 0 (eTrue 0)) 1 st1.1
    let st3 := ncDom04NaiveStep 3 3 (updateAssign cur2 2 (eTrue 2)) st1.2
    let naivePlay := updateAssign (updateAssign cur2 2 (eTrue 2)) 3 st3.1
    (st1.1 = false ∧ st3.1 = false ∧ evalMatrix ncDom04PCNF.matrix naivePlay = true) ∧
    -- (2) Post-order literal-inheriting extractor wins on ALL plays and certifies Theorem 27:
    ((extractTreeQResStrategy (Φ := ncDom04PCNF) ncDom04Proof.root).resp 1 eTrue = false ∧
      (extractTreeQResStrategy (Φ := ncDom04PCNF) ncDom04Proof.root).resp 3 eTrue = true ∧
      (extractTreeQResStrategy (Φ := ncDom04PCNF) ncDom04Proof.root).falsifies ∧
      evalPCNF ncDom04PCNF = false ∧
      qbfTotalCost ncDom04PCNF ≤ 3) := by
  have hwin := treeQResDeriv_size_ge_qbfTotalCost ncDom04Proof.root ncDom04Proof.valid
    ncDom04Proof.concludes_nil
  refine ⟨⟨rfl, rfl, by decide⟩, rfl, rfl, hwin.1, hwin.2.1, hwin.2.2.2.1⟩

end PNP.SB22HardFamiliesAndTreeQResCore
