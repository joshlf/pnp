/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFLatticeCompleteSeparations
import PNP.QBFStrategyCapacitySpaceLB

/-!
# Bounded-Alternation `Q-Res` / `∀Exp+Res` Mutual Simulation & Unbounded Separation

Formalizes the quantifier-alternation complexity classification of `Q-Res` versus `∀Exp+Res` (and
`IR-calc`) established by **Beyersdorff–Chew–Clymo–Mahajan** (*Short Proofs in QBF Expansion*,
SAT 2019, `doi:10.1007/978-3-030-24258-9_2`), bridged with tree-like space compilation and
lattice separations in `PNP`:

1. **Quantifier-Alternation Prefix Hierarchy (`Section 1`):** `quantBlocks` (`IsExistPrefix`,
   `IsUnivPrefix`, `IsSigma2`, `IsPi2`, `IsSigma3`, `IsPi3`); `qparityPCNF n` and `eqPCNF n` are
   `Σ_3` (`quantBlocks ≤ 3`), while `kbkfPCNF n` and `jmsPCNF n` have `≥ 2n` blocks.
2. **Two-Block & `Π_3` Mutual Linear `p`-Simulation (`Section 2`):** unifies `Σ_2`, `Π_2`, and
   `Π_3` under `IsPi3`: `pi3_qRes_to_forallExpRes` (`≤ π.size`) and `pi3_forallExpRes_to_qRes`
   (`≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1`), specializing to
   `sigma2_qRes_forallExp_mutual_p_sim`, `pi2_qRes_forallExp_mutual_p_sim`, and
   `pi3_qRes_forallExp_mutual_p_sim`.
3. **`Σ_3` Quadratic `Q-Res ≤_p ∀Exp+Res` & Strict Asymmetry (`Section 3`):**
   `sigma3_qRes_to_forallExpRes` (`≤ (π.size + 1) ^ 2` via `Z`-free memoization + `Z`-cone
   replay) vs. `sigma3_asymmetry_via_qparity` (`qparityPCNF n`: `O(n)` `∀Exp+Res` vs
   superpolynomial `Q-Res`).
4. **Tree-Like Simulation, `IR-calc` Bridge, & Unbounded Separations (`Section 4`):**
   `treeQRes_unconditional_to_forallExpRes` (preserving leaves and Strahler space), `IR-calc`
   bridges, unbounded-alternation exponential gaps (`JMS_n`, `KBKF_n`), and
   `boundedAlt_vs_unboundedAlt_synthesis`.
-/

namespace PNP.BoundedAltQResExpansionSimulation

open PNP.OracleCircuit
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.EstebanToranStrahlerTreeSpace
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.IRMCalcCore
open PNP.IRMStrategySoundness
open PNP.QBFExpansionAndLDQResBounds
open PNP.QBFKBKFAndIRCalcBounds
open PNP.QBFLatticeCompleteSeparations
open PNP.QBFTreeStrahlerSpaceCore
open PNP.QBFStrategyCapacitySpaceLB

/-! ## Section 1: Quantifier-Alternation Hierarchy (`quantBlocks`, `Σ_2`, `Π_2`, `Σ_3`, `Π_3`) -/

private abbrev getOpt {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?

private theorem getElem?_append_singleton_self {α : Type} {xs : List α} {x : α} {n : Nat}
    (h : xs.length = n) : getOpt (xs ++ [x]) n = some x := by
  dsimp only [getOpt]; subst h; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

private theorem take_succ_eq_append_getElem {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

private theorem list_find?_some_pred {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : p x = true := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
      dsimp only [List.find?] at h
      cases hp : p a
      · simp only [hp] at h; exact ih h
      · simp only [hp] at h; cases h; exact hp

private def quantBlocksAux (prev : Quant) : Prefix → Nat
  | [] => 0
  | (q, _) :: rest => (if q == prev then 0 else 1) + quantBlocksAux q rest

/-- Number of maximal contiguous quantifier blocks in prefix `P` (`0` for empty prefix). -/
def quantBlocks : Prefix → Nat
  | [] => 0
  | (q, _) :: rest => 1 + quantBlocksAux q rest

/-- Predicate asserting that every variable in `P` is existentially quantified. -/
def IsExistPrefix (P : Prefix) : Prop := ∀ p ∈ P, p.1 = .exist

/-- Predicate asserting that every variable in `P` is universally quantified. -/
def IsUnivPrefix (P : Prefix) : Prop := ∀ p ∈ P, p.1 = .univ

/-- Predicate asserting that prefix `P` is `Σ_2` (`∃ X ∀ U`, allowing either block empty). -/
def IsSigma2 (P : Prefix) : Prop := ∃ P_X P_U, P = P_X ++ P_U ∧ IsExistPrefix P_X ∧ IsUnivPrefix P_U

/-- Predicate asserting that prefix `P` is `Π_2` (`∀ U ∃ X`, allowing either block empty). -/
def IsPi2 (P : Prefix) : Prop := ∃ P_U P_X, P = P_U ++ P_X ∧ IsUnivPrefix P_U ∧ IsExistPrefix P_X

/-- Predicate asserting that prefix `P` is `Σ_3` (`∃ X ∀ U ∃ Z`, allowing any block empty). -/
def IsSigma3 (P : Prefix) : Prop := ∃ P_X P_U P_Z, P = P_X ++ P_U ++ P_Z ∧
    IsExistPrefix P_X ∧ IsUnivPrefix P_U ∧ IsExistPrefix P_Z

/-- Predicate asserting that prefix `P` is `Π_3` (`∀ U₁ ∃ X ∀ U₂`, allowing any block empty). -/
def IsPi3 (P : Prefix) : Prop := ∃ P_U1 P_X P_U2, P = P_U1 ++ P_X ++ P_U2 ∧
    IsUnivPrefix P_U1 ∧ IsExistPrefix P_X ∧ IsUnivPrefix P_U2

private theorem quantBlocksAux_le_uniform (q : Quant) : ∀ {P : Prefix}, (∀ p ∈ P, p.1 = q) → quantBlocksAux q P = 0
  | [], _ => rfl
  | (q', v) :: rest, h => by
      have hq' : q' = q := h (q', v) List.mem_cons_self; rw [hq']
      simp only [quantBlocksAux, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
      exact quantBlocksAux_le_uniform q fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem quantBlocksAux_append_same (q : Quant) :
    ∀ {P₁ R : Prefix}, (∀ p ∈ P₁, p.1 = q) → quantBlocksAux q (P₁ ++ R) = quantBlocksAux q R
  | [], _, _ => rfl
  | (q', v) :: rest, R, h => by
      have hq' : q' = q := h (q', v) List.mem_cons_self
      simp only [List.cons_append, quantBlocksAux, hq', beq_self_eq_true, ↓reduceIte, Nat.zero_add]
      exact quantBlocksAux_append_same q fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem quantBlocksAux_change (q prev : Quant) :
    ∀ (P : Prefix), quantBlocksAux prev P ≤ 1 + quantBlocksAux q P
  | [] => by simp [quantBlocksAux]
  | (q', _) :: rest => by
      dsimp only [quantBlocksAux]
      cases q' <;> cases q <;> cases prev <;> simp <;> omega

private theorem quantBlocksAux_append (q : Quant) : ∀ (P₁ P₂ : Prefix), quantBlocksAux q (P₁ ++ P₂) =
      quantBlocksAux q P₁ + quantBlocksAux (match P₁.getLast? with | some p => p.1 | none => q) P₂
  | [], _ => by simp [quantBlocksAux]
  | (q₁, v₁) :: rest, P₂ => by
      have ih := quantBlocksAux_append q₁ rest P₂
      cases rest with
      | nil => simp [quantBlocksAux]
      | cons hd tl =>
          cases hlast : (hd :: tl).getLast? with
          | none => simp at hlast
          | some p =>
              simp only [hlast] at ih; rw [List.cons_append]; dsimp only [quantBlocksAux]
              rw [ih, List.getLast?_cons_cons, hlast]; dsimp only [quantBlocksAux]; omega

private theorem quantBlocksAux_append_uniform (q prev : Quant) {P₁ P₂ : Prefix} (h1 : ∀ p ∈ P₁, p.1 = q) :
    quantBlocksAux prev (P₁ ++ P₂) ≤ 1 + quantBlocksAux q P₂ := by
  cases P₁ with
  | nil => simpa only [List.nil_append] using quantBlocksAux_change q prev P₂
  | cons hd tl =>
      rcases hd with ⟨q', v'⟩
      have hq' : q' = q := h1 (q', v') List.mem_cons_self; simp only [List.cons_append, quantBlocksAux, hq']
      rw [quantBlocksAux_append_same q fun p hp => h1 p (List.mem_cons_of_mem _ hp)]
      cases q <;> cases prev <;> simp

private theorem quantBlocks_uniform_le_one {q : Quant} {P : Prefix} (h : ∀ p ∈ P, p.1 = q) : quantBlocks P ≤ 1 := by
  cases P with
  | nil => exact Nat.zero_le 1
  | cons hd tl =>
      rcases hd with ⟨q', v'⟩
      have hq' : q' = q := h (q', v') List.mem_cons_self
      have h0 := quantBlocksAux_le_uniform q fun p hp => h p (List.mem_cons_of_mem _ hp)
      dsimp only [quantBlocks]; rw [hq', h0]

/-- Every `IsExistPrefix P` has at most `1` quantifier block. -/
theorem quantBlocks_exist_le_one {P : Prefix} (h : IsExistPrefix P) : quantBlocks P ≤ 1 :=
  quantBlocks_uniform_le_one h

/-- Every `IsUnivPrefix P` has at most `1` quantifier block. -/
theorem quantBlocks_univ_le_one {P : Prefix} (h : IsUnivPrefix P) : quantBlocks P ≤ 1 := quantBlocks_uniform_le_one h

private theorem quantBlocksAux_two (q1 q2 prev : Quant) {P₁ P₂ : Prefix}
    (h1 : ∀ p ∈ P₁, p.1 = q1) (h2 : ∀ p ∈ P₂, p.1 = q2) : quantBlocksAux prev (P₁ ++ P₂) ≤ 2 := by
  have h1' := quantBlocksAux_append_uniform q1 prev (P₂ := P₂) h1
  have h2' : quantBlocksAux q1 P₂ ≤ 1 := match P₂ with
    | [] => by simp [quantBlocksAux]
    | hd :: _ => by
        have hq := h2 hd List.mem_cons_self; dsimp only [quantBlocksAux]
        rw [hq, quantBlocksAux_le_uniform q2 fun p hp => h2 p (List.mem_cons_of_mem _ hp)]
        cases q2 <;> cases q1 <;> simp
  omega

private theorem quantBlocks_two_blocks {q1 q2 : Quant} {P₁ P₂ : Prefix}
    (h1 : ∀ p ∈ P₁, p.1 = q1) (h2 : ∀ p ∈ P₂, p.1 = q2) : quantBlocks (P₁ ++ P₂) ≤ 2 := by
  cases P₁ with
  | nil => simpa only [List.nil_append] using Nat.le_trans (quantBlocks_uniform_le_one h2) (by omega)
  | cons hd tl =>
      have hq' := h1 hd List.mem_cons_self; dsimp only [List.cons_append, quantBlocks]
      rw [hq', quantBlocksAux_append_same q1 fun p hp => h1 p (List.mem_cons_of_mem _ hp)]
      cases P₂ with
      | nil => simp [quantBlocksAux]
      | cons hd2 tl2 =>
          have hq2 := h2 hd2 List.mem_cons_self; dsimp only [quantBlocksAux]
          rw [hq2, quantBlocksAux_le_uniform q2 fun p hp => h2 p (List.mem_cons_of_mem _ hp)]
          cases q1 <;> cases q2 <;> simp

/-- Every `IsSigma2` prefix has at most `2` quantifier blocks. -/
theorem quantBlocks_sigma2_le_two {P : Prefix} (h : IsSigma2 P) : quantBlocks P ≤ 2 := by
  obtain ⟨P_X, P_U, rfl, hX, hU⟩ := h; exact quantBlocks_two_blocks hX hU

/-- Every `IsPi2` prefix has at most `2` quantifier blocks. -/
theorem quantBlocks_pi2_le_two {P : Prefix} (h : IsPi2 P) : quantBlocks P ≤ 2 := by
  obtain ⟨P_U, P_X, rfl, hU, hX⟩ := h; exact quantBlocks_two_blocks hU hX

private theorem quantBlocks_three_blocks {q1 q2 q3 : Quant} {P₁ P₂ P₃ : Prefix}
    (h1 : ∀ p ∈ P₁, p.1 = q1) (h2 : ∀ p ∈ P₂, p.1 = q2) (h3 : ∀ p ∈ P₃, p.1 = q3) :
    quantBlocks (P₁ ++ P₂ ++ P₃) ≤ 3 := by
  cases P₁ with
  | nil => simpa only [List.nil_append] using Nat.le_trans (quantBlocks_two_blocks h2 h3) (by omega)
  | cons hd tl =>
      rcases hd with ⟨q', v'⟩
      have hq' : q' = q1 := h1 (q', v') List.mem_cons_self
      rw [List.append_assoc]; dsimp only [List.cons_append, quantBlocks]
      rw [hq', quantBlocksAux_append_same q1 fun p hp => h1 p (List.mem_cons_of_mem _ hp)]
      have ha2 := quantBlocksAux_two q2 q3 q1 h2 h3; omega

/-- Every `IsSigma3` prefix has at most `3` quantifier blocks. -/
theorem quantBlocks_sigma3_le_three {P : Prefix} (h : IsSigma3 P) : quantBlocks P ≤ 3 := by
  obtain ⟨P_X, P_U, P_Z, rfl, hX, hU, hZ⟩ := h; exact quantBlocks_three_blocks hX hU hZ

/-- Every `IsPi3` prefix has at most `3` quantifier blocks. -/
theorem quantBlocks_pi3_le_three {P : Prefix} (h : IsPi3 P) : quantBlocks P ≤ 3 := by
  obtain ⟨P_U1, P_X, P_U2, rfl, hU1, hX, hU2⟩ := h; exact quantBlocks_three_blocks hU1 hX hU2

/-- Every `IsSigma2` prefix is an instance of `IsPi3` (with empty outer `∀` block). -/
theorem isSigma2_to_isPi3 {P : Prefix} (h : IsSigma2 P) : IsPi3 P := by
  obtain ⟨P_X, P_U, rfl, hX, hU⟩ := h
  exact ⟨[], P_X, P_U, by simp, fun _ hp => False.elim (by cases hp), hX, hU⟩

/-- Every `IsPi2` prefix is an instance of `IsPi3` (with empty inner `∀` block). -/
theorem isPi2_to_isPi3 {P : Prefix} (h : IsPi2 P) : IsPi3 P := by
  obtain ⟨P_U, P_X, rfl, hU, hX⟩ := h
  exact ⟨P_U, P_X, [], by simp, hU, hX, fun _ hp => False.elim (by cases hp)⟩

/-- Every `IsExistPrefix` prefix is `IsSigma2` (hence also `IsPi2`, `IsSigma3`, `IsPi3`). -/
theorem isExistPrefix_to_isSigma2 {P : Prefix} (h : IsExistPrefix P) : IsSigma2 P :=
  ⟨P, [], by simp, h, fun _ hp => False.elim (by cases hp)⟩

/-- Every `Sigma3Split Φ` witnesses `IsSigma3 Φ.qprefix`. -/
theorem sigma3Split_isSigma3 {Φ : PCNF} (sp : Sigma3Split Φ) : IsSigma3 Φ.qprefix := by
  refine ⟨sp.varsX.map (Quant.exist, ·), sp.varsU.map (Quant.univ, ·),
    sp.varsT.map (Quant.exist, ·), sp.qprefix_eq, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl

/-- `qparityPCNF n` has bounded alternation `Σ_3` (`quantBlocks ≤ 3`) for all `n`. -/
theorem qparityPCNF_isSigma3 (n : Nat) :
    IsSigma3 (qparityPCNF n).qprefix ∧ quantBlocks (qparityPCNF n).qprefix ≤ 3 := by
  have hS : IsSigma3 (qparityPCNF n).qprefix := by
    refine ⟨(List.range n).map (Quant.exist, ·), [(.univ, n)],
      (List.range n).map (fun i => (.exist, n + 1 + i)), ?_, ?_, ?_, ?_⟩
    · simp only [qparityPCNF, qparityPrefix, embedExistentialPrefix, List.append_assoc,
        List.singleton_append]
    · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
    · intro p hp; obtain rfl := List.mem_singleton.mp hp; rfl
    · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  exact ⟨hS, quantBlocks_sigma3_le_three hS⟩

/-- `eqPCNF n` has bounded alternation `Σ_3` (`quantBlocks ≤ 3`) for all `n`. -/
theorem eqPCNF_isSigma3 (n : Nat) : IsSigma3 (eqPCNF n).qprefix ∧ quantBlocks (eqPCNF n).qprefix ≤ 3 := by
  have hS : IsSigma3 (eqPCNF n).qprefix := by
    refine ⟨(List.range n).map (Quant.exist, ·), (List.range n).map (fun i => (.univ, n + i)),
      (List.range n).map (fun i => (.exist, 2 * n + i)), rfl, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
    · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
    · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  exact ⟨hS, quantBlocks_sigma3_le_three hS⟩

private theorem quantBlocks_append_gen : ∀ (P₁ P₂ : Prefix), quantBlocks (P₁ ++ P₂) = quantBlocks P₁ +
        match P₁.getLast? with
        | none => quantBlocks P₂
        | some p => quantBlocksAux p.1 P₂
  | [], _ => by simp [quantBlocks]
  | (q, x) :: rest, P₂ => by
      dsimp only [List.cons_append, quantBlocks]; rw [quantBlocksAux_append q rest P₂]
      cases rest with
      | nil => simp [Nat.add_assoc]
      | cons hd tl =>
          cases hlast : (hd :: tl).getLast? with
          | none => simp at hlast
          | some p => rw [List.getLast?_cons_cons, hlast]; dsimp only; omega

private theorem jmsPrefix_last? (n : Nat) (hn : 1 ≤ n) : (jmsPrefix n).getLast? = some (.exist, 3 * (n - 1) + 2) := by
  cases n with
  | zero => omega
  | succ m =>
      have heq : jmsPrefix (m + 1) = jmsPrefix m ++ [(.exist, 3 * m), (.univ, 3 * m + 1), (.exist, 3 * m + 2)] := by
        simp only [jmsPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [heq, List.getLast?_append_of_ne_nil _ (by simp)]; rfl

/-- `jmsPCNF n` has unbounded quantifier alternation (`2 * n + 1 ≤ quantBlocks (jmsPrefix n)`
for `1 ≤ n`). -/
theorem quantBlocks_jmsPrefix_ge (n : Nat) (hn : 1 ≤ n) : 2 * n + 1 ≤ quantBlocks (jmsPrefix n) := by
  induction n with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => decide
      | succ k =>
          have ih' := ih (by omega)
          have heq : jmsPrefix (k + 2) = jmsPrefix (k + 1) ++
                [(.exist, 3 * (k + 1)), (.univ, 3 * (k + 1) + 1), (.exist, 3 * (k + 1) + 2)] := by
            simp only [jmsPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hblk : quantBlocksAux .exist
              [(.exist, 3 * (k + 1)), (.univ, 3 * (k + 1) + 1), (.exist, 3 * (k + 1) + 2)] = 2 := rfl
          rw [heq, quantBlocks_append_gen, jmsPrefix_last? (k + 1) (by omega)]; dsimp only; rw [hblk]; omega

private def kbkfHeadList (m : Nat) : Prefix :=
  (List.range m).flatMap fun i => [(.exist, 3 * i), (.exist, 3 * i + 1), (.univ, 3 * i + 2)]

private theorem kbkfHead_blocks (m : Nat) (hm : 1 ≤ m) : 2 * m ≤ quantBlocks (kbkfHeadList m) ∧
    (kbkfHeadList m).getLast? = some (.univ, 3 * (m - 1) + 2) := by
  induction m with
  | zero => omega
  | succ k ih =>
      let blk : Prefix := [(.exist, 3 * k), (.exist, 3 * k + 1), (.univ, 3 * k + 2)]
      have hstep : kbkfHeadList (k + 1) = kbkfHeadList k ++ blk := by
        simp only [kbkfHeadList, List.range_succ, List.flatMap_append, List.flatMap_singleton, blk]
      cases k with
      | zero => refine ⟨by decide, by decide⟩
      | succ k' =>
          obtain ⟨ihb, hlv⟩ := ih (by omega); have hblk : quantBlocksAux .univ blk = 2 := rfl
          rw [hstep, quantBlocks_append_gen, hlv]; refine ⟨by dsimp only; rw [hblk]; omega, ?_⟩
          rw [List.getLast?_append_of_ne_nil _ (by simp [blk])]; rfl

/-- `kbkfPCNF n` has unbounded quantifier alternation (`2 * n ≤ quantBlocks (kbkfPrefix n)`). -/
theorem quantBlocks_kbkfPrefix_ge (n : Nat) : 2 * n ≤ quantBlocks (kbkfPrefix n) := by
  have heq : kbkfPrefix n = kbkfHeadList n ++ ([(.exist, 3 * n), (.exist, 3 * n + 1)] ++
        (List.range n).map (fun k => (.exist, 3 * n + 2 + k))) := by
    simp only [kbkfPrefix, kbkfHeadList, List.append_assoc]
  cases n with
  | zero => exact Nat.zero_le _
  | succ k => obtain ⟨hbd, _⟩ := kbkfHead_blocks (k + 1) (by omega); rw [heq, quantBlocks_append_gen]; omega

/-! ## Section 2: `Σ_2`, `Π_2`, & `Π_3` Mutual Linear `p`-Simulation (`Q-Res ≡_p ∀Exp+Res`) -/

private theorem quantOf_uniform_mem {Q : Prefix} {q : Quant} (hQ : ∀ p ∈ Q, p.1 = q)
    {v : Nat} (hv : v ∈ prefixVars Q) : quantOf Q v = some q := by
  induction Q with
  | nil => cases hv
  | cons hd tl ih =>
      rcases hd with ⟨qh, vh⟩
      have hqh : qh = q := hQ (qh, vh) List.mem_cons_self; subst hqh; dsimp only [quantOf]
      by_cases hvv : v = vh
      · simp only [hvv, ↓reduceIte]
      · simp only [hvv, ↓reduceIte]
        exact ih (fun p hp => hQ p (List.mem_cons_of_mem _ hp)) ((List.mem_cons.mp hv).resolve_left hvv)

private theorem prefix_split3_props {B₁ B₂ B₃ P : Prefix} (hP : P = B₁ ++ B₂ ++ B₃) (hnd : (prefixVars P).Nodup)
    {q1 q2 q3 : Quant} (h1 : ∀ p ∈ B₁, p.1 = q1) (h2 : ∀ p ∈ B₂, p.1 = q2)
    (h3 : ∀ p ∈ B₃, p.1 = q3) :
    (∀ v ∈ prefixVars B₁, quantOf P v = some q1 ∧ levelOf P v < B₁.length) ∧
    (∀ v ∈ prefixVars B₂, quantOf P v = some q2 ∧ B₁.length ≤ levelOf P v ∧ levelOf P v < B₁.length + B₂.length) ∧
    (∀ v ∈ prefixVars B₃, quantOf P v = some q3 ∧ B₁.length + B₂.length ≤ levelOf P v) := by
  subst hP
  have hdisj1 : ∀ v ∈ prefixVars B₁, v ∉ prefixVars (B₂ ++ B₃) := by
    have hnd' : (prefixVars B₁ ++ prefixVars (B₂ ++ B₃)).Nodup := by
      simpa only [prefixVars, List.map_append, List.append_assoc] using hnd
    exact fun v hv hm => (List.nodup_append.mp hnd').2.2 v hv v hm rfl
  have hdisj2 : ∀ v ∈ prefixVars B₂, v ∉ prefixVars B₃ := by
    have hnd' : (prefixVars (B₁ ++ B₂) ++ prefixVars B₃).Nodup := by
      simpa only [prefixVars, List.map_append] using hnd
    exact fun v hv hm => (List.nodup_append.mp hnd').2.2 v
      (by simp only [prefixVars, List.map_append, List.mem_append]; exact Or.inr hv) v hm rfl
  have hdisj1B2 : ∀ v ∈ prefixVars B₂, v ∉ prefixVars B₁ := fun v hv h1' => hdisj1 v h1'
      (by simp only [prefixVars, List.map_append, List.mem_append]; exact Or.inl hv)
  have hdisj1B3 : ∀ v ∈ prefixVars B₃, v ∉ prefixVars B₁ := fun v hv h1' => hdisj1 v h1'
      (by simp only [prefixVars, List.map_append, List.mem_append]; exact Or.inr hv)
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [List.append_assoc, quantOf_append_left hv, levelOf_append_left hv]
    exact ⟨quantOf_uniform_mem h1 hv, levelOf_lt_length_iff_mem_vars.mpr hv⟩
  · intro v hv
    rw [List.append_assoc, quantOf_append_right (hdisj1B2 v hv), quantOf_append_left hv,
      levelOf_append_right (hdisj1B2 v hv), levelOf_append_left hv]
    have hlt := levelOf_lt_length_iff_mem_vars.mpr hv
    exact ⟨quantOf_uniform_mem h2 hv, Nat.le_add_right _ _, by omega⟩
  · intro v hv
    have hnin : v ∉ prefixVars (B₁ ++ B₂) := by
      simp only [prefixVars, List.map_append, List.mem_append]
      rintro (ha | hb)
      · exact hdisj1B3 v hv ha
      · exact hdisj2 v hb hv
    rw [quantOf_append_right hnin, levelOf_append_right hnin, List.length_append]
    exact ⟨quantOf_uniform_mem h3 hv, Nat.le_add_right _ _⟩

private theorem precUnivVars_pi3 {U₁ X U₂ : Prefix} (hnd : (prefixVars (U₁ ++ X ++ U₂)).Nodup)
    (hU1 : IsUnivPrefix U₁) (hX : IsExistPrefix X) (hU2 : IsUnivPrefix U₂)
    {x : Nat} (hx : x ∈ prefixVars X) :
    precUnivVars (U₁ ++ X ++ U₂) x = prefixVars U₁ := by
  obtain ⟨hp1, hpX, hp2⟩ := prefix_split3_props rfl hnd hU1 hX hU2
  have hx_lev := (hpX x hx).2; dsimp only [precUnivVars]
  rw [List.append_assoc, List.filter_append, List.filter_append]
  have hf1 : U₁.filter (fun p => (p.1 == .univ) &&
      decide (levelOf (U₁ ++ (X ++ U₂)) p.2 < levelOf (U₁ ++ (X ++ U₂)) x)) = U₁ := by
    apply List.filter_eq_self.mpr
    intro ⟨qp, vp⟩ hp; have hqp : qp = .univ := hU1 (qp, vp) hp; have hlv := (hp1 vp (List.mem_map_of_mem hp)).2
    simp only [hqp, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; rw [← List.append_assoc]; omega
  have hfX : X.filter (fun p => (p.1 == .univ) &&
      decide (levelOf (U₁ ++ (X ++ U₂)) p.2 < levelOf (U₁ ++ (X ++ U₂)) x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro ⟨qp, vp⟩ hp; have hqp : qp = .exist := hX (qp, vp) hp; simp [hqp]
  have hfU2 : U₂.filter (fun p => (p.1 == .univ) &&
      decide (levelOf (U₁ ++ (X ++ U₂)) p.2 < levelOf (U₁ ++ (X ++ U₂)) x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro ⟨qp, vp⟩ hp; have hlv := (hp2 vp (List.mem_map_of_mem hp)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt]; intro _; rw [← List.append_assoc]; omega
  rw [hf1, hfX, hfU2, List.append_nil, List.append_nil]

private def collectExistVars : Prefix → List Nat
  | [] => []
  | (.exist, v) :: rest => v :: collectExistVars rest
  | (.univ, _) :: rest => collectExistVars rest

private theorem mem_collectExistVars_iff {P : Prefix} {v : Nat} : v ∈ collectExistVars P ↔ (.exist, v) ∈ P := by
  induction P with
  | nil => simp [collectExistVars]
  | cons hd tl ih =>
      rcases hd with ⟨q, w⟩
      cases q <;> simp [collectExistVars, ih]

private theorem collectExistVars_nodup {P : Prefix} (hnd : (prefixVars P).Nodup) : (collectExistVars P).Nodup := by
  induction P with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
      rcases hd with ⟨q, w⟩
      have hnd' : w ∉ prefixVars tl ∧ (prefixVars tl).Nodup :=
        List.nodup_cons.mp (by simpa [prefixVars, List.map_cons] using hnd)
      cases q with
      | univ => exact ih hnd'.2
      | exist =>
          refine List.nodup_cons.mpr ⟨fun hm => hnd'.1 ?_, ih hnd'.2⟩
          have hmem := mem_collectExistVars_iff.mp hm; exact List.mem_map.mpr ⟨(Quant.exist, w), hmem, rfl⟩

private theorem mem_collectExistVars_of_quantOf {P : Prefix} {v : Nat}
    (h : quantOf P v = some .exist) : v ∈ collectExistVars P := by
  apply mem_collectExistVars_iff.mpr
  induction P with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨q, w⟩
      dsimp only [quantOf] at h
      by_cases hvw : v = w
      · subst hvw; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · simp only [hvw, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem indexOfAnnVar?_eq_some_of_mem {annVars : List AnnVar} {av : AnnVar}
    (h : av ∈ annVars) : ∃ idx, indexOfAnnVar? annVars av = some idx := by
  induction annVars with
  | nil => cases h
  | cons w ws ih =>
      dsimp only [indexOfAnnVar?]
      by_cases hwa : w = av
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [hwa]⟩
      · obtain ⟨idx, hidx⟩ := ih ((List.mem_cons.mp h).resolve_left fun heq => hwa heq.symm)
        exact ⟨⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩, by simp [hwa, hidx]⟩

private theorem expandExistLits_spec {P : Prefix} {annVars : List AnnVar}
    (hnd : annVars.Nodup) {c : QClause} {uMap : List (Nat × Bool)}
    (hmem : ∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMap ∈ annVars) :
    ∃ ec, expandExistLits P annVars c uMap = some ec ∧ ∀ (lt : PigeonholeTreeResolution.Lit annVars.length), lt ∈ ec ↔
        ∃ l ∈ c, quantOf P l.var = some .exist ∧ annVars[lt.var.val] = annotOf P l.var uMap ∧ lt.sign = l.sign := by
  induction c with
  | nil => refine ⟨[], rfl, fun lt => Iff.intro (fun h => by cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
  | cons l ls ih =>
      obtain ⟨rest, hrest, hiff⟩ := ih fun x hx hq => hmem x (List.mem_cons_of_mem _ hx) hq
      dsimp only [expandExistLits]
      by_cases hq : quantOf P l.var = some .exist
      · simp only [hq, beq_self_eq_true, ↓reduceIte, hrest]
        obtain ⟨idx, hidx⟩ := indexOfAnnVar?_eq_some_of_mem (hmem l List.mem_cons_self hq); rw [hidx]
        refine ⟨⟨idx, l.sign⟩ :: rest, rfl, fun lt => ?_⟩
        constructor
        · intro hlt
          rcases List.mem_cons.mp hlt with rfl | hrest_mem
          · exact ⟨l, List.mem_cons_self, hq, indexOfAnnVar?_getElem hidx, rfl⟩
          · obtain ⟨l', hl', hq', ha', hs'⟩ := (hiff lt).mp hrest_mem
            exact ⟨l', List.mem_cons_of_mem _ hl', hq', ha', hs'⟩
        · rintro ⟨l', hl', hq', ha', hs'⟩
          rcases List.mem_cons.mp hl' with rfl | hl'_rest
          · have hidx_eq : annVars[lt.var.val] = annVars[idx.val] :=
              ha'.trans (indexOfAnnVar?_getElem hidx).symm
            have hval : lt.var = idx := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hidx_eq)
            cases lt; dsimp only at hval hs'; subst hval; subst hs'
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((hiff lt).mpr ⟨l', hl'_rest, hq', ha', hs'⟩)
      · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte, hrest]
        refine ⟨rest, rfl, fun lt => ?_⟩
        constructor
        · intro hlt
          obtain ⟨l', hl', hq', ha', hs'⟩ := (hiff lt).mp hlt; exact ⟨l', List.mem_cons_of_mem _ hl', hq', ha', hs'⟩
        · rintro ⟨l', hl', hq', ha', hs'⟩
          rcases List.mem_cons.mp hl' with rfl | hl'_rest
          · exact False.elim (hq hq')
          · exact (hiff lt).mpr ⟨l', hl'_rest, hq', ha', hs'⟩

private theorem expandExistLits_step_char {P : Prefix} {annVars : List AnnVar}
    {c : QClause} {uMap : List (Nat × Bool)} {ec : PigeonholeTreeResolution.Clause annVars.length}
    (hexp : expandExistLits P annVars c uMap = some ec) :
    (∀ {lt : PigeonholeTreeResolution.Lit annVars.length}, lt ∈ ec →
      ∃ l ∈ c, quantOf P l.var = some .exist ∧ annVars[lt.var.val] = annotOf P l.var uMap ∧ lt.sign = l.sign) ∧
    (∀ {l : QLit}, l ∈ c → quantOf P l.var = some .exist →
      ∃ (idx : Fin annVars.length), annVars[idx.val] = annotOf P l.var uMap ∧ ⟨idx, l.sign⟩ ∈ ec) := by
  induction c generalizing ec with
  | nil =>
      dsimp only [expandExistLits] at hexp; injection hexp with heq; subst heq
      exact ⟨fun h => False.elim (by cases h), fun h _ => False.elim (by cases h)⟩
  | cons a ls ih =>
      dsimp only [expandExistLits] at hexp
      by_cases hqa : quantOf P a.var = some .exist
      · simp only [hqa, beq_self_eq_true, ↓reduceIte] at hexp
        rcases hidx : indexOfAnnVar? annVars (annotOf P a.var uMap) with _ | idx <;> rw [hidx] at hexp
        · cases hexp
        · rcases hrest : expandExistLits P annVars ls uMap with _ | rest <;> rw [hrest] at hexp
          · cases hexp
          · cases hexp; obtain ⟨ih1, ih2⟩ := ih hrest
            refine ⟨fun hlt => ?_, fun hl hq => ?_⟩
            · rcases List.mem_cons.mp hlt with rfl | hm
              · exact ⟨a, List.mem_cons_self, hqa, indexOfAnnVar?_getElem hidx, rfl⟩
              · obtain ⟨l, hl, hq, ha, hs⟩ := ih1 hm; exact ⟨l, List.mem_cons_of_mem _ hl, hq, ha, hs⟩
            · rcases List.mem_cons.mp hl with rfl | hls
              · exact ⟨idx, indexOfAnnVar?_getElem hidx, List.mem_cons_self⟩
              · obtain ⟨k, hk, hm⟩ := ih2 hls hq; exact ⟨k, hk, List.mem_cons_of_mem _ hm⟩
      · simp only [beq_false_of_ne hqa, Bool.false_eq_true, ↓reduceIte] at hexp
        obtain ⟨ih1, ih2⟩ := ih hexp
        refine ⟨fun hlt => let ⟨l, hl, hq, ha, hs⟩ := ih1 hlt; ⟨l, List.mem_cons_of_mem _ hl, hq, ha, hs⟩,
          fun hl hq => (List.mem_cons.mp hl).elim (fun he => False.elim (hqa (he ▸ hq))) fun hls => ih2 hls hq⟩

private theorem expandExistLits_mem_of_some {P : Prefix} {annVars : List AnnVar}
    {c : QClause} {uMap : List (Nat × Bool)} {ec : PigeonholeTreeResolution.Clause annVars.length}
    (hexp : expandExistLits P annVars c uMap = some ec) {lt} (hlt : lt ∈ ec) :
    ∃ l ∈ c, quantOf P l.var = some .exist ∧ annVars[lt.var.val] = annotOf P l.var uMap ∧ lt.sign = l.sign :=
  (expandExistLits_step_char hexp).1 hlt

private theorem expandExistLits_complete_of_mem {P : Prefix} {annVars : List AnnVar}
    {c : QClause} {uMap : List (Nat × Bool)} {ec : PigeonholeTreeResolution.Clause annVars.length}
    (hexp : expandExistLits P annVars c uMap = some ec) {l : QLit} (hl : l ∈ c) (hq : quantOf P l.var = some .exist) :
    ∃ (idx : Fin annVars.length), annVars[idx.val] = annotOf P l.var uMap ∧ ⟨idx, l.sign⟩ ∈ ec :=
  (expandExistLits_step_char hexp).2 hl hq

private def falsifyUClausePred (P : Prefix) (pred : Nat → Bool) (c : QClause) : List (Nat × Bool) :=
  c.filterMap fun l =>
    if (quantOf P l.var == some .univ) && pred l.var then some (l.var, !l.sign) else none

private theorem mem_falsifyUClausePred_vars {P : Prefix} {pred : Nat → Bool} {c : QClause}
    {p : Nat × Bool} (hp : p ∈ falsifyUClausePred P pred c) :
    quantOf P p.1 = some .univ ∧ pred p.1 = true := by
  dsimp only [falsifyUClausePred] at hp; obtain ⟨l, _, hl⟩ := List.mem_filterMap.mp hp
  by_cases hcond : ((quantOf P l.var == some .univ) && pred l.var) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hl
    subst hl; exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp hcond).1, (Bool.and_eq_true_iff.mp hcond).2⟩
  · simp [hcond] at hl

private theorem lookupUAssign_falsifyUClausePred {P : Prefix} {pred : Nat → Bool} {c : QClause}
    (hnt : isNonTaut c = true) {l : QLit} (hl : l ∈ c) (hq : quantOf P l.var = some .univ)
    (hp : pred l.var = true) : lookupUAssign (falsifyUClausePred P pred c) l.var = !l.sign := by
  dsimp only [lookupUAssign, falsifyUClausePred]
  induction c with
  | nil => cases hl
  | cons a ds ih =>
      have hnt_ds : isNonTaut ds = true := by
        cases ht : isTautology ds with
        | false => simp [isNonTaut, ht]
        | true =>
            obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp ht
            have : isTautology (a :: ds) = true :=
              List.any_eq_true.mpr ⟨x, List.mem_cons_of_mem _ hx, by simp [of_decide_eq_true hxc]⟩
            simp [isNonTaut, this] at hnt
      dsimp only [List.filterMap_cons]
      by_cases hqa : ((quantOf P a.var == some .univ) && pred a.var) = true
      · simp only [hqa, ↓reduceIte, List.find?_cons]
        by_cases hav : a.var = l.var
        · rw [beq_iff_eq.mpr hav]
          rcases List.mem_cons.mp hl with rfl | hds
          · rfl
          · have hsign : a.sign = l.sign := by
              cases has : a.sign <;> cases hls : l.sign
              · rfl
              · exfalso; apply nonTaut_no_complementary hnt List.mem_cons_self
                have hmem : ({ var := a.var, sign := !a.sign } : QLit) = l := by
                  rcases l with ⟨lv, ls⟩; exact congrArg₂ QLit.mk hav (by simp_all)
                exact hmem ▸ List.mem_cons_of_mem a hds
              · exfalso; apply nonTaut_no_complementary hnt List.mem_cons_self
                have hmem : ({ var := a.var, sign := !a.sign } : QLit) = l := by
                  rcases l with ⟨lv, ls⟩; exact congrArg₂ QLit.mk hav (by simp_all)
                exact hmem ▸ List.mem_cons_of_mem a hds
              · rfl
            rw [hav, hsign]
        · rw [beq_false_of_ne hav]
          exact ih hnt_ds ((List.mem_cons.mp hl).resolve_left fun h => hav (congrArg QLit.var h.symm))
      · simp only [hqa, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hl with rfl | hds
        · simp [hq, hp] at hqa
        · exact ih hnt_ds hds

private theorem lookupUAssign_append_right {u₁ u₂ : List (Nat × Bool)} {v : Nat} (h : ∀ p ∈ u₁, p.1 ≠ v) :
    lookupUAssign (u₁ ++ u₂) v = lookupUAssign u₂ v := by
  dsimp only [lookupUAssign]
  induction u₁ with
  | nil => rfl
  | cons p ps ih =>
      dsimp only [List.cons_append, List.find?_cons]; have hne := h p List.mem_cons_self
      simp only [beq_false_of_ne hne]; exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem lookupUAssign_append_left {u₁ u₂ : List (Nat × Bool)} {v : Nat} (h : ∃ p ∈ u₁, p.1 = v) :
    lookupUAssign (u₁ ++ u₂) v = lookupUAssign u₁ v := by
  dsimp only [lookupUAssign]
  induction u₁ with
  | nil => obtain ⟨_, hm, _⟩ := h; cases hm
  | cons p ps ih =>
      dsimp only [List.cons_append, List.find?_cons]
      by_cases hpv : p.1 = v
      · simp [hpv]
      · simp only [beq_false_of_ne hpv]
        apply ih
        obtain ⟨q, hq, hqv⟩ := h; exact ⟨q, (List.mem_cons.mp hq).resolve_left fun heq => hpv (heq ▸ hqv), hqv⟩

private theorem lookupUAssign_none_false {uMap : List (Nat × Bool)} {u : Nat}
    (h : ∀ p ∈ uMap, p.1 ≠ u) : lookupUAssign uMap u = false := by
  dsimp only [lookupUAssign]
  cases hf : uMap.find? (fun p => p.1 == u) with
  | none => rfl
  | some q =>
      have hq := h q (List.mem_of_find?_eq_some hf)
      have hqb : q.1 = u := beq_iff_eq.mp (list_find?_some_pred (p := fun p : Nat × Bool => p.1 == u) hf)
      exact False.elim (hq hqb)

private theorem univLitsFalsified_iff {P : Prefix} {c : QClause} {uMap : List (Nat × Bool)} :
    univLitsFalsified P c uMap = true ↔
      ∀ l ∈ c, quantOf P l.var = some .univ → lookupUAssign uMap l.var = !l.sign := by
  dsimp only [univLitsFalsified]; rw [List.all_eq_true]
  constructor
  · intro h l hl hq
    have hl' := h l hl; simp only [hq, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hl'
    cases hbs : lookupUAssign uMap l.var <;> cases hls : l.sign <;> simp_all
  · intro h l hl
    by_cases hq : quantOf P l.var = some .univ
    · simp only [hq, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true']
      have := h l hl hq
      cases hls : l.sign <;> simp_all
    · simp [beq_false_of_ne hq]

private theorem dagStepsValid_append {m : Nat} {cnf : PigeonholeTreeResolution.CNF m}
    {s₁ s₂ : List (DAGResStep m)} {prev : List (PigeonholeTreeResolution.Clause m)}
    (h1 : dagStepsValid cnf prev s₁ = true)
    (h2 : dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂ = true) :
    dagStepsValid cnf prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at h1 ⊢; refine ⟨h1.1, ih h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private theorem dagResolveStep_valid {m : Nat} {cnf : PigeonholeTreeResolution.CNF m}
    {prev : List (PigeonholeTreeResolution.Clause m)} {v : Fin m} {iL iR : Nat}
    {cL cR : PigeonholeTreeResolution.Clause m}
    (hL : prev[iL]? = some cL) (hR : prev[iR]? = some cR)
    (hmL : (⟨v, true⟩ : PigeonholeTreeResolution.Lit m) ∈ cL)
    (hmR : (⟨v, false⟩ : PigeonholeTreeResolution.Lit m) ∈ cR) :
    let res := cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++ cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
    (DAGResStep.resolve v iL iR res).isValid cnf prev = true := by
  dsimp only [DAGResStep.isValid]; rw [hL, hR]
  simp only [decide_eq_true hmL, decide_eq_true hmR, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, true_and]
  refine ⟨fun lt hlt => ?_, fun lt hlt => ?_⟩
  · by_cases heq : lt = ⟨v, true⟩
    · exact Or.inl heq
    · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
  · by_cases heq : lt = ⟨v, false⟩
    · exact Or.inl heq
    · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))

private def appendDAGResolveOrReuse {m : Nat} (acc : List (DAGResStep m)) (v : Fin m)
    (iL iR : Nat) (hiL : iL < acc.length) (hiR : iR < acc.length) :
    List (DAGResStep m) × Nat :=
  let cL := (acc[iL]).clause
  let cR := (acc[iR]).clause
  if decide ((⟨v, true⟩ : PigeonholeTreeResolution.Lit m) ∈ cL) then
    if decide ((⟨v, false⟩ : PigeonholeTreeResolution.Lit m) ∈ cR) then
      let res := cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++ cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
      (acc ++ [.resolve v iL iR res], acc.length)
    else (acc, iR)
  else (acc, iL)

private theorem appendDAGResolveOrReuse_bounds {m : Nat} (acc : List (DAGResStep m)) (v : Fin m)
    (iL iR : Nat) (hiL : iL < acc.length) (hiR : iR < acc.length) :
    acc.length ≤ (appendDAGResolveOrReuse acc v iL iR hiL hiR).1.length ∧
    (appendDAGResolveOrReuse acc v iL iR hiL hiR).1.length ≤ acc.length + 1 := by
  dsimp only [appendDAGResolveOrReuse]
  split <;> [split <;> simp; simp]

private theorem appendDAGResolveOrReuse_spec {m : Nat} (cnf : PigeonholeTreeResolution.CNF m)
    (acc : List (DAGResStep m)) (hval : dagStepsValid cnf [] acc = true)
    (v : Fin m) (iL iR : Nat) (hiL : iL < acc.length) (hiR : iR < acc.length)
    (target : PigeonholeTreeResolution.Clause m)
    (hsubL : ∀ lt ∈ (acc[iL]).clause, lt = ⟨v, true⟩ ∨ lt ∈ target)
    (hsubR : ∀ lt ∈ (acc[iR]).clause, lt = ⟨v, false⟩ ∨ lt ∈ target) :
    let res := appendDAGResolveOrReuse acc v iL iR hiL hiR
    dagStepsValid cnf [] res.1 = true ∧ res.1.length ≤ acc.length + 1 ∧
    ∃ (hi : res.2 < res.1.length), (∀ j (h1 : j < acc.length) (h2 : j < res.1.length),
        (res.1[j]'h2).clause = (acc[j]'h1).clause) ∧
      (∀ lt ∈ (res.1[res.2]'hi).clause, lt ∈ target) := by
  dsimp only [appendDAGResolveOrReuse]
  by_cases hmL : (⟨v, true⟩ : PigeonholeTreeResolution.Lit m) ∈ (acc[iL]).clause
  · by_cases hmR : (⟨v, false⟩ : PigeonholeTreeResolution.Lit m) ∈ (acc[iR]).clause
    · simp only [decide_eq_true hmL, decide_eq_true hmR, ↓reduceIte]
      let cls := acc.map DAGResStep.clause; have hL_cls : cls[iL]? = some (acc[iL]).clause := by simp [cls, hiL]
      have hR_cls : cls[iR]? = some (acc[iR]).clause := by simp [cls, hiR]
      have hstepV : (DAGResStep.resolve v iL iR _).isValid cnf cls = true :=
        dagResolveStep_valid hL_cls hR_cls hmL hmR
      refine ⟨dagStepsValid_append hval (by simpa [cls, dagStepsValid] using hstepV),
        by simp, by simp, fun j hj _ => by simp [List.getElem_append_left hj], fun lt hlt => ?_⟩
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton,
        DAGResStep.clause, List.mem_append, List.mem_filter, decide_eq_true_eq] at hlt
      rcases hlt with ⟨h1, hne⟩ | ⟨h2, hne⟩
      · exact (hsubL lt h1).resolve_left hne
      · exact (hsubR lt h2).resolve_left hne
    · have hfR : decide ((⟨v, false⟩ : PigeonholeTreeResolution.Lit m) ∈ (acc[iR]).clause) = false :=
        decide_eq_false hmR
      rw [decide_eq_true hmL, hfR]
      refine ⟨hval, Nat.le_succ _, hiR, fun _ _ _ => rfl, fun lt hlt =>
        (hsubR lt hlt).resolve_left (fun heq => hmR (heq ▸ hlt))⟩
  · have hfL : decide ((⟨v, true⟩ : PigeonholeTreeResolution.Lit m) ∈ (acc[iL]).clause) = false :=
      decide_eq_false hmL
    rw [hfL]
    refine ⟨hval, Nat.le_succ _, hiL, fun _ _ _ => rfl, fun lt hlt =>
      (hsubL lt hlt).resolve_left (fun heq => hmL (heq ▸ hlt))⟩

private theorem qbfStepsValid_append {allow : Bool} {Φ : PCNF} {s₁ s₂ : List QBFResStep}
    {prev : List QClause} (h1 : qbfStepsValid allow Φ prev s₁ = true)
    (h2 : qbfStepsValid allow Φ (prev ++ s₁.map QBFResStep.clause) s₂ = true) :
    qbfStepsValid allow Φ prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons s ss ih =>
      simp only [List.cons_append, qbfStepsValid, Bool.and_eq_true] at h1 ⊢; refine ⟨h1.1, ih h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private theorem qbfStepsValid_getElem_valid {allow : Bool} {Φ : PCNF} {steps : List QBFResStep}
    {prev : List QClause} (hval : qbfStepsValid allow Φ prev steps = true)
    {j : Nat} (hj : j < steps.length) :
    (steps[j]).isValid allow Φ (prev ++ (steps.take j).map QBFResStep.clause) = true := by
  induction steps generalizing prev j with
  | nil => simp at hj
  | cons s ss ih =>
      simp only [qbfStepsValid, Bool.and_eq_true] at hval
      cases j with
      | zero => simpa using hval.1
      | succ j' =>
          simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons]
          have ih' := ih hval.2 (Nat.lt_of_succ_lt_succ hj)
          simpa only [List.append_assoc, List.singleton_append] using ih'

private theorem qbfStep_wf_local {allow : Bool} {Φ : PCNF} {prev : List QClause} {s : QBFResStep}
    (hp : ∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix)
    (hv : s.isValid allow Φ prev = true) :
    isNonTaut s.clause = true ∧ ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
  cases s with
  | axiomClause c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢; obtain ⟨hm, hnt⟩ := Bool.and_eq_true_iff.mp hv
      exact ⟨hnt, Φ.wf_matrix c (of_decide_eq_true hm)⟩
  | univRed u idx c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hv
      · cases hv
      · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
        exact ⟨hv.2, fun l hl => (hp c₀ (List.mem_of_getElem? hget)).2 l (hv.1.2 l hl).1⟩
  | resolve piv iL iR c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hv
      · cases hv
      · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hv
        · cases hv
        · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
          refine ⟨hv.2, fun l hl => ?_⟩
          rcases hv.1.2 l hl with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact (hp cL (List.mem_of_getElem? hL)).2 l h1
          · exact (hp cR (List.mem_of_getElem? hR)).2 l h2

private theorem qbfStepsValid_getElem_wf {allow : Bool} {Φ : PCNF} {steps : List QBFResStep}
    (hval : qbfStepsValid allow Φ [] steps = true) :
    ∀ j (hj : j < steps.length), isNonTaut (steps[j]).clause = true ∧
      ∀ l ∈ (steps[j]).clause, l.var ∈ prefixVars Φ.qprefix := by
  suffices hgen : ∀ (ss : List QBFResStep) (prev : List QClause),
      (∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) →
      qbfStepsValid allow Φ prev ss = true → ∀ j (hj : j < ss.length), isNonTaut (ss[j]).clause = true ∧
        ∀ l ∈ (ss[j]).clause, l.var ∈ prefixVars Φ.qprefix by
    exact hgen steps [] (fun _ h => by cases h) hval
  intro ss
  induction ss with
  | nil => intro _ _ _ j hj; simp at hj
  | cons s ss ih =>
      intro prev hpwf hv j hj; simp only [qbfStepsValid, Bool.and_eq_true] at hv
      have hswf := qbfStep_wf_local hpwf hv.1
      cases j with
      | zero => exact hswf
      | succ j' =>
          apply ih (prev ++ [s.clause]) _ hv.2 j' (Nat.lt_of_succ_lt_succ hj)
          intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hpwf d h1
          · obtain rfl := List.mem_singleton.mp h2; exact hswf

private theorem dagStepsValid_getElem_valid {m : Nat} {cnf : PigeonholeTreeResolution.CNF m}
    {steps : List (DAGResStep m)} {prev : List (PigeonholeTreeResolution.Clause m)}
    (hval : dagStepsValid cnf prev steps = true) {j : Nat} (hj : j < steps.length) :
    (steps[j]).isValid cnf (prev ++ (steps.take j).map DAGResStep.clause) = true := by
  induction steps generalizing prev j with
  | nil => simp at hj
  | cons s ss ih =>
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      cases j with
      | zero => simpa using hval.1
      | succ j' =>
          simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons]
          have ih' := ih hval.2 (Nat.lt_of_succ_lt_succ hj)
          simpa only [List.append_assoc, List.singleton_append] using ih'

private theorem isNonTaut_filter {c : QClause} (hnt : isNonTaut c = true) (p : QLit → Bool) :
    isNonTaut (c.filter p) = true := by
  cases ht : isTautology (c.filter p) with
  | false => simp [isNonTaut, ht]
  | true =>
      obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht; have hlc : l ∈ c := (List.mem_filter.mp hl).1
      have hcc : ({ var := l.var, sign := !l.sign } : QLit) ∈ c := (List.mem_filter.mp (of_decide_eq_true hcomp)).1
      exact False.elim (nonTaut_no_complementary hnt hlc hcc)

private theorem qresUnivRed_filter_valid {Φ : PCNF} {prev : List QClause} {u idx : Nat}
    {c₀ : QClause} (hget : prev[idx]? = some c₀) (hnt : isNonTaut c₀ = true)
    (hu : quantOf Φ.qprefix u = some .univ)
    (hlev : ∀ l ∈ c₀, quantOf Φ.qprefix l.var = some .exist → levelOf Φ.qprefix l.var < levelOf Φ.qprefix u) :
    (QBFResStep.univRed u idx (c₀.filter fun l => decide (l.var ≠ u))).isValid false Φ prev = true := by
  dsimp only [QBFResStep.isValid]; rw [hget]
  simp only [hu, beq_self_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, isNonTaut_filter hnt, and_true, true_and]
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, fun l hl => ?_⟩
  · by_cases hq : quantOf Φ.qprefix l.var = some .exist
    · exact Or.inr (hlev l hl hq)
    · simp [beq_false_of_ne hq]
  · by_cases heq : l.var = u
    · exact Or.inl heq
    · exact Or.inr (List.mem_filter.mpr ⟨hl, decide_eq_true heq⟩)
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hl; exact ⟨h1, decide_eq_true_eq.mp h2⟩

private theorem qresResolve_valid {Φ : PCNF} {prev : List QClause} {piv iL iR : Nat}
    {cL cR c : QClause} (hL : prev[iL]? = some cL) (hR : prev[iR]? = some cR)
    (hpiv : quantOf Φ.qprefix piv = some .exist)
    (hmL : ({ var := piv, sign := true } : QLit) ∈ cL)
    (hmR : ({ var := piv, sign := false } : QLit) ∈ cR)
    (hsL : ∀ l ∈ cL, l = ⟨piv, true⟩ ∨ l ∈ c)
    (hsR : ∀ l ∈ cR, l = ⟨piv, false⟩ ∨ l ∈ c)
    (hsub : ∀ l ∈ c, (l ∈ cL ∧ l ≠ ⟨piv, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨piv, false⟩))
    (hnt : isNonTaut c = true) :
    (QBFResStep.resolve piv iL iR c).isValid false Φ prev = true := by
  dsimp only [QBFResStep.isValid]; rw [hL, hR]
  simp only [Bool.false_eq_true, ↓reduceIte, hpiv, beq_self_eq_true, decide_eq_true hmL,
    decide_eq_true hmR, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    hnt, Bool.true_and, Bool.and_true]
  exact ⟨⟨hsL, hsR⟩, hsub⟩

private theorem qresResolve_filter_valid {Φ : PCNF} {prev : List QClause} {piv iL iR : Nat}
    {cL cR : QClause} (hL : prev[iL]? = some cL) (hR : prev[iR]? = some cR)
    (hpiv : quantOf Φ.qprefix piv = some .exist)
    (hmL : ({ var := piv, sign := true } : QLit) ∈ cL)
    (hmR : ({ var := piv, sign := false } : QLit) ∈ cR)
    (hnt : isNonTaut (cL.filter (fun l => decide (l ≠ ⟨piv, true⟩)) ++
      cR.filter (fun l => decide (l ≠ ⟨piv, false⟩))) = true) :
    (QBFResStep.resolve piv iL iR (cL.filter (fun l => decide (l ≠ ⟨piv, true⟩)) ++
      cR.filter (fun l => decide (l ≠ ⟨piv, false⟩)))).isValid false Φ prev = true := by
  refine qresResolve_valid hL hR hpiv hmL hmR (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_) hnt
  · by_cases heq : l = ⟨piv, true⟩
    · exact Or.inl heq
    · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hl, decide_eq_true heq⟩))
  · by_cases heq : l = ⟨piv, false⟩
    · exact Or.inl heq
    · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hl, decide_eq_true heq⟩))
  · rcases List.mem_append.mp hl with h1 | h2
    · obtain ⟨h1a, h1b⟩ := List.mem_filter.mp h1; exact Or.inl ⟨h1a, of_decide_eq_true h1b⟩
    · obtain ⟨h2a, h2b⟩ := List.mem_filter.mp h2; exact Or.inr ⟨h2a, of_decide_eq_true h2b⟩

private theorem option_getD_true_eq_some {o : Option Bool} (h : o.getD false = true) : o = some true := by
  cases o with | none => cases h | some b => cases b <;> first | rfl | cases h

private def hasExistLit (P : Prefix) (c : QClause) : Bool := c.any fun l => quantOf P l.var == some .exist

private def firstNoExistIdx (P : Prefix) : List QBFResStep → Nat → Nat
  | [], idx => idx
  | s :: ss, idx => if !(hasExistLit P s.clause) then idx else firstNoExistIdx P ss (idx + 1)

private theorem firstNoExistIdx_spec {P : Prefix} {steps : List QBFResStep}
    (hne : steps ≠ []) (hlast : (steps.getLast hne).clause = []) :
    firstNoExistIdx P steps 0 < steps.length ∧
    (∀ j, j < firstNoExistIdx P steps 0 → ∀ (hj : j < steps.length), hasExistLit P (steps[j]'hj).clause = true) ∧
    ∀ (hk0 : firstNoExistIdx P steps 0 < steps.length),
      hasExistLit P (steps[firstNoExistIdx P steps 0]'hk0).clause = false := by
  suffices hgen : ∀ (ss : List QBFResStep) (off : Nat) (hne' : ss ≠ []), (ss.getLast hne').clause = [] →
      off ≤ firstNoExistIdx P ss off ∧ firstNoExistIdx P ss off < off + ss.length ∧
      (∀ j, off ≤ j → j < firstNoExistIdx P ss off →
        ∀ (hj : j - off < ss.length), hasExistLit P (ss[j - off]'hj).clause = true) ∧
      ∀ (hk : firstNoExistIdx P ss off - off < ss.length),
        hasExistLit P (ss[firstNoExistIdx P ss off - off]'hk).clause = false by
    obtain ⟨_, hlt, hprev, hk⟩ := hgen steps 0 hne hlast; rw [Nat.zero_add] at hlt
    refine ⟨hlt, fun j hj hjl => ?_, fun hk0 => ?_⟩
    · have hp := hprev j (Nat.zero_le j) hj (by omega); simpa only [Nat.sub_zero] using hp
    · simpa only [Nat.sub_zero] using hk (by omega)
  intro ss
  induction ss with
  | nil => intro off hne'; exact False.elim (hne' rfl)
  | cons s ss ih =>
      intro off _ hlast'; dsimp only [firstNoExistIdx]
      cases hex : hasExistLit P s.clause
      · simp only [Bool.not_false, ↓reduceIte, List.length_cons]
        refine ⟨Nat.le_refl _, by omega, fun j hj1 hj2 => by omega, fun _ => ?_⟩
        simpa only [Nat.sub_self, List.getElem_cons_zero] using hex
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hss_ne : ss ≠ [] := by
          intro he; subst he; simp only [List.getLast_singleton] at hlast'; rw [hlast'] at hex
          simp [hasExistLit] at hex
        have hlast_ss : (ss.getLast hss_ne).clause = [] := by simpa only [List.getLast_cons hss_ne] using hlast'
        obtain ⟨hle, hlt, hprev, hk⟩ := ih (off + 1) hss_ne hlast_ss
        refine ⟨by omega, by omega, fun j hj1 hj2 hj => ?_, fun hk' => ?_⟩
        · by_cases hj0 : j = off
          · subst hj0; simpa only [Nat.sub_self, List.getElem_cons_zero] using hex
          · have h1 : j - off = (j - (off + 1)) + 1 := by omega
            simp only [h1, List.getElem_cons_succ]; exact hprev j (by omega) hj2 (by omega)
        · have hsub : firstNoExistIdx P ss (off + 1) - off =
              (firstNoExistIdx P ss (off + 1) - (off + 1)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]; exact hk (by omega)

private def isOuterUniv (P : Prefix) (splitLev v : Nat) : Bool :=
  (quantOf P v == some .univ) && decide (levelOf P v < splitLev)

private def pi3StepBuild (P : Prefix) {annVars : List AnnVar} (Φ : PCNF) (splitLev : Nat)
    (u₁Map : List (Nat × Bool)) (S : List QBFResStep) (j : Nat)
    (acc : List (DAGResStep annVars.length)) (idxMap : List (Option Nat)) :
    List (DAGResStep annVars.length) × List (Option Nat) :=
  if hjk : j < S.length then
    let st := S[j]
    let u₁OK := st.clause.all fun l =>
      if isOuterUniv P splitLev l.var then !(lookupUAssign u₁Map l.var == l.sign) else true
    if !u₁OK then (acc, idxMap ++ [none])
    else
      match st with
      | .axiomClause c =>
          let uMap := u₁Map ++ falsifyUClausePred P (fun v => decide (splitLev ≤ levelOf P v)) c
          match expandAxiom Φ annVars (c, uMap) with
          | some ec => (acc ++ [.axiomClause ec], idxMap ++ [some acc.length])
          | none => (acc, idxMap ++ [none])
      | .univRed _ pIdx _ =>
          match idxMap[pIdx]? with
          | some (some outIdx) => (acc, idxMap ++ [some outIdx])
          | _ => (acc, idxMap ++ [none])
      | .resolve piv iL iR _ =>
          match idxMap[iL]?, idxMap[iR]? with
          | some (some oL), some (some oR) =>
              if hoL : oL < acc.length then
                if hoR : oR < acc.length then
                  match indexOfAnnVar? annVars (annotOf P piv u₁Map) with
                  | some av =>
                      let res := appendDAGResolveOrReuse acc av oL oR hoL hoR
                      (res.1, idxMap ++ [some res.2])
                  | none => (acc, idxMap ++ [none])
                else (acc, idxMap ++ [none])
              else (acc, idxMap ++ [none])
          | _, _ => (acc, idxMap ++ [none])
  else (acc, idxMap)

private def pi3RunLoop (P : Prefix) {annVars : List AnnVar} (Φ : PCNF) (splitLev : Nat)
    (u₁Map : List (Nat × Bool)) (S : List QBFResStep) :
    Nat → List (DAGResStep annVars.length) × List (Option Nat)
  | 0 => ([], [])
  | j + 1 => let prev := pi3RunLoop P Φ splitLev u₁Map S j; pi3StepBuild P Φ splitLev u₁Map S j prev.1 prev.2

private theorem pi3_findIdx_exist {U₁ X U₂ : Prefix} (hU1 : IsUnivPrefix U₁)
    (hX : IsExistPrefix X) (hU2 : IsUnivPrefix U₂) :
    (U₁ ++ X ++ U₂).findIdx (fun p => p.1 == .exist) =
      if X.isEmpty then U₁.length + U₂.length else U₁.length := by
  have hn1 : ∀ p ∈ U₁, (p.1 == .exist) = false := fun p hp => by rw [hU1 p hp]; rfl
  have hn2 : ∀ p ∈ U₂, (p.1 == .exist) = false := fun p hp => by rw [hU2 p hp]; rfl
  rw [List.append_assoc, List.findIdx_append, List.findIdx_eq_length.mpr fun p hp => by simp [hn1 p hp]]
  cases X with
  | nil =>
      simp only [List.nil_append, List.isEmpty_nil, ↓reduceIte]
      rw [List.findIdx_eq_length.mpr fun p hp => by simp [hn2 p hp], Nat.add_comm]; simp
  | cons hx xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      have hhd : (hx.1 == .exist) = true := by rw [hX hx List.mem_cons_self]; rfl
      simp [List.findIdx_cons, hhd]

private theorem pi3_isPi3_splitLev {P : Prefix} (hPi3 : IsPi3 P) (hnd : (prefixVars P).Nodup) :
    let splitLev := P.findIdx (fun p => p.1 == .exist)
    (∀ u, quantOf P u = some .univ → levelOf P u < splitLev →
      ∀ x, quantOf P x = some .exist → levelOf P u < levelOf P x) ∧
    (∀ u, quantOf P u = some .univ → splitLev ≤ levelOf P u →
      ∀ x, quantOf P x = some .exist → levelOf P x < levelOf P u) := by
  classical
  obtain ⟨U₁, X, U₂, rfl, hU1, hX, hU2⟩ := hPi3; obtain ⟨hp1, hpX, hp2⟩ := prefix_split3_props rfl hnd hU1 hX hU2
  dsimp only; rw [pi3_findIdx_exist hU1 hX hU2]; constructor
  · intro u hu hlt x hx
    have hx_mem : x ∈ prefixVars (U₁ ++ X ++ U₂) := mem_vars_of_quantOf_eq_some hx
    simp only [prefixVars, List.map_append, List.mem_append] at hx_mem
    rcases hx_mem with (h1 | h2) | h3
    · have := (hp1 x h1).1; rw [hx] at this; cases this
    · have hx_ne : X.isEmpty = false := by cases X with | nil => cases h2 | cons _ _ => rfl
      simp only [hx_ne, Bool.false_eq_true, ↓reduceIte] at hlt; have hxb := (hpX x h2).2.1; omega
    · have := (hp2 x h3).1; rw [hx] at this; cases this
  · intro u hu hle x hx
    have hu_mem : u ∈ prefixVars (U₁ ++ X ++ U₂) := mem_vars_of_quantOf_eq_some hu
    have hx_mem : x ∈ prefixVars (U₁ ++ X ++ U₂) := mem_vars_of_quantOf_eq_some hx
    simp only [prefixVars, List.map_append, List.mem_append] at hu_mem hx_mem
    rcases hx_mem with (h1 | h2) | h3
    · have := (hp1 x h1).1; rw [hx] at this; cases this
    · have hx_ne : X.isEmpty = false := by cases X with | nil => cases h2 | cons _ _ => rfl
      simp only [hx_ne, Bool.false_eq_true, ↓reduceIte] at hle
      rcases hu_mem with (hu1 | hu2) | hu3
      · have := (hp1 u hu1).2; omega
      · have := (hpX u hu2).1; rw [hu] at this; cases this
      · have := (hp2 u hu3).2; have := (hpX x h2).2.2; omega
    · have := (hp2 x h3).1; rw [hx] at this; cases this

private theorem pi3StepBuild_len_step (P : Prefix) {annVars : List AnnVar} (Φ : PCNF)
    (splitLev : Nat) (u₁Map : List (Nat × Bool)) (S : List QBFResStep) (j : Nat)
    (acc : List (DAGResStep annVars.length)) (idxMap : List (Option Nat)) :
    let res := pi3StepBuild P Φ splitLev u₁Map S j acc idxMap
    res.1.length ≤ acc.length + 1 ∧ res.2.length = (if j < S.length then idxMap.length + 1 else idxMap.length) ∧
    (∀ o, j = idxMap.length → res.2[j]? = some (some o) → o + 1 = res.1.length ∨ res.1.length = acc.length) := by
  dsimp only [pi3StepBuild]
  by_cases hjk : j < S.length
  · simp only [hjk, ↓reduceDIte]
    cases hall : (S[j].clause.all fun l =>
        if isOuterUniv P splitLev l.var then !(lookupUAssign u₁Map l.var == l.sign) else true)
    · simp only [Bool.not_false, ↓reduceIte]
      exact ⟨Nat.le_succ _, by simp, fun o heq ho => by
        rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ho; cases ho⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hst : S[j] with
      | axiomClause c =>
          dsimp only
          cases expandAxiom Φ annVars (c, u₁Map ++
              falsifyUClausePred P (fun v => decide (splitLev ≤ levelOf P v)) c) with
          | none => exact ⟨Nat.le_succ _, by simp, fun _ _ _ => Or.inr rfl⟩
          | some ec =>
              refine ⟨by simp, by simp, fun o heq ho => Or.inl ?_⟩
              rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at ho; cases ho; simp
      | univRed _ pIdx _ =>
          dsimp only; rcases idxMap[pIdx]? with _ | (_ | _) <;> exact ⟨Nat.le_succ _, by simp, by simp⟩
      | resolve piv iL iR _ =>
          dsimp only
          rcases idxMap[iL]? with _ | (_ | oL) <;> try exact ⟨Nat.le_succ _, by simp, by simp⟩
          rcases idxMap[iR]? with _ | (_ | oR) <;> try exact ⟨Nat.le_succ _, by simp, by simp⟩
          by_cases hoL : oL < acc.length <;> simp only [hoL, ↓reduceDIte] <;>
            try exact ⟨Nat.le_succ _, by simp, by simp⟩
          by_cases hoR : oR < acc.length <;> simp only [hoR, ↓reduceDIte] <;>
            try exact ⟨Nat.le_succ _, by simp, by simp⟩
          rcases indexOfAnnVar? annVars (annotOf P piv u₁Map) with _ | av
          · exact ⟨Nat.le_succ _, by simp, by simp⟩
          · dsimp only [appendDAGResolveOrReuse]
            by_cases h1 : (⟨av, true⟩ : PigeonholeTreeResolution.Lit annVars.length) ∈ (acc[oL]).clause
            · by_cases h2 : (⟨av, false⟩ : PigeonholeTreeResolution.Lit annVars.length) ∈ (acc[oR]).clause
              · simp only [h1, h2, decide_true, ↓reduceIte]
                refine ⟨by simp, by simp, fun o heq ho => Or.inl ?_⟩
                rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at ho; cases ho; simp
              · simp only [h1, h2, decide_true, decide_false, ↓reduceIte]
                exact ⟨Nat.le_succ _, by simp, by simp⟩
            · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨Nat.le_succ _, by simp, by simp⟩
  · simp only [hjk, ↓reduceDIte]; exact ⟨Nat.le_succ _, by simp, fun _ _ _ => by simp⟩

private theorem qbfPredClause_eq {S : List QBFResStep} {m' i : Nat} {c₀ : QClause} (hm : m' < S.length)
    (hget : getOpt (([] : List QClause) ++ (S.take m').map QBFResStep.clause) i = some c₀) :
    ∃ (_ : i < m') (hiS : i < S.length), c₀ = (S[i]'hiS).clause := by
  dsimp only [getOpt] at hget; rw [List.nil_append, List.getElem?_eq_some_iff] at hget; obtain ⟨hl, he⟩ := hget
  have hi : i < m' := by rw [List.length_map, List.length_take] at hl; omega
  have hiS : i < S.length := by omega
  exact ⟨hi, hiS, by rw [← he, List.getElem_map, List.getElem_take]⟩

private theorem dagPredClause_eq {m : Nat} {steps : List (DAGResStep m)} {m' i : Nat}
    {c₀ : PigeonholeTreeResolution.Clause m} (hi : i < m') (hm : m' < steps.length)
    (hget : getOpt (([] : List _) ++ (steps.take m').map DAGResStep.clause) i = some c₀) :
    c₀ = (steps[i]'(Nat.lt_trans hi hm)).clause := by
  dsimp only [getOpt] at hget; rw [List.nil_append, List.getElem?_eq_some_iff] at hget
  obtain ⟨_, he⟩ := hget; rw [← he, List.getElem_map, List.getElem_take]

private theorem qbf_valid_univRed_preds {Φ : PCNF} {S : List QBFResStep} {m' u pIdx : Nat} {c : QClause}
    (hm : m' < S.length) (hst : S[m']'hm = .univRed u pIdx c)
    (hval : (S[m']'hm).isValid false Φ ([] ++ (S.take m').map QBFResStep.clause) = true) :
    ∃ (_hp : pIdx < m') (hpS : pIdx < S.length), quantOf Φ.qprefix u = some .univ ∧
      (∀ l ∈ (S[pIdx]'hpS).clause,
        quantOf Φ.qprefix l.var ≠ some .exist ∨ levelOf Φ.qprefix l.var < levelOf Φ.qprefix u) ∧
      (∀ l ∈ (S[pIdx]'hpS).clause, l.var = u ∨ l ∈ c) ∧
      (∀ l ∈ c, l ∈ (S[pIdx]'hpS).clause ∧ l.var ≠ u) := by
  rw [hst] at hval; dsimp only [QBFResStep.isValid] at hval
  let ps := ([] : List QClause) ++ (S.take m').map QBFResStep.clause
  cases hget : ps[pIdx]? with
  | none => dsimp only [ps] at hget; rw [hget] at hval; cases hval
  | some c₀ =>
      dsimp only [ps] at hget; rw [hget] at hval; obtain ⟨hp, hpS, rfl⟩ := qbfPredClause_eq hm hget
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hval
      exact ⟨hp, hpS, hval.1.1.1.1, fun l hl => by
        rcases hval.1.1.1.2 l hl with h1 | h2
        · exact Or.inl (by simpa using h1)
        · exact Or.inr h2,
        hval.1.1.2, hval.1.2⟩

private theorem qbf_valid_resolve_preds {Φ : PCNF} {S : List QBFResStep} {m' piv iL iR : Nat} {c : QClause}
    (hm : m' < S.length) (hst : S[m']'hm = .resolve piv iL iR c)
    (hval : (S[m']'hm).isValid false Φ ([] ++ (S.take m').map QBFResStep.clause) = true) :
    ∃ (_hiL : iL < m') (hiLS : iL < S.length) (_hiR : iR < m') (hiRS : iR < S.length),
      quantOf Φ.qprefix piv = some .exist ∧
      (∀ l ∈ (S[iL]'hiLS).clause, l = ⟨piv, true⟩ ∨ l ∈ c) ∧
      (∀ l ∈ (S[iR]'hiRS).clause, l = ⟨piv, false⟩ ∨ l ∈ c) := by
  rw [hst] at hval; dsimp only [QBFResStep.isValid] at hval
  let ps := ([] : List QClause) ++ (S.take m').map QBFResStep.clause
  cases hL : ps[iL]? with
  | none => dsimp only [ps] at hL; rw [hL] at hval; cases hval
  | some cL =>
      dsimp only [ps] at hL; rw [hL] at hval
      cases hR : ps[iR]? with
      | none => dsimp only [ps] at hR; rw [hR] at hval; cases hval
      | some cR =>
          dsimp only [ps] at hR; rw [hR] at hval
          obtain ⟨hiL, hiLS, rfl⟩ := qbfPredClause_eq hm hL; obtain ⟨hiR, hiRS, rfl⟩ := qbfPredClause_eq hm hR
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hval
          obtain ⟨⟨⟨⟨⟨⟨hpiv, _⟩, _⟩, hsubL⟩, hsubR⟩, _⟩, _⟩ := hval
          exact ⟨hiL, hiLS, hiR, hiRS, by simpa only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] using hpiv,
            hsubL, hsubR⟩

private theorem dag_valid_weaken_preds {m : Nat} {cnf : PigeonholeTreeResolution.CNF m}
    {steps : List (DAGResStep m)} {m' idx : Nat} {c : PigeonholeTreeResolution.Clause m}
    (hi : idx < m') (hm : m' < steps.length) (hst : steps[m']'hm = .weaken idx c)
    (hvm : (steps[m']'hm).isValid cnf ([] ++ (steps.take m').map DAGResStep.clause) = true) :
    ∀ lt ∈ (steps[idx]'(Nat.lt_trans hi hm)).clause, lt ∈ c := by
  rw [hst] at hvm; dsimp only [DAGResStep.isValid] at hvm
  let ps := ([] : List (PigeonholeTreeResolution.Clause m)) ++ (steps.take m').map DAGResStep.clause
  cases hget : ps[idx]? with
  | none => dsimp only [ps] at hget; rw [hget] at hvm; cases hvm
  | some c₀ =>
      dsimp only [ps] at hget; rw [hget] at hvm; rw [← dagPredClause_eq hi hm hget]
      exact fun lt hlt => of_decide_eq_true (List.all_eq_true.mp hvm lt hlt)

private theorem dag_valid_resolve_preds {m : Nat} {cnf : PigeonholeTreeResolution.CNF m}
    {steps : List (DAGResStep m)} {m' iL iR : Nat} {v : Fin m} {c : PigeonholeTreeResolution.Clause m}
    (hiL : iL < m') (hiR : iR < m') (hm : m' < steps.length) (hst : steps[m']'hm = .resolve v iL iR c)
    (hvm : (steps[m']'hm).isValid cnf ([] ++ (steps.take m').map DAGResStep.clause) = true) :
    (∀ lt ∈ (steps[iL]'(Nat.lt_trans hiL hm)).clause, lt = ⟨v, true⟩ ∨ lt ∈ c) ∧
    (∀ lt ∈ (steps[iR]'(Nat.lt_trans hiR hm)).clause, lt = ⟨v, false⟩ ∨ lt ∈ c) := by
  rw [hst] at hvm; dsimp only [DAGResStep.isValid] at hvm
  let ps := ([] : List (PigeonholeTreeResolution.Clause m)) ++ (steps.take m').map DAGResStep.clause
  cases hL : ps[iL]? with
  | none => dsimp only [ps] at hL; rw [hL] at hvm; cases hvm
  | some cL =>
      dsimp only [ps] at hL; rw [hL] at hvm
      cases hR : ps[iR]? with
      | none => dsimp only [ps] at hR; rw [hR] at hvm; cases hvm
      | some cR =>
          dsimp only [ps] at hR; rw [hR] at hvm
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hvm
          obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hvm
          exact ⟨dagPredClause_eq hiL hm hL ▸ hsubL, dagPredClause_eq hiR hm hR ▸ hsubR⟩

private theorem dagTargetSubSide {P : Prefix} {annVars : List AnnVar} (hnd : annVars.Nodup)
    {uMapT uMapS : List (Nat × Bool)} {piv : Nat} {av : Fin annVars.length}
    (hav : annVars[av.val] = annotOf P piv uMapS)
    {dSide : PigeonholeTreeResolution.Clause annVars.length} {cSide c : QClause} {sgn : Bool}
    (hsp : ∀ lt ∈ dSide, ∃ l ∈ cSide, quantOf P l.var = some .exist ∧
      annVars[lt.var.val] = annotOf P l.var uMapS ∧ lt.sign = l.sign)
    (hss : ∀ l ∈ cSide, l = ⟨piv, sgn⟩ ∨ l ∈ c)
    (hmem : ∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMapT ∈ annVars)
    (hannot : ∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMapS = annotOf P l.var uMapT) :
    ∀ lt ∈ dSide, lt = ⟨av, sgn⟩ ∨ lt ∈ c.filterMap (fun l =>
      if quantOf P l.var == some .exist then
        (indexOfAnnVar? annVars (annotOf P l.var uMapT)).map fun kv => ⟨kv, l.sign⟩
      else none) := by
  intro lt hlt; obtain ⟨l, hl, hql, ha, hs⟩ := hsp lt hlt
  rcases hss l hl with rfl | hlc
  · left
    have hv_eq : lt.var = av := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (ha.trans hav.symm))
    cases lt; dsimp only at hv_eq hs; subst hv_eq; subst hs; rfl
  · right
    obtain ⟨kv, hkv⟩ := indexOfAnnVar?_eq_some_of_mem (hmem l hlc hql); refine List.mem_filterMap.mpr ⟨l, hlc, ?_⟩
    simp only [hql, beq_self_eq_true, ↓reduceIte, hkv, Option.map_some, Option.some.injEq]
    have hv_eq : lt.var = kv := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp
      ((ha.trans (hannot l hlc hql)).trans (indexOfAnnVar?_getElem hkv).symm))
    cases lt; dsimp only at hv_eq hs; subst hv_eq; subst hs; rfl

private theorem dagTarget_mem_spec {P : Prefix} {annVars : List AnnVar} {uMap : List (Nat × Bool)}
    {c : QClause} {lt : PigeonholeTreeResolution.Lit annVars.length}
    (hlt : lt ∈ c.filterMap (fun l =>
      if quantOf P l.var == some .exist then
        (indexOfAnnVar? annVars (annotOf P l.var uMap)).map fun kv => ⟨kv, l.sign⟩
      else none)) :
    ∃ l ∈ c, quantOf P l.var = some .exist ∧ annVars[lt.var.val] = annotOf P l.var uMap ∧ lt.sign = l.sign := by
  obtain ⟨l, hlc, hrl⟩ := List.mem_filterMap.mp hlt
  by_cases hql : quantOf P l.var = some .exist
  · simp only [hql, beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hrl
    obtain ⟨kv, hkv, heql⟩ := hrl; subst heql; exact ⟨l, hlc, hql, indexOfAnnVar?_getElem hkv, rfl⟩
  · simp [beq_false_of_ne hql] at hrl

private theorem qbfStepsValid_take {allow : Bool} {Φ : PCNF} {steps : List QBFResStep} (n : Nat)
    (hv : qbfStepsValid allow Φ [] steps = true) :
    qbfStepsValid allow Φ [] (steps.take n) = true := by
  suffices hgen : ∀ (prev : List QClause) (ss : List QBFResStep) (m : Nat),
      qbfStepsValid allow Φ prev ss = true → qbfStepsValid allow Φ prev (ss.take m) = true from
    hgen [] steps n hv
  intro prev ss
  induction ss generalizing prev with
  | nil => intro _ _; simp [qbfStepsValid]
  | cons s ss ih =>
      intro m hv'
      cases m with
      | zero => simp [qbfStepsValid]
      | succ m' =>
          simp only [List.take_succ_cons, qbfStepsValid, Bool.and_eq_true] at hv' ⊢
          exact ⟨hv'.1, ih (prev ++ [s.clause]) m' hv'.2⟩

private theorem pair_mem_of_quantOf {P : Prefix} {q : Quant} {u : Nat} (h : quantOf P u = some q) : (q, u) ∈ P := by
  induction P with
  | nil => cases h
  | cons hd rest ih =>
      rcases hd with ⟨q', w'⟩
      dsimp only [quantOf] at h
      by_cases huw : u = w'
      · subst huw; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · simp only [huw, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem mem_precUnivVars_iff {P : Prefix} (hnd : (prefixVars P).Nodup) {x u : Nat} :
    u ∈ precUnivVars P x ↔ quantOf P u = some .univ ∧ levelOf P u < levelOf P x := by
  dsimp only [precUnivVars]; rw [List.mem_map]
  constructor
  · rintro ⟨⟨q, w⟩, hmem, rfl⟩
    obtain ⟨hp_in, hcond⟩ := List.mem_filter.mp hmem; obtain ⟨hq_eq, hlt⟩ := Bool.and_eq_true_iff.mp hcond
    have hq_u : q = .univ := eq_of_beq hq_eq; subst hq_u; refine ⟨?_, of_decide_eq_true hlt⟩; clear * - hp_in hnd
    induction P with
    | nil => cases hp_in
    | cons hd rest ih =>
        obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hp_in with rfl | hrest
        · simp only [quantOf, ↓reduceIte]
        · have hne : w ≠ hd.2 := fun heq => hw_nin (heq ▸ List.mem_map_of_mem hrest)
          simp only [quantOf, hne, ↓reduceIte]; exact ih hrest_nd hrest
  · rintro ⟨hqu, hlt⟩
    exact ⟨(.univ, u),
      List.mem_filter.mpr ⟨pair_mem_of_quantOf hqu, Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hlt⟩⟩, rfl⟩

private def pi3StepOK (P : Prefix) (annVars : List AnnVar) (splitLev : Nat)
    (u₁Map : List (Nat × Bool)) (S : List QBFResStep)
    (r : List (DAGResStep annVars.length) × List (Option Nat)) (j : Nat) : Prop :=
  ∀ (hjl : j < S.length), (S[j]'hjl).clause.all (fun l =>
      if isOuterUniv P splitLev l.var then !(lookupUAssign u₁Map l.var == l.sign) else true) = true →
    ∃ oi, r.2[j]? = some (some oi) ∧ ∃ (hoi : oi < r.1.length), ∀ lt ∈ (r.1[oi]'hoi).clause, ∃ l ∈ (S[j]'hjl).clause,
            quantOf P l.var = some .exist ∧ annVars[lt.var.val] = annotOf P l.var u₁Map ∧ lt.sign = l.sign

private theorem mem_append_singleton_clause {m : Nat} {xs : List (DAGResStep m)}
    {s : DAGResStep m} {lt : PigeonholeTreeResolution.Lit m}
    {ys : List (DAGResStep m)} (hys : ys = xs ++ [s])
    {h : xs.length < ys.length} (hlt : lt ∈ (ys[xs.length]'h).clause) :
    lt ∈ s.clause := by
  subst hys; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton] at hlt
  exact hlt

private theorem pi3RunLoop_inv {Φ : PCNF} (hPi3 : IsPi3 Φ.qprefix) (π : QResProof Φ) (u₁Map : List (Nat × Bool))
    (hu₁_lt : ∀ p ∈ u₁Map, levelOf Φ.qprefix p.1 < Φ.qprefix.findIdx (fun p => p.1 == .exist))
    (annVars : List AnnVar)
    (hnd_ann : annVars.Nodup)
    (hmem_ann : ∀ {x}, quantOf Φ.qprefix x = some .exist → annotOf Φ.qprefix x u₁Map ∈ annVars)
    (insts : List (QClause × List (Nat × Bool)))
    (hinsts : ∀ c ∈ Φ.matrix, (c, u₁Map ++ falsifyUClausePred Φ.qprefix
        (fun v => decide (Φ.qprefix.findIdx (fun p => p.1 == .exist) ≤ levelOf Φ.qprefix v)) c) ∈
      insts) :
    ∀ m ≤ firstNoExistIdx Φ.qprefix π.steps 0 + 1,
      let r := pi3RunLoop Φ.qprefix Φ
        (Φ.qprefix.findIdx (fun p => p.1 == .exist)) u₁Map π.steps m
      r.2.length = m ∧ dagStepsValid (expandedCNF Φ annVars insts) [] r.1 = true ∧ r.1.length ≤ m ∧
      (∀ j < m, pi3StepOK Φ.qprefix annVars (Φ.qprefix.findIdx (fun p => p.1 == .exist)) u₁Map π.steps r j) := by
  intro m
  let P := Φ.qprefix
  let S := π.steps
  let k0 := firstNoExistIdx P S 0
  let splitLev := P.findIdx (fun p => p.1 == .exist)
  let F := expandedCNF Φ annVars insts
  have hk0_spec := firstNoExistIdx_spec (P := P) π.nonempty π.last_nil
  have hsplit_props := pi3_isPi3_splitLev hPi3 Φ.wf_prefix
  induction m with
  | zero =>
      intro _; dsimp only [pi3RunLoop]; exact ⟨rfl, rfl, Nat.le_refl 0, fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ m' ih =>
      intro hm'; obtain ⟨hlen, hv, hsz, hmem⟩ := ih (by omega)
      let prev := @pi3RunLoop P annVars Φ splitLev u₁Map S m'; dsimp only [pi3RunLoop]
      have hm_lt : m' < S.length := by
        have hlt_k0 : k0 < S.length := hk0_spec.1; dsimp only [k0, P, S] at hm' hlt_k0 ⊢; omega
      dsimp only [pi3StepBuild]; rw [dite_eq_left_of_eq_true (eq_true hm_lt)]
      have hwfm := qbfStepsValid_getElem_wf π.valid m' hm_lt; have hvalm := qbfStepsValid_getElem_valid π.valid hm_lt
      by_cases huok : (S[m']'hm_lt).clause.all (fun l =>
          if isOuterUniv P splitLev l.var then !(lookupUAssign u₁Map l.var == l.sign) else true) = true
      · have huok' : ((π.steps[m']'hm_lt).clause.all fun l =>
            if isOuterUniv Φ.qprefix (Φ.qprefix.findIdx (fun p => p.1 == .exist)) l.var then
              !(lookupUAssign u₁Map l.var == l.sign) else true) = true := huok
        simp only [huok', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hst : (S[m']'hm_lt) with
        | axiomClause c =>
            dsimp only; have hst_cl : (S[m']'hm_lt).clause = c := (by rw [hst]; rfl); rw [hst] at hvalm hwfm
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvalm hwfm
            obtain ⟨hc_mem, hc_nt⟩ := Bool.and_eq_true_iff.mp hvalm
            have hc_in : c ∈ Φ.matrix := of_decide_eq_true hc_mem
            let u₂Map := falsifyUClausePred P (fun v => decide (splitLev ≤ levelOf P v)) c; let uMap := u₁Map ++ u₂Map
            have hdisj2 : ∀ v, levelOf P v < splitLev → ∀ p ∈ u₂Map, p.1 ≠ v := fun v hv p hp heq => by
              have hge := of_decide_eq_true (mem_falsifyUClausePred_vars hp).2
              dsimp only [P, splitLev] at hge hv; rw [heq] at hge; omega
            have hmap_lt : ∀ v, levelOf P v < splitLev → lookupUAssign uMap v = lookupUAssign u₁Map v := fun v hv => by
              by_cases hex1 : ∃ p ∈ u₁Map, p.1 = v
              · exact lookupUAssign_append_left hex1
              · rw [lookupUAssign_append_right (fun p hp heq => hex1 ⟨p, hp, heq⟩),
                  lookupUAssign_none_false (hdisj2 v hv),
                  lookupUAssign_none_false (fun p hp heq => hex1 ⟨p, hp, heq⟩)]
            have hu_f : univLitsFalsified P c uMap = true := univLitsFalsified_iff.mpr fun l hl hql => by
              by_cases hlv : levelOf P l.var < splitLev
              · have hok := List.all_eq_true.mp huok l (hst_cl ▸ hl)
                simp only [isOuterUniv, hql, beq_self_eq_true, Bool.true_and,
                  decide_eq_true hlv, ↓reduceIte, Bool.not_eq_true'] at hok
                rw [hmap_lt l.var hlv]
                cases h1 : lookupUAssign u₁Map l.var <;> cases h2 : l.sign <;> simp_all
              · have hge : splitLev ≤ levelOf P l.var := by omega
                have hdisj1 : ∀ p ∈ u₁Map, p.1 ≠ l.var := fun p hp heq => by
                  have hlt := hu₁_lt p hp; dsimp only [P, splitLev] at hge; rw [heq] at hlt; omega
                rw [lookupUAssign_append_right hdisj1,
                  lookupUAssign_falsifyUClausePred hc_nt hl hql (decide_eq_true hge)]
            have hannot_eq : ∀ {x : Nat}, quantOf P x = some .exist → annotOf P x uMap = annotOf P x u₁Map := by
              intro x hqx; dsimp only [annotOf]; congr 1; apply List.map_congr_left; intro u hu
              have ⟨hqu, _⟩ := (mem_precUnivVars_iff Φ.wf_prefix).mp hu
              have hu_lt : levelOf P u < splitLev := by
                by_contra hge
                have hle_u : Φ.qprefix.findIdx (fun p => p.1 == .exist) ≤ levelOf Φ.qprefix u := by
                  dsimp only [P, splitLev] at hge; omega
                have hgt_x := hsplit_props.2 u hqu hle_u x hqx
                have hxu := (mem_precUnivVars_iff Φ.wf_prefix).mp hu; omega
              exact congrArg (Prod.mk u) (hmap_lt u hu_lt)
            have hmem_c : ∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMap ∈ annVars :=
              fun l _ hql => hannot_eq hql ▸ hmem_ann hql
            obtain ⟨ec, hec, hec_iff⟩ := expandExistLits_spec hnd_ann hmem_c
            have hax : expandAxiom Φ annVars (c, uMap) = some ec := by
              dsimp only [expandAxiom]; rw [decide_eq_true hc_in, hu_f]; exact hec
            have hec_in : ec ∈ F := List.mem_filterMap.mpr ⟨(c, uMap), hinsts c hc_in, hax⟩
            have hval_next : dagStepsValid F [] (prev.1 ++ [.axiomClause ec]) = true := dagStepsValid_append hv (by
                simpa only [List.nil_append, dagStepsValid, DAGResStep.isValid, Bool.and_true, F]
                  using decide_eq_true hec_in)
            rw [hax]; dsimp only; refine ⟨by simp [hlen], hval_next, by simp; omega, fun j hj => ?_⟩
            by_cases hjm : j = m'
            · intro hjl _; subst hjm
              refine ⟨prev.1.length, getElem?_append_singleton_self hlen,
                show prev.1.length < (prev.1 ++ [DAGResStep.axiomClause ec]).length from by
                  dsimp only [prev, P, S, splitLev]; simp, fun lt hlt => ?_⟩
              have hlt' := mem_append_singleton_clause rfl hlt; obtain ⟨l, hl, hql, ha, hs⟩ := (hec_iff lt).mp hlt'
              exact ⟨l, by have : (π.steps[j]'hjl).clause = c := hst_cl; rw [this]; exact hl, hql,
                hannot_eq hql ▸ ha, hs⟩
            · intro hjl hju; obtain ⟨oi, hoi_eq, hoi_lt, hoi_spec⟩ := hmem j (by omega) hjl hju
              refine ⟨oi, by rw [List.getElem?_append_left (by omega)]; exact hoi_eq,
                Nat.lt_trans hoi_lt (by dsimp only [prev, P, S, splitLev]; simp), fun lt hlt => ?_⟩
              rw [List.getElem_append_left hoi_lt] at hlt; exact hoi_spec lt hlt
        | univRed u pIdx c =>
            dsimp only; have hst_cl : (S[m']'hm_lt).clause = c := (by rw [hst]; rfl)
            obtain ⟨hp_lt, hp_ltS, hu_univ, hlev, hc₀_sub, _⟩ := qbf_valid_univRed_preds hm_lt hst hvalm
            have hu_not_outer : isOuterUniv P splitLev u = false := by
              have hp_k0 : pIdx < firstNoExistIdx P π.steps 0 := by dsimp only [k0, P, S] at hm' ⊢; omega
              obtain ⟨lx, hlx, hqlx⟩ := List.any_eq_true.mp (hk0_spec.2.1 pIdx hp_k0 hp_ltS)
              have hlt : levelOf Φ.qprefix lx.var < levelOf Φ.qprefix u :=
                (hlev lx hlx).resolve_left fun h =>
                  h (by have h1 : quantOf P lx.var = some .exist := eq_of_beq hqlx; exact h1)
              by_cases houter : isOuterUniv P splitLev u = true
              · exfalso; simp only [isOuterUniv, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at houter
                dsimp only [P, splitLev] at houter
                have := hsplit_props.1 u houter.1 houter.2 lx.var (eq_of_beq hqlx); omega
              · exact Bool.eq_false_iff.mpr houter
            have hu_pidx : (S[pIdx]'hp_ltS).clause.all (fun l =>
                if isOuterUniv P splitLev l.var then !(lookupUAssign u₁Map l.var == l.sign) else true) = true :=
              List.all_eq_true.mpr fun l hl => by
                rcases hc₀_sub l hl with hl_u | hl_c
                · simp [hl_u, hu_not_outer]
                · exact List.all_eq_true.mp huok l (hst_cl ▸ hl_c)
            obtain ⟨oi, hoi_eq, hoi_lt, hoi_spec⟩ := hmem pIdx hp_lt hp_ltS hu_pidx; rw [hoi_eq]; dsimp only
            have hlen' : prev.2.length = m' := hlen; refine ⟨by simp [hlen], hv, by omega, fun j hj => ?_⟩
            by_cases hjm : j = m'
            · intro hjl _
              have hget_oi : getOpt (prev.2 ++ [some oi]) j = some (some oi) := by
                dsimp only [getOpt]; rw [hjm, List.getElem?_append_right (Nat.le_of_eq hlen'), hlen', Nat.sub_self]; rfl
              refine ⟨oi, hget_oi, hoi_lt, fun lt hlt => ?_⟩
              obtain ⟨l, hl, hql, ha, hs⟩ := hoi_spec lt hlt
              rcases hc₀_sub l hl with hlu | hlc
              · exfalso; rw [hlu, hu_univ] at hql; cases hql
              · have hs_eq : (π.steps[j]'hjl) = (S[m']'hm_lt) := by cases hjm; rfl
                exact ⟨l, by rw [hs_eq, hst_cl]; exact hlc, hql, ha, hs⟩
            · intro hjl hju
              obtain ⟨oj, hoj_eq, hoj_lt, hoj_spec⟩ := hmem j (by omega) hjl hju
              exact ⟨oj, by rw [List.getElem?_append_left (by omega)]; exact hoj_eq, hoj_lt, hoj_spec⟩
        | resolve piv iL iR c =>
            dsimp only; have hst_cl : (S[m']'hm_lt).clause = c := (by rw [hst]; rfl)
            obtain ⟨hiL_lt, hiL_ltS, hiR_lt, hiR_ltS, hpiv_ex, hsubL, hsubR⟩ :=
              qbf_valid_resolve_preds hm_lt hst hvalm
            have hu_side : ∀ {cS : QClause} {sgn : Bool}, (∀ l ∈ cS, l = ⟨piv, sgn⟩ ∨ l ∈ c) →
                cS.all (fun l =>
                  if isOuterUniv P splitLev l.var then !(lookupUAssign u₁Map l.var == l.sign) else true) = true :=
              fun hsub => List.all_eq_true.mpr fun l hl => by
                rcases hsub l hl with rfl | hlc
                · simp only [isOuterUniv, show quantOf P piv = some .exist from hpiv_ex]; rfl
                · exact List.all_eq_true.mp huok l (hst_cl ▸ hlc)
            obtain ⟨oL, hoL_eq, hoL_lt, hoL_sp⟩ := hmem iL hiL_lt hiL_ltS (hu_side hsubL)
            obtain ⟨oR, hoR_eq, hoR_lt, hoR_sp⟩ := hmem iR hiR_lt hiR_ltS (hu_side hsubR)
            obtain ⟨av, hav⟩ := indexOfAnnVar?_eq_some_of_mem (hmem_ann hpiv_ex)
            have hav_eq : annVars[av.val] = annotOf P piv u₁Map := indexOfAnnVar?_getElem hav
            try dsimp only [P, S, splitLev] at hoL_eq hoR_eq
            simp only [hoL_eq, hoR_eq, dite_eq_left_of_eq_true (eq_true hoL_lt),
              dite_eq_left_of_eq_true (eq_true hoR_lt), hav]
            let target : PigeonholeTreeResolution.Clause annVars.length :=
              (S[m']'hm_lt).clause.filterMap fun l =>
                if quantOf P l.var == some .exist then
                  (indexOfAnnVar? annVars (annotOf P l.var u₁Map)).map fun k => ⟨k, l.sign⟩
                else none
            obtain ⟨hv', hlen', ho_lt, hpres, hsub_t⟩ := appendDAGResolveOrReuse_spec F prev.1 hv av oL oR hoL_lt hoR_lt
              target
              (by simpa only [target, hst_cl] using dagTargetSubSide hnd_ann hav_eq hoL_sp hsubL
                    (fun l _ hql => hmem_ann hql) (fun _ _ _ => rfl))
              (by simpa only [target, hst_cl] using dagTargetSubSide hnd_ann hav_eq hoR_sp hsubR
                    (fun l _ hql => hmem_ann hql) (fun _ _ _ => rfl))
            have hrep_ge := (appendDAGResolveOrReuse_bounds prev.1 av oL oR hoL_lt hoR_lt).1
            have hlen_p2 : prev.2.length = m' := hlen
            refine ⟨by simp [hlen], hv', by dsimp only [prev, P, S, splitLev] at hlen' ⊢; omega, fun j hj => ?_⟩
            by_cases hjm : j = m'
            · intro hjl _
              have hget_oi : getOpt (prev.2 ++
                  [some (appendDAGResolveOrReuse prev.1 av oL oR hoL_lt hoR_lt).2]) j =
                  some (some (appendDAGResolveOrReuse prev.1 av oL oR hoL_lt hoR_lt).2) := by
                dsimp only [getOpt]
                rw [hjm, List.getElem?_append_right (Nat.le_of_eq hlen_p2), hlen_p2, Nat.sub_self]; rfl
              have hs_eq : (π.steps[j]'hjl) = (S[m']'hm_lt) := by subst hjm; rfl
              refine ⟨_, hget_oi, ho_lt, fun lt hlt => by rw [hs_eq]; exact dagTarget_mem_spec (hsub_t lt hlt)⟩
            · intro hjl hju
              obtain ⟨oj, hoj_eq, hoj_lt, hoj_spec⟩ := hmem j (by omega) hjl hju
              have hoj_lt' : oj < (appendDAGResolveOrReuse prev.1 av oL oR hoL_lt hoR_lt).1.length :=
                Nat.lt_of_lt_of_le hoj_lt hrep_ge
              refine ⟨oj, by rw [List.getElem?_append_left (by omega)]; exact hoj_eq, hoj_lt',
                fun lt hlt => by rw [hpres oj hoj_lt hoj_lt'] at hlt; exact hoj_spec lt hlt⟩
      · have huok_f : ((π.steps[m']'hm_lt).clause.all fun l =>
            if isOuterUniv Φ.qprefix (Φ.qprefix.findIdx (fun p => p.1 == .exist)) l.var then
              !(lookupUAssign u₁Map l.var == l.sign) else true) =
            false := Bool.eq_false_iff.mpr huok
        simp only [huok_f, Bool.not_false, ↓reduceIte]; refine ⟨by simp [hlen], hv, by omega, fun j hj => ?_⟩
        by_cases hjm : j = m'
        · subst hjm; intro _ hju; rw [huok_f] at hju; cases hju
        · intro hjl hju
          obtain ⟨oj, hoj_eq, hoj_lt, hoj_spec⟩ := hmem j (by omega) hjl hju
          exact ⟨oj, by rw [List.getElem?_append_left (by omega)]; exact hoj_eq, hoj_lt, hoj_spec⟩

/-- **Simulation `Q-Res ≤_p ∀Exp+Res` on `Π_3` (hence `Σ_2` and `Π_2`):**
Every `QResProof Φ` over a `Π_3` prefix (`∀ U₁ ∃ X ∀ U₂`) compiles into a `ForallExpResProof Φ`
of size `≤ π.size`. -/
def pi3_qRes_to_forallExpRes {Φ : PCNF} (hPi3 : IsPi3 Φ.qprefix) (π : QResProof Φ) :
    { π' : ForallExpResProof Φ // π'.size ≤ π.size } := by
  let P := Φ.qprefix; let S := π.steps
  let k0 := firstNoExistIdx P S 0
  have hk0_spec := firstNoExistIdx_spec (P := P) π.nonempty π.last_nil; have hk0_lt : k0 < S.length := hk0_spec.1
  let splitLev := P.findIdx (fun p => p.1 == .exist)
  let u₁Map := falsifyUClausePred P (fun v => decide (levelOf P v < splitLev)) (S[k0]'hk0_lt).clause
  let annVars := (collectExistVars P).map fun x => annotOf P x u₁Map
  let insts := Φ.matrix.map fun c =>
    (c, u₁Map ++ falsifyUClausePred P (fun v => decide (splitLev ≤ levelOf P v)) c)
  let F := expandedCNF Φ annVars insts
  let out := @pi3RunLoop P annVars Φ splitLev u₁Map S (k0 + 1)
  have hnd_ann : annVars.Nodup :=
    List.Nodup.map (fun _ _ h => congrArg AnnVar.var h) (collectExistVars_nodup Φ.wf_prefix)
  have hinv := pi3RunLoop_inv hPi3 π u₁Map (fun p hp => of_decide_eq_true (mem_falsifyUClausePred_vars hp).2)
    annVars hnd_ann
    (fun hqx => List.mem_map.mpr ⟨_, mem_collectExistVars_of_quantOf hqx, rfl⟩)
    insts (fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩) (k0 + 1) (Nat.le_refl _)
  have hu₁_k0 : (S[k0]'hk0_lt).clause.all (fun l =>
      if isOuterUniv P splitLev l.var then !(lookupUAssign u₁Map l.var == l.sign) else true) = true := by
    apply List.all_eq_true.mpr; intro l hl
    by_cases hou : isOuterUniv P splitLev l.var = true
    · simp only [hou, ↓reduceIte, Bool.not_eq_true']
      simp only [isOuterUniv, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hou
      rw [lookupUAssign_falsifyUClausePred (qbfStepsValid_getElem_wf π.valid k0 hk0_lt).1
        hl hou.1 (decide_eq_true hou.2)]
      cases l.sign <;> rfl
    · simp [hou]
  have hoi_ex := hinv.2.2.2 k0 (Nat.lt_succ_self _) hk0_lt hu₁_k0
  let oi : Nat := (out.2[k0]?.getD none).getD 0
  have hoi_prop : out.2[k0]? = some (some oi) ∧ ∃ (hoi : oi < out.1.length),
      ∀ lt ∈ (out.1[oi]'hoi).clause, ∃ l ∈ (S[k0]'hk0_lt).clause,
        quantOf P l.var = some .exist ∧ annVars[lt.var.val] = annotOf P l.var u₁Map ∧ lt.sign = l.sign := by
    rcases hoi_ex with ⟨o, ho_eq, hrest⟩
    have ho_val : oi = o := (by dsimp only [oi]; rw [ho_eq]; rfl)
    subst ho_val; exact ⟨ho_eq, hrest⟩
  have hoi_eq := hoi_prop.1; have hoi_lt : oi < out.1.length := hoi_prop.2.1
  have hoi_spec := hoi_prop.2.2
  have hoi_nil : (out.1[oi]'hoi_lt).clause = [] := List.eq_nil_iff_forall_not_mem.mpr fun lt hlt => by
    obtain ⟨l, hl, hql, _⟩ := hoi_spec lt hlt
    have he : hasExistLit P (S[k0]'hk0_lt).clause = true := List.any_eq_true.mpr ⟨l, hl, by rw [hql]; rfl⟩
    rw [hk0_spec.2.2 hk0_lt] at he; cases he
  have hout_ne : out.1 ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hoi_lt)
  let finalSteps := if hoi_last : oi + 1 = out.1.length then out.1 else out.1 ++ [.weaken oi []]
  have hfinal_val : dagStepsValid F [] finalSteps = true := by
    dsimp only [finalSteps]; split
    · exact hinv.2.1
    · exact dagStepsValid_append hinv.2.1 (by simp [dagStepsValid, DAGResStep.isValid, hoi_lt, hoi_nil])
  have hfinal_ne : finalSteps ≠ [] := by
    dsimp only [finalSteps]; split <;> [exact hout_ne; exact List.append_ne_nil_of_right_ne_nil _ (by simp)]
  have hfinal_last : (finalSteps.getLast hfinal_ne).clause = [] := by
    dsimp only [finalSteps]; split
    · rw [List.getLast_eq_getElem]; simp only [show out.1.length - 1 = oi by omega]; exact hoi_nil
    · simp only [List.getLast_append_singleton]; rfl
  have hfinal_len : finalSteps.length ≤ S.length := by
    have hprev_len : ∀ m ≤ S.length, (@pi3RunLoop P annVars Φ splitLev u₁Map S m).1.length ≤ m ∧
        (@pi3RunLoop P annVars Φ splitLev u₁Map S m).2.length = m := fun m => by
      induction m with
      | zero => intro _; exact ⟨Nat.le_refl 0, rfl⟩
      | succ m' ihm =>
          intro hmS; obtain ⟨ih1, ih2⟩ := ihm (Nat.le_trans (Nat.le_succ _) hmS)
          let rp := @pi3RunLoop P annVars Φ splitLev u₁Map S m'
          have hb := @pi3StepBuild_len_step P annVars Φ splitLev u₁Map S m' rp.1 rp.2
          refine ⟨Nat.le_trans hb.1 (Nat.succ_le_succ ih1), ?_⟩
          dsimp only [pi3RunLoop]
          rw [hb.2.1]; simp only [Nat.lt_of_succ_le hmS, ↓reduceIte]
          dsimp only [rp]; rw [ih2]
    dsimp only [finalSteps]; split
    · exact Nat.le_trans hinv.2.2.1 hk0_lt
    · next hnot =>
        let prev := @pi3RunLoop P annVars Φ splitLev u₁Map S k0
        have hp_spec := hprev_len k0 (Nat.le_of_lt hk0_lt)
        have hout_eq : out = @pi3StepBuild P annVars Φ splitLev u₁Map S k0 prev.1 prev.2 := rfl
        rcases (@pi3StepBuild_len_step P annVars Φ splitLev u₁Map S k0 prev.1 prev.2).2.2
            oi hp_spec.2.symm hoi_eq with heq | hstay
        · exact False.elim (hnot heq)
        · rw [List.length_append, List.length_singleton, hout_eq, hstay]
          exact Nat.le_trans (Nat.succ_le_succ hp_spec.1) hk0_lt
  exact ⟨⟨annVars, insts, ⟨finalSteps, hfinal_val, hfinal_ne, hfinal_last⟩⟩, hfinal_len⟩

/-! ### `∀Exp+Res → Q-Res` on `Π_3` (Color-Projection Lemma & Subsumption Compiler) -/

private def dagKeptList {m : Nat} (colorOf : Fin m → List (Nat × Bool))
    (α : List (Nat × Bool)) : List (DAGResStep m) → List Bool → List Bool
  | [], kept => kept
  | s :: ss, kept =>
      let b : Bool := match s with
        | .axiomClause ec => ec.all fun lt => decide (colorOf lt.var == α)
        | .weaken idx _ => kept[idx]?.getD false
        | .resolve v iL iR _ =>
            let bL := kept[iL]?.getD false; let bR := kept[iR]?.getD false
            if colorOf v == α then bL && bR else bL || bR
      dagKeptList colorOf α ss (kept ++ [b])

private theorem dagKeptList_length {m : Nat} (colorOf : Fin m → List (Nat × Bool))
    (α : List (Nat × Bool)) (ss : List (DAGResStep m)) (kept : List Bool) :
    (dagKeptList colorOf α ss kept).length = kept.length + ss.length := by
  induction ss generalizing kept with
  | nil => simp [dagKeptList]
  | cons s ss ih => dsimp only [dagKeptList]; rw [ih]; simp; omega

private theorem dagKeptList_append {m : Nat} (colorOf : Fin m → List (Nat × Bool))
    (α : List (Nat × Bool)) (l₁ l₂ : List (DAGResStep m)) (acc : List Bool) :
    dagKeptList colorOf α (l₁ ++ l₂) acc = dagKeptList colorOf α l₂ (dagKeptList colorOf α l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem dagKeptList_tail_getElem? {m : Nat} (colorOf : Fin m → List (Nat × Bool))
    (α : List (Nat × Bool)) (tail : List (DAGResStep m)) (acc : List Bool)
    {k : Nat} (hk : k < acc.length) :
    getOpt (dagKeptList colorOf α tail acc) k = acc[k]? := by
  induction tail generalizing acc with
  | nil => rfl
  | cons t ts ih => dsimp only [dagKeptList, getOpt] at ih ⊢; rw [ih _ (by simp; omega), List.getElem?_append_left hk]

private theorem dagKeptList_take_getElem? {m : Nat} (colorOf : Fin m → List (Nat × Bool))
    (α : List (Nat × Bool)) (steps : List (DAGResStep m)) {k j : Nat}
    (hk : k < j) (hj : j ≤ steps.length) :
    getOpt (dagKeptList colorOf α (steps.take j) []) k =
      getOpt (dagKeptList colorOf α (steps.take (k + 1)) []) k := by
  have hsplit : steps.take j = steps.take (k + 1) ++ (steps.take j).drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop (k + 1) (steps.take j)]
    rw [List.take_take, Nat.min_eq_left hk]
  rw [hsplit, dagKeptList_append]
  apply dagKeptList_tail_getElem?
  rw [dagKeptList_length, List.length_nil, Nat.zero_add, List.length_take_of_le (by omega)]
  omega

private theorem dagStepsValid_preds_lt {m : Nat} {cnf : PigeonholeTreeResolution.CNF m}
    {steps : List (DAGResStep m)} (hval : dagStepsValid cnf [] steps = true) :
    ∀ (j : Nat) (hj : j < steps.length), match steps[j] with
      | .axiomClause _ => True
      | .weaken idx _ => idx < j
      | .resolve _ iL iR _ => iL < j ∧ iR < j := by
  intro j hj; have hvj := dagStepsValid_getElem_valid hval hj
  let ps := ([] : List (PigeonholeTreeResolution.Clause m)) ++ (steps.take j).map DAGResStep.clause
  cases hst : steps[j] with
  | axiomClause _ => trivial
  | weaken idx c =>
      rw [hst] at hvj; dsimp only [DAGResStep.isValid] at hvj
      cases hget : ps[idx]? with
      | none => dsimp only [ps] at hget; rw [hget] at hvj; cases hvj
      | some _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [ps, List.nil_append, List.length_map, List.length_take] at hlt; omega
  | resolve v iL iR c =>
      rw [hst] at hvj; dsimp only [DAGResStep.isValid] at hvj
      cases hL : ps[iL]? with
      | none => dsimp only [ps] at hL; rw [hL] at hvj; cases hvj
      | some cL =>
          dsimp only [ps] at hL; rw [hL] at hvj
          cases hR : ps[iR]? with
          | none => dsimp only [ps] at hR; rw [hR] at hvj; cases hvj
          | some cR =>
              have hiL := (List.getElem?_eq_some_iff.mp hL).1; have hiR := (List.getElem?_eq_some_iff.mp hR).1
              simp only [ps, List.nil_append, List.length_map, List.length_take] at hiL hiR; omega

private theorem exists_color_kept_true {m : Nat} (colorOf : Fin m → List (Nat × Bool))
    (colors : List (List (Nat × Bool))) (steps : List (DAGResStep m))
    (hmono : ∀ ec, DAGResStep.axiomClause ec ∈ steps →
      ∃ α ∈ colors, ec.all (fun lt => decide (colorOf lt.var == α)) = true)
    (hpreds : ∀ (j : Nat) (hj : j < steps.length), match steps[j] with
      | .axiomClause _ => True | .weaken idx _ => idx < j | .resolve _ iL iR _ => iL < j ∧ iR < j) :
    ∀ (j : Nat), j < steps.length →
      ∃ α ∈ colors, getOpt (dagKeptList colorOf α (steps.take (j + 1)) []) j = some true := by
  intro j; induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj; have htake : steps.take (j + 1) = steps.take j ++ [steps[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
      have hm_mem := List.getElem_mem hj; have hpr := hpreds j hj
      have hlen_j : (steps.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
      have hmlen_fn : ∀ α : List (Nat × Bool), (dagKeptList colorOf α (steps.take j) []).length = j := fun α => by
        rw [dagKeptList_length, List.length_nil, Nat.zero_add, hlen_j]
      cases hst : steps[j] with
      | axiomClause ec =>
          obtain ⟨α, hα, hok⟩ := hmono ec (hst ▸ hm_mem); refine ⟨α, hα, ?_⟩
          rw [htake, hst, dagKeptList_append]; dsimp only [dagKeptList, getOpt]
          rw [List.getElem?_append_right (Nat.le_of_eq (hmlen_fn α)), hmlen_fn α, Nat.sub_self,
            List.getElem?_cons_zero]; exact congrArg some hok
      | weaken idx c =>
          rw [hst] at hpr; obtain ⟨α, hα, hidx⟩ := ih idx hpr (by omega); refine ⟨α, hα, ?_⟩
          rw [htake, hst, dagKeptList_append]; dsimp only [dagKeptList, getOpt]
          rw [List.getElem?_append_right (Nat.le_of_eq (hmlen_fn α)), hmlen_fn α, Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq]
          have htk := dagKeptList_take_getElem? colorOf α steps hpr (Nat.le_of_lt hj)
          dsimp only [getOpt] at htk hidx; rw [htk, hidx]; rfl
      | resolve v iL iR c =>
          rw [hst] at hpr; obtain ⟨αL, hαL, hiL⟩ := ih iL hpr.1 (by omega)
          obtain ⟨αR, hαR, hiR⟩ := ih iR hpr.2 (by omega)
          have hstep_at : ∀ α : List (Nat × Bool), getOpt (dagKeptList colorOf α (steps.take (j + 1)) []) j =
                some (if colorOf v == α then
                  (getOpt (dagKeptList colorOf α (steps.take (iL + 1)) []) iL).getD false &&
                  (getOpt (dagKeptList colorOf α (steps.take (iR + 1)) []) iR).getD false
                else
                  (getOpt (dagKeptList colorOf α (steps.take (iL + 1)) []) iL).getD false ||
                  (getOpt (dagKeptList colorOf α (steps.take (iR + 1)) []) iR).getD false) := fun α => by
            rw [htake, hst, dagKeptList_append]; dsimp only [dagKeptList, getOpt]
            have ht1 := dagKeptList_take_getElem? colorOf α steps hpr.1 (Nat.le_of_lt hj)
            have ht2 := dagKeptList_take_getElem? colorOf α steps hpr.2 (Nat.le_of_lt hj)
            dsimp only [getOpt] at ht1 ht2 ⊢
            rw [List.getElem?_append_right (Nat.le_of_eq (hmlen_fn α)), hmlen_fn α, Nat.sub_self,
              List.getElem?_cons_zero, ht1, ht2]
          by_cases hL : colorOf v = αL
          · by_cases hR : colorOf v = αR
            · refine ⟨colorOf v, hL ▸ hαL, ?_⟩; rw [hstep_at (colorOf v)]
              have hiL' : getOpt (dagKeptList colorOf (colorOf v) (steps.take (iL + 1)) []) iL = some true := hL ▸ hiL
              have hiR' : getOpt (dagKeptList colorOf (colorOf v) (steps.take (iR + 1)) []) iR = some true := hR ▸ hiR
              simp only [beq_self_eq_true, ↓reduceIte, hiL', hiR', Option.getD_some, Bool.and_self]
            · refine ⟨αR, hαR, ?_⟩; rw [hstep_at αR]
              simp only [beq_false_of_ne hR, Bool.false_eq_true, ↓reduceIte, hiR, Option.getD_some, Bool.or_true]
          · refine ⟨αL, hαL, ?_⟩; rw [hstep_at αL]
            simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, hiL, Option.getD_some, Bool.true_or]

private def findKeptColor {m : Nat} (colorOf : Fin m → List (Nat × Bool))
    (colors : List (List (Nat × Bool))) (steps : List (DAGResStep m)) : List (Nat × Bool) :=
  (colors.find? fun α => (getOpt (dagKeptList colorOf α steps []) (steps.length - 1)).getD false).getD []

private theorem findKeptColor_spec {m : Nat} (colorOf : Fin m → List (Nat × Bool))
    (colors : List (List (Nat × Bool))) (steps : List (DAGResStep m)) (hne : 0 < steps.length)
    (hmono : ∀ ec, DAGResStep.axiomClause ec ∈ steps →
      ∃ α ∈ colors, ec.all (fun lt => decide (colorOf lt.var == α)) = true)
    (hpreds : ∀ (j : Nat) (hj : j < steps.length), match steps[j] with
      | .axiomClause _ => True | .weaken idx _ => idx < j | .resolve _ iL iR _ => iL < j ∧ iR < j) :
    getOpt (dagKeptList colorOf (findKeptColor colorOf colors steps) steps []) (steps.length - 1) = some true := by
  have hj : steps.length - 1 < steps.length := Nat.sub_lt hne (Nat.zero_lt_succ 0)
  obtain ⟨α, hα, hkept⟩ := exists_color_kept_true colorOf colors steps hmono hpreds _ hj
  rw [List.take_of_length_le (by omega)] at hkept
  have hsome : ∃ β, colors.find? (fun c =>
      (getOpt (dagKeptList colorOf c steps []) (steps.length - 1)).getD false) = some β := by
    cases hf : colors.find? (fun c =>
        (getOpt (dagKeptList colorOf c steps []) (steps.length - 1)).getD false) with
    | some β => exact ⟨β, rfl⟩
    | none => have hn := List.find?_eq_none.mp hf α hα; simp [hkept] at hn
  obtain ⟨β, hβ⟩ := hsome; dsimp only [findKeptColor]; rw [hβ, Option.getD_some]
  exact option_getD_true_eq_some (list_find?_some_pred (p := fun c =>
    (getOpt (dagKeptList colorOf c steps []) (steps.length - 1)).getD false) hβ)

private theorem exists_taut_pair_of_isNonTaut_false {c : QClause} (hf : isNonTaut c = false) :
    ∃ l ∈ c, l.sign = true ∧ ({ var := l.var, sign := false } : QLit) ∈ c := by
  have ht : isTautology c = true := by simp [isNonTaut] at hf; exact hf
  obtain ⟨⟨lv, ls⟩, hl, hcomp⟩ := List.any_eq_true.mp ht
  have hcc := of_decide_eq_true hcomp
  cases ls with
  | false => exact ⟨{ var := lv, sign := true }, hcc, rfl, hl⟩
  | true => exact ⟨{ var := lv, sign := true }, hl, rfl, hcc⟩

private theorem isNonTaut_univLitsFalsified_taut {P : Prefix} {c : QClause} {uMap : List (Nat × Bool)}
    (hu : univLitsFalsified P c uMap = true) (hf : isNonTaut c = false) :
    ∃ l ∈ c, quantOf P l.var ≠ some .univ ∧ l.sign = true ∧ ({ var := l.var, sign := false } : QLit) ∈ c := by
  obtain ⟨l, hl, hs, hneg⟩ := exists_taut_pair_of_isNonTaut_false hf
  refine ⟨l, hl, fun hqu => ?_, hs, hneg⟩
  have hu_iff := univLitsFalsified_iff.mp hu; have h1 := hu_iff l hl hqu
  have h2 := hu_iff { var := l.var, sign := false } hneg hqu; rw [hs] at h1; dsimp only at h2; rw [h1] at h2
  cases h2

private def stripClauseUnivRed (P : Prefix) : List Nat → Nat → List QBFResStep → List QBFResStep × Nat
  | [], idx, acc => (acc, idx)
  | u :: us, idx, acc =>
      match acc[idx]? with
      | none => (acc, idx)
      | some stp =>
          let c₀ := stp.clause
          if c₀.any (fun l => decide (l.var = u)) then
            stripClauseUnivRed P us acc.length
              (acc ++ [.univRed u idx (c₀.filter fun l => decide (l.var ≠ u))])
          else stripClauseUnivRed P us idx acc

private theorem stripClauseUnivRed_spec {Φ : PCNF} (vs : List Nat) (hvs : ∀ u ∈ vs, quantOf Φ.qprefix u = some .univ)
    (startIdx : Nat) (acc : List QBFResStep)
    (hval : qbfStepsValid false Φ [] acc = true)
    (hstart : startIdx < acc.length)
    (hnt0 : isNonTaut (acc[startIdx]).clause = true)
    (hlev : ∀ u ∈ vs, ∀ l ∈ (acc[startIdx]).clause, quantOf Φ.qprefix l.var = some .exist →
      levelOf Φ.qprefix l.var < levelOf Φ.qprefix u) :
    let res := stripClauseUnivRed Φ.qprefix vs startIdx acc
    qbfStepsValid false Φ [] res.1 = true ∧ res.1.length ≤ acc.length + vs.length ∧ res.2 < res.1.length ∧
    (∀ (hi : res.2 < res.1.length), isNonTaut (res.1[res.2]'hi).clause = true ∧
      (∀ u ∈ vs, ∀ l ∈ (res.1[res.2]'hi).clause, l.var ≠ u) ∧
      (∀ l ∈ (res.1[res.2]'hi).clause, l ∈ (acc[startIdx]).clause) ∧
      (∀ l ∈ (acc[startIdx]).clause, l.var ∉ vs → l ∈ (res.1[res.2]'hi).clause)) := by
  induction vs generalizing acc startIdx with
  | nil =>
      dsimp only [stripClauseUnivRed]
      exact ⟨hval, Nat.le_refl _, hstart, fun _ => ⟨hnt0, fun _ h => False.elim (List.not_mem_nil h),
        fun _ hl => hl, fun _ hl _ => hl⟩⟩
  | cons u us ih =>
      dsimp only [stripClauseUnivRed]; have hget : acc[startIdx]? = some (acc[startIdx]) := by simp [hstart]
      rw [hget]; dsimp only; let c₀ := (acc[startIdx]).clause
      have hu : quantOf Φ.qprefix u = some .univ := hvs u List.mem_cons_self
      have hus : ∀ w ∈ us, quantOf Φ.qprefix w = some .univ := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
      by_cases hany : c₀.any (fun l => decide (l.var = u)) = true
      · simp only [c₀, hany, ↓reduceIte]
        let c₁ := c₀.filter fun l => decide (l.var ≠ u); let acc₁ := acc ++ [.univRed u startIdx c₁]
        let idx₁ := acc.length
        have hstepV : (QBFResStep.univRed u startIdx c₁).isValid false Φ (acc.map QBFResStep.clause) = true :=
          qresUnivRed_filter_valid (prev := acc.map QBFResStep.clause)
            (by simp only [List.getElem?_map, List.getElem?_eq_getElem hstart]; rfl)
            hnt0 hu (hlev u List.mem_cons_self)
        have hval₁ : qbfStepsValid false Φ [] acc₁ = true :=
          qbfStepsValid_append hval (by simp only [List.nil_append, qbfStepsValid, Bool.and_true]; exact hstepV)
        have hidx₁ : idx₁ < acc₁.length := by simp [acc₁, idx₁]
        have hcl₁ : (acc₁[idx₁]'hidx₁).clause = c₁ := by
          dsimp only [acc₁, idx₁]
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]; rfl
        have hnt₁ : isNonTaut (acc₁[idx₁]'hidx₁).clause = true := by rw [hcl₁]; exact isNonTaut_filter hnt0 _
        have hlev₁ : ∀ w ∈ us, ∀ l ∈ (acc₁[idx₁]'hidx₁).clause, quantOf Φ.qprefix l.var = some .exist →
            levelOf Φ.qprefix l.var < levelOf Φ.qprefix w := by
          intro w hw l hl hql; rw [hcl₁] at hl
          exact hlev w (List.mem_cons_of_mem _ hw) l (List.mem_filter.mp hl).1 hql
        obtain ⟨hv2, hlen2, hi2, hrest2⟩ := ih hus idx₁ acc₁ hval₁ hidx₁ hnt₁ hlev₁
        obtain ⟨hnt2, hnotu2, hsub2, hback2⟩ := hrest2 hi2
        have hlen_c : (stripClauseUnivRed Φ.qprefix us idx₁ acc₁).1.length ≤ acc.length + (u :: us).length := by
          dsimp only [acc₁, idx₁] at hlen2 ⊢; rw [List.length_append, List.length_singleton] at hlen2
          rw [List.length_cons]; omega
        refine ⟨hv2, hlen_c, hi2, fun _ => ⟨hnt2, fun w hw l hl => ?_, fun l hl => ?_, fun l hl hnin => ?_⟩⟩
        · rcases List.mem_cons.mp hw with rfl | hwu
          · have hlc1 := hsub2 l hl; rw [hcl₁] at hlc1; exact of_decide_eq_true (List.mem_filter.mp hlc1).2
          · exact hnotu2 w hwu l hl
        · have h1 := hsub2 l hl; rw [hcl₁] at h1; exact (List.mem_filter.mp h1).1
        · apply hback2 l _ (fun hm => hnin (List.mem_cons_of_mem _ hm))
          rw [hcl₁]; exact List.mem_filter.mpr ⟨hl, decide_eq_true fun he => hnin (he ▸ List.mem_cons_self)⟩
      · have hf_any : c₀.any (fun l => decide (l.var = u)) = false := Bool.eq_false_iff.mpr hany
        simp only [c₀, hf_any, Bool.false_eq_true, ↓reduceIte]
        have hno_u : ∀ l ∈ c₀, l.var ≠ u := fun l hl he => by
          have htr : c₀.any (fun l => decide (l.var = u)) = true := List.any_eq_true.mpr ⟨l, hl, decide_eq_true he⟩
          rw [hf_any] at htr; cases htr
        obtain ⟨hv2, hlen2, hi2, hrest2⟩ :=
          ih hus startIdx acc hval hstart hnt0 (fun w hw => hlev w (List.mem_cons_of_mem _ hw))
        obtain ⟨hnt2, hnotu2, hsub2, hback2⟩ := hrest2 hi2
        refine ⟨hv2, Nat.le_trans hlen2 (by simp), hi2, fun _ => ⟨hnt2, fun w hw l hl => ?_, hsub2,
          fun l hl hnin => hback2 l hl (fun hm => hnin (List.mem_cons_of_mem _ hm))⟩⟩
        rcases List.mem_cons.mp hw with rfl | hwu
        · exact hno_u l (hsub2 l hl)
        · exact hnotu2 w hwu l hl

private theorem stripClauseUnivRed_len_le (P : Prefix) (vs : List Nat) (startIdx : Nat) (acc : List QBFResStep) :
    acc.length ≤ (stripClauseUnivRed P vs startIdx acc).1.length := by
  induction vs generalizing acc startIdx with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
      dsimp only [stripClauseUnivRed]
      cases hget : acc[startIdx]? with
      | none => exact Nat.le_refl _
      | some stp =>
          dsimp only
          by_cases hc : (stp.clause.any fun l => decide (l.var = u)) = true
          · simp only [hc, ↓reduceIte]
            exact Nat.le_trans (by rw [List.length_append, List.length_singleton]; exact Nat.le_succ _) (ih _ _)
          · have hcf : (stp.clause.any fun l => decide (l.var = u)) = false := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ih _ _

private theorem stripClauseUnivRed_pres_clause (P : Prefix) (vs : List Nat) (startIdx : Nat)
    (acc : List QBFResStep) {i : Nat} (hi : i < acc.length)
    (hi' : i < (stripClauseUnivRed P vs startIdx acc).1.length) :
    ((stripClauseUnivRed P vs startIdx acc).1[i]'hi').clause = (acc[i]'hi).clause := by
  revert i; induction vs generalizing acc startIdx with
  | nil => intro i hi hi'; rfl
  | cons u us ih =>
      intro i hi hi'; dsimp only [stripClauseUnivRed] at hi' ⊢
      by_cases hget : startIdx < acc.length
      · simp only [List.getElem?_eq_getElem hget] at hi' ⊢
        by_cases hc : ((acc[startIdx]).clause.any fun l => decide (l.var = u)) = true
        · simp only [hc, ↓reduceIte] at hi' ⊢
          have hlt1 : i < (acc ++ [QBFResStep.univRed u startIdx
              ((acc[startIdx]).clause.filter fun l => decide (l.var ≠ u))]).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [ih _ _ hlt1 hi', List.getElem_append_left hi]
        · have hcf : ((acc[startIdx]).clause.any fun l => decide (l.var = u)) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hi' ⊢; exact ih _ _ hi hi'
      · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hget)]

private theorem stripClauseUnivRed_last_idx (P : Prefix) : ∀ (vs : List Nat) (acc : List QBFResStep)
    (idx : Nat), idx + 1 = acc.length →
    (stripClauseUnivRed P vs idx acc).2 + 1 = (stripClauseUnivRed P vs idx acc).1.length
  | [], _, _, hi => hi
  | v :: vs, acc, idx, hi => by
      dsimp only [stripClauseUnivRed]; simp only [List.getElem?_eq_getElem (by omega : idx < acc.length)]
      split <;> exact stripClauseUnivRed_last_idx P vs _ _ (by simp [hi])

private theorem quantOf_eq_of_mem_nodup : ∀ {P : Prefix} (_ : (prefixVars P).Nodup)
    {p : Quant × Nat}, p ∈ P → quantOf P p.2 = some p.1
  | [], _, _, h => False.elim (by cases h)
  | (q', w') :: pt, hnd, p, hp => by
      have hnd_pt := List.nodup_cons.mp (by simpa only [prefixVars, List.map_cons] using hnd)
      dsimp only [quantOf]; rcases List.mem_cons.mp hp with rfl | hpt
      · simp
      · have hne : p.2 ≠ w' := fun he => hnd_pt.1 (he ▸ List.mem_map_of_mem hpt)
        simp only [hne, ↓reduceIte]; exact quantOf_eq_of_mem_nodup hnd_pt.2 hpt

private def findTautPosLit : QClause → QClause → Option QLit
  | _, [] => none
  | full, l :: ls => if l.sign && decide (({ var := l.var, sign := false } : QLit) ∈ full) then some l
      else findTautPosLit full ls

private theorem findTautPosLit_spec (full xs : QClause) (hsub : ∀ l ∈ xs, l ∈ full) :
    (∀ l, findTautPosLit full xs = some l →
      l ∈ full ∧ l.sign = true ∧ ({ var := l.var, sign := false } : QLit) ∈ full) ∧
    ((∃ l ∈ xs, l.sign = true ∧ ({ var := l.var, sign := false } : QLit) ∈ full) →
      (findTautPosLit full xs).isSome = true) := by
  induction xs with
  | nil => exact ⟨(fun _ h => by cases h), fun ⟨_, hm, _⟩ => by cases hm⟩
  | cons a as ih =>
      obtain ⟨ih1, ih2⟩ := ih fun l hl => hsub l (List.mem_cons_of_mem _ hl); dsimp only [findTautPosLit]
      by_cases hc : (a.sign && decide (({ var := a.var, sign := false } : QLit) ∈ full)) = true
      · simp only [hc, ↓reduceIte]; have hc' := Bool.and_eq_true_iff.mp hc
        exact ⟨fun l hl => by cases hl; exact ⟨hsub a List.mem_cons_self, hc'.1, of_decide_eq_true hc'.2⟩, fun _ => rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ih1, fun ⟨l, hl, hls, hlneg⟩ => ih2 ((List.mem_cons.mp hl).elim
          (fun h => by subst h; simp [hls, hlneg] at hc) fun has => ⟨l, has, hls, hlneg⟩)⟩

private theorem findTautPosLit_isSome_of_nonTaut_false {c : QClause} (hf : isNonTaut c = false) :
    ∃ l, findTautPosLit c c = some l ∧ l ∈ c ∧ l.sign = true ∧ ({ var := l.var, sign := false } : QLit) ∈ c := by
  obtain ⟨l₀, hl₀, hs₀, hneg₀⟩ := exists_taut_pair_of_isNonTaut_false hf
  have hsp := findTautPosLit_spec c c fun _ h => h
  have hsome : (findTautPosLit c c).isSome = true := hsp.2 ⟨l₀, hl₀, hs₀, hneg₀⟩
  cases hfnd : findTautPosLit c c with
  | none => rw [hfnd] at hsome; cases hsome | some l => exact ⟨l, rfl, hsp.1 l hfnd⟩

private theorem pi3_precUnivVars_eq_u1 {U₁ X U₂ : Prefix} (hnd : (prefixVars (U₁ ++ X ++ U₂)).Nodup)
    (hU1 : IsUnivPrefix U₁) (hX : IsExistPrefix X) (hU2 : IsUnivPrefix U₂) :
    let P := U₁ ++ X ++ U₂; let splitLev := P.findIdx (fun p => p.1 == .exist)
    let u₁Vars := (P.filter fun p => (p.1 == .univ) && decide (levelOf P p.2 < splitLev)).map Prod.snd
    (∀ x, quantOf P x = some .exist → precUnivVars P x = u₁Vars) ∧ (∀ u ∈ u₁Vars, isOuterUniv P splitLev u = true) ∧
    u₁Vars.Nodup := by
  classical
  let P := U₁ ++ X ++ U₂
  obtain ⟨hp1, hpX, hp2⟩ := prefix_split3_props rfl hnd hU1 hX hU2
  have hu1_eq : (P.filter fun p => (p.1 == .univ) &&
      decide (levelOf P p.2 < P.findIdx (fun p => p.1 == .exist))).map Prod.snd =
      if X.isEmpty then prefixVars (U₁ ++ U₂) else prefixVars U₁ := by
    rw [show P.findIdx (fun p => p.1 == .exist) = if X.isEmpty then U₁.length + U₂.length else U₁.length from
      pi3_findIdx_exist hU1 hX hU2]
    cases X with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        have hall : (U₁ ++ U₂).filter (fun p => (p.1 == .univ) &&
            decide (levelOf (U₁ ++ U₂) p.2 < U₁.length + U₂.length)) = U₁ ++ U₂ := by
          refine List.filter_eq_self.mpr fun p hp => ?_
          have hq := (List.mem_append.mp hp).elim (hU1 p) (hU2 p)
          have hlt := levelOf_lt_length_iff_mem_vars.mpr (List.mem_map_of_mem hp)
          rw [List.length_append] at hlt; simp [hq, hlt]
        rw [show P = U₁ ++ U₂ by dsimp only [P]; rw [List.append_nil], hall]
    | cons hx xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [show P = U₁ ++ (hx :: xs) ++ U₂ from rfl, List.append_assoc, List.filter_append, List.filter_append]
        have hf1 : U₁.filter (fun p => (p.1 == .univ) &&
            decide (levelOf (U₁ ++ ((hx :: xs) ++ U₂)) p.2 < U₁.length)) = U₁ :=
          List.filter_eq_self.mpr fun p hp => by
            have hlv := (hp1 p.2 (List.mem_map_of_mem hp)).2; rw [List.append_assoc] at hlv
            simp only [hU1 p hp, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact hlv
        have hfX : (hx :: xs).filter (fun p => (p.1 == .univ) &&
            decide (levelOf (U₁ ++ ((hx :: xs) ++ U₂)) p.2 < U₁.length)) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp => by simp [hX p hp]
        have hf2 : U₂.filter (fun p => (p.1 == .univ) &&
            decide (levelOf (U₁ ++ ((hx :: xs) ++ U₂)) p.2 < U₁.length)) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp => by
            have hlv := (hp2 p.2 (List.mem_map_of_mem hp)).2; rw [List.append_assoc] at hlv
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt]; intro _; omega
        rw [hf1, hfX, hf2, List.append_nil, List.append_nil]
  refine ⟨?_, ?_, ?_⟩
  · intro x hqx
    have hx_mem : x ∈ prefixVars P := mem_vars_of_quantOf_eq_some hqx; dsimp only [P] at hx_mem
    simp only [prefixVars, List.map_append, List.mem_append] at hx_mem
    rcases hx_mem with (h1 | h2) | h3
    · exfalso; have := (hp1 x h1).1; rw [hqx] at this; cases this
    · have hx_ne : X.isEmpty = false := by cases X with | nil => cases h2 | cons _ _ => rfl
      rw [hu1_eq]; simp only [hx_ne, Bool.false_eq_true, ↓reduceIte]; exact precUnivVars_pi3 hnd hU1 hX hU2 h2
    · exfalso; have := (hp2 x h3).1; rw [hqx] at this; cases this
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu; have hpf := List.mem_filter.mp hp
    have hc := Bool.and_eq_true_iff.mp hpf.2; have hq := quantOf_eq_of_mem_nodup hnd hpf.1; rw [eq_of_beq hc.1] at hq
    simp only [isOuterUniv, hq, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact of_decide_eq_true hc.2
  · refine List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd

private def pi3ForallStep (Φ : PCNF) (annVars : List AnnVar)
    (insts : List (QClause × List (Nat × Bool))) (u₂Vars : List Nat)
    (colorOf : Fin annVars.length → List (Nat × Bool)) (varOf : Fin annVars.length → Nat)
    (α₀ : List (Nat × Bool)) (kept : List Bool) (steps : List (DAGResStep annVars.length))
    (j : Nat) (acc : List QBFResStep) (stMap : List (Option (Sum Nat Nat))) :
    List QBFResStep × List (Option (Sum Nat Nat)) :=
  if hjk : j < steps.length then
    if kept[j]?.getD false = false then (acc, stMap ++ [none])
    else
      match steps[j] with
      | .axiomClause ec =>
          match insts.find? (fun inst => expandAxiom Φ annVars inst == some ec) with
          | none => (acc, stMap ++ [none])
          | some (c, _) =>
              if isNonTaut c then
                let idx0 := acc.length; let acc1 := acc ++ [.axiomClause c]
                let res := stripClauseUnivRed Φ.qprefix u₂Vars idx0 acc1
                (res.1, stMap ++ [some (Sum.inr res.2)])
              else
                match findTautPosLit c c with
                | some l => (acc, stMap ++ [some (Sum.inl l.var)])
                | none => (acc, stMap ++ [none])
      | .weaken idx _ => (acc, stMap ++ [stMap[idx]?.getD none])
      | .resolve v iL iR _ =>
          if colorOf v != α₀ then
            let pick := if kept[iL]?.getD false then stMap[iL]?.getD none else stMap[iR]?.getD none
            (acc, stMap ++ [pick])
          else
            match stMap[iL]?.getD none, stMap[iR]?.getD none with
            | some (Sum.inl w), some sR =>
                if w == varOf v then (acc, stMap ++ [some sR])
                else (acc, stMap ++ [some (Sum.inl w)])
            | some sL, some (Sum.inl w) =>
                if w == varOf v then (acc, stMap ++ [some sL])
                else (acc, stMap ++ [some (Sum.inl w)])
            | some (Sum.inr qL), some (Sum.inr qR) =>
                if hqL : qL < acc.length then
                  if hqR : qR < acc.length then
                    let cL := (acc[qL]).clause; let cR := (acc[qR]).clause; let xv := varOf v
                    if !decide (({ var := xv, sign := true } : QLit) ∈ cL) then
                      (acc, stMap ++ [some (Sum.inr qL)])
                    else if !decide (({ var := xv, sign := false } : QLit) ∈ cR) then
                      (acc, stMap ++ [some (Sum.inr qR)])
                    else
                      let D := cL.filter (fun l => decide (l ≠ ⟨xv, true⟩)) ++
                        cR.filter (fun l => decide (l ≠ ⟨xv, false⟩))
                      if isNonTaut D then
                        (acc ++ [.resolve xv qL qR D], stMap ++ [some (Sum.inr acc.length)])
                      else
                        match findTautPosLit D D with
                        | some l => (acc, stMap ++ [some (Sum.inl l.var)])
                        | none => (acc, stMap ++ [none])
                  else (acc, stMap ++ [none])
                else (acc, stMap ++ [none])
            | _, _ => (acc, stMap ++ [none])
  else (acc, stMap)

private def pi3ForallLoop (Φ : PCNF) (annVars : List AnnVar)
    (insts : List (QClause × List (Nat × Bool))) (u₂Vars : List Nat)
    (colorOf : Fin annVars.length → List (Nat × Bool)) (varOf : Fin annVars.length → Nat)
    (α₀ : List (Nat × Bool)) (kept : List Bool) (steps : List (DAGResStep annVars.length)) :
    Nat → List QBFResStep × List (Option (Sum Nat Nat))
  | 0 => ([], [])
  | j + 1 =>
      let prev := pi3ForallLoop Φ annVars insts u₂Vars colorOf varOf α₀ kept steps j
      pi3ForallStep Φ annVars insts u₂Vars colorOf varOf α₀ kept steps j prev.1 prev.2

private def pi3InvDataAt (P : Prefix) (annVars : List AnnVar) (u₁Vars : List Nat)
    (colorOf : Fin annVars.length → List (Nat × Bool)) (varOf : Fin annVars.length → Nat)
    (α₀ : List (Nat × Bool)) (steps : List (DAGResStep annVars.length))
    (acc : List QBFResStep) (r : Sum Nat Nat) (j : Nat) (hj : j < steps.length) : Prop :=
  match r with
  | Sum.inl y =>
      quantOf P y = some .exist ∧
      ∃ lt1 ∈ (steps[j]'hj).clause, ∃ lt2 ∈ (steps[j]'hj).clause, colorOf lt1.var = α₀ ∧ colorOf lt2.var = α₀ ∧
        varOf lt1.var = y ∧ varOf lt2.var = y ∧ lt1.sign = true ∧ lt2.sign = false
  | Sum.inr qIdx =>
      ∃ (hq : qIdx < acc.length), isNonTaut (acc[qIdx]'hq).clause = true ∧
        (∀ l ∈ (acc[qIdx]'hq).clause, quantOf P l.var = some .exist → ∃ lt ∈ (steps[j]'hj).clause,
            colorOf lt.var = α₀ ∧ varOf lt.var = l.var ∧ lt.sign = l.sign) ∧
        (∀ l ∈ (acc[qIdx]'hq).clause, quantOf P l.var ≠ some .exist →
          l.var ∈ u₁Vars ∧ quantOf P l.var = some .univ ∧ lookupUAssign α₀ l.var = !l.sign)

private theorem pi3InvDataAt_mono {P : Prefix} {annVars : List AnnVar} {u₁Vars : List Nat}
    {colorOf : Fin annVars.length → List (Nat × Bool)} {varOf : Fin annVars.length → Nat}
    {α₀ : List (Nat × Bool)} {steps : List (DAGResStep annVars.length)}
    {acc acc' : List QBFResStep} {r : Sum Nat Nat} {j : Nat} {hj : j < steps.length}
    (hle : acc.length ≤ acc'.length)
    (hcl : ∀ i (h1 : i < acc.length) (h2 : i < acc'.length), (acc'[i]'h2).clause = (acc[i]'h1).clause)
    (h : pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc r j hj) :
    pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc' r j hj := by
  cases r with
  | inl y => exact h
  | inr qIdx =>
      obtain ⟨hq, hnt, hex, huniv⟩ := h; have hq' : qIdx < acc'.length := Nat.lt_of_lt_of_le hq hle
      refine ⟨hq', ?_, ?_, ?_⟩
      · rwa [hcl qIdx hq hq']
      · intro l hl; rw [hcl qIdx hq hq'] at hl; exact hex l hl
      · intro l hl; rw [hcl qIdx hq hq'] at hl; exact huniv l hl

private theorem pi3InvDataAt_lift {P : Prefix} {annVars : List AnnVar} {u₁Vars : List Nat}
    {colorOf : Fin annVars.length → List (Nat × Bool)} {varOf : Fin annVars.length → Nat}
    {α₀ : List (Nat × Bool)} {steps : List (DAGResStep annVars.length)}
    {acc : List QBFResStep} {r : Sum Nat Nat} {i j : Nat}
    {hi : i < steps.length} {hj : j < steps.length}
    (hsub : ∀ lt ∈ (steps[i]'hi).clause, colorOf lt.var = α₀ → lt ∈ (steps[j]'hj).clause)
    (h : pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc r i hi) :
    pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc r j hj := by
  cases r with
  | inl y =>
      obtain ⟨hqy, lt1, h1, lt2, h2, hc1, hc2, hv1, hv2, hs1, hs2⟩ := h
      exact ⟨hqy, lt1, hsub lt1 h1 hc1, lt2, hsub lt2 h2 hc2, hc1, hc2, hv1, hv2, hs1, hs2⟩
  | inr qIdx =>
      obtain ⟨hq, hnt, hex, huniv⟩ := h; refine ⟨hq, hnt, fun l hl hql => ?_, huniv⟩
      obtain ⟨lt, hlt, hcol, hvl, hsl⟩ := hex l hl hql; exact ⟨lt, hsub lt hlt hcol, hcol, hvl, hsl⟩

private theorem pi3InvDataAt_resolve_inl_side {P : Prefix} {annVars : List AnnVar} {u₁Vars : List Nat}
    {colorOf : Fin annVars.length → List (Nat × Bool)} {varOf : Fin annVars.length → Nat}
    {α₀ : List (Nat × Bool)} {steps : List (DAGResStep annVars.length)}
    {acc : List QBFResStep} {i1 i2 m' : Nat}
    {hi1 : i1 < steps.length} {hi2 : i2 < steps.length} {hm' : m' < steps.length}
    {v : Fin annVars.length} {sgn1 : Bool}
    (hsub1 : ∀ lt ∈ (steps[i1]'hi1).clause, lt = ⟨v, sgn1⟩ ∨ lt ∈ (steps[m']'hm').clause)
    (hsub2 : ∀ lt ∈ (steps[i2]'hi2).clause, lt = ⟨v, !sgn1⟩ ∨ lt ∈ (steps[m']'hm').clause)
    {w : Nat} {s2 : Sum Nat Nat}
    (hr1 : pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc (Sum.inl w) i1 hi1)
    (hr2 : pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc s2 i2 hi2) :
    pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc
      (if w == varOf v then s2 else Sum.inl w) m' hm' := by
  obtain ⟨hqw, lt1, hlt1, lt2, hlt2, hc1, hc2, hv1, hv2, hs1, hs2⟩ := hr1
  by_cases hwv : w = varOf v
  · simp only [hwv, beq_self_eq_true, ↓reduceIte]
    -- Select the literal in `hr1` whose sign equals `!sgn1`, so it cannot equal `⟨v, sgn1⟩`:
    have hex_kept : ∃ ltk ∈ (steps[m']'hm').clause,
        colorOf ltk.var = α₀ ∧ varOf ltk.var = varOf v ∧ ltk.sign = !sgn1 := by
      cases sgn1 with
      | true =>
          rcases hsub1 lt2 hlt2 with heq | hlc
          · rw [heq] at hs2; cases hs2
          · exact ⟨lt2, hlc, hc2, hwv ▸ hv2, hs2⟩
      | false =>
          rcases hsub1 lt1 hlt1 with heq | hlc
          · rw [heq] at hs1; cases hs1
          · exact ⟨lt1, hlc, hc1, hwv ▸ hv1, hs1⟩
    obtain ⟨ltk, htk_m, htk_c, htk_v, htk_s⟩ := hex_kept
    cases s2 with
    | inl w2 =>
        obtain ⟨hq2, l1, hl1, l2, hl2, c1, c2, v1, v2, s1, s2b⟩ := hr2
        by_cases hw2 : w2 = varOf v
        · cases sgn1 with
          | true =>
              have hl1_m : l1 ∈ (steps[m']'hm').clause := by
                rcases hsub2 l1 hl1 with heq | hlc
                · rw [heq] at s1; cases s1
                · exact hlc
              exact ⟨hq2, l1, hl1_m, ltk, htk_m, c1, htk_c, v1, hw2 ▸ htk_v, s1, htk_s⟩
          | false =>
              have hl2_m : l2 ∈ (steps[m']'hm').clause := by
                rcases hsub2 l2 hl2 with heq | hlc
                · rw [heq] at s2b; cases s2b
                · exact hlc
              exact ⟨hq2, ltk, htk_m, l2, hl2_m, htk_c, c2, hw2 ▸ htk_v, v2, htk_s, s2b⟩
        · refine ⟨hq2, l1, ?_, l2, ?_, c1, c2, v1, v2, s1, s2b⟩
          · rcases hsub2 l1 hl1 with rfl | hlc
            · exact False.elim (hw2 v1.symm)
            · exact hlc
          · rcases hsub2 l2 hl2 with rfl | hlc
            · exact False.elim (hw2 v2.symm)
            · exact hlc
    | inr q2 =>
        obtain ⟨hq, hnt, hex, huniv⟩ := hr2; refine ⟨hq, hnt, fun l hl hql => ?_, huniv⟩
        obtain ⟨lt, hlt, hcol, hvl, hsl⟩ := hex l hl hql
        rcases hsub2 lt hlt with rfl | hlc
        · exact ⟨ltk, htk_m, htk_c, htk_v.trans hvl, htk_s.trans hsl⟩
        · exact ⟨lt, hlc, hcol, hvl, hsl⟩
  · simp only [beq_false_of_ne hwv, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hqw, lt1, ?_, lt2, ?_, hc1, hc2, hv1, hv2, hs1, hs2⟩
    · rcases hsub1 lt1 hlt1 with rfl | hlc
      · exact False.elim (hwv hv1.symm)
      · exact hlc
    · rcases hsub1 lt2 hlt2 with rfl | hlc
      · exact False.elim (hwv hv2.symm)
      · exact hlc

private theorem pi3InvDataAt_resolve_miss {P : Prefix} {annVars : List AnnVar} {u₁Vars : List Nat}
    {colorOf : Fin annVars.length → List (Nat × Bool)} {varOf : Fin annVars.length → Nat}
    {α₀ : List (Nat × Bool)} {steps : List (DAGResStep annVars.length)}
    {acc : List QBFResStep} {v : Fin annVars.length} {iSide m' qSide : Nat}
    {hiSide : iSide < steps.length} {hm' : m' < steps.length} {sgn : Bool}
    (hsub : ∀ lt ∈ (steps[iSide]'hiSide).clause, lt = ⟨v, sgn⟩ ∨ lt ∈ (steps[m']'hm').clause)
    (hr : pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc (Sum.inr qSide) iSide hiSide)
    (hmiss : ({ var := varOf v, sign := sgn } : QLit) ∉ (acc[qSide]'(hr.1)).clause) :
    pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc (Sum.inr qSide) m' hm' := by
  obtain ⟨hq, hnt, hex, huniv⟩ := hr
  refine ⟨hq, hnt, fun l hl hql => ?_, huniv⟩
  obtain ⟨lt, hlt, hcol, hvl, hsl⟩ := hex l hl hql
  rcases hsub lt hlt with rfl | hlc
  · exfalso; apply hmiss; cases l; dsimp only at hvl hsl; subst hvl; subst hsl; exact hl
  · exact ⟨lt, hlc, hcol, hvl, hsl⟩

private theorem pi3InvDataAt_resolve_other {P : Prefix} {annVars : List AnnVar} {u₁Vars : List Nat}
    {colorOf : Fin annVars.length → List (Nat × Bool)} {varOf : Fin annVars.length → Nat}
    {α₀ : List (Nat × Bool)} {steps : List (DAGResStep annVars.length)}
    {acc : List QBFResStep} {v : Fin annVars.length} {iSide m' : Nat}
    {hiSide : iSide < steps.length} {hm' : m' < steps.length} {sgn : Bool} {r : Sum Nat Nat}
    (hcv : colorOf v ≠ α₀)
    (hsub : ∀ lt ∈ (steps[iSide]'hiSide).clause, lt = ⟨v, sgn⟩ ∨ lt ∈ (steps[m']'hm').clause)
    (hr : pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc r iSide hiSide) :
    pi3InvDataAt P annVars u₁Vars colorOf varOf α₀ steps acc r m' hm' :=
  pi3InvDataAt_lift (fun lt hlt hcol => (hsub lt hlt).resolve_left fun heq => hcv (by subst heq; exact hcol)) hr

private theorem ite_pair_append {α β : Type _} (c : Bool) (a : α) (b : List β) (x y : β) :
    (if c = true then (a, b ++ [x]) else (a, b ++ [y])) = (a, b ++ [if c then x else y]) := by
  cases c <;> rfl

private theorem pi3ForallLoop_inv {Φ : PCNF} (π : ForallExpResProof Φ)
    (u₁Vars u₂Vars : List Nat) (α₀ : List (Nat × Bool))
    (hsplit1 : ∀ x, quantOf Φ.qprefix x = some .exist → precUnivVars Φ.qprefix x = u₁Vars)
    (hsplit2 : ∀ u ∈ u₂Vars, quantOf Φ.qprefix u = some .univ ∧
      ∀ x, quantOf Φ.qprefix x = some .exist → levelOf Φ.qprefix x < levelOf Φ.qprefix u)
    (hsplit_cov : ∀ u, quantOf Φ.qprefix u = some .univ → u ∈ u₁Vars ∨ u ∈ u₂Vars)
    (hnd1 : u₁Vars.Nodup)
    (hno_empty : ∀ inst ∈ π.instantiations, expandAxiom Φ π.annVars inst ≠ some []) :
    let colorOf : Fin π.annVars.length → List (Nat × Bool) := fun k => (π.annVars[k.val]).annot
    let varOf : Fin π.annVars.length → Nat := fun k => (π.annVars[k.val]).var
    let kept := dagKeptList colorOf α₀ π.dagProof.steps []
    ∀ m ≤ π.dagProof.steps.length,
      let out := pi3ForallLoop Φ π.annVars π.instantiations u₂Vars colorOf varOf α₀ kept
        π.dagProof.steps m
      out.2.length = m ∧ qbfStepsValid false Φ [] out.1 = true ∧ out.1.length ≤ (u₂Vars.length + 1) * m ∧
      ∀ j < m, ∀ (hj : j < π.dagProof.steps.length), kept[j]? = some true → ∃ r, out.2[j]? = some (some r) ∧
          pi3InvDataAt Φ.qprefix π.annVars u₁Vars colorOf varOf α₀ π.dagProof.steps out.1 r j hj := by
  let P := Φ.qprefix
  let colorOf : Fin π.annVars.length → List (Nat × Bool) := fun k => (π.annVars[k.val]).annot
  let varOf : Fin π.annVars.length → Nat := fun k => (π.annVars[k.val]).var
  let kept := dagKeptList colorOf α₀ π.dagProof.steps []
  have hpreds := dagStepsValid_preds_lt π.dagProof.valid
  have hkept_len : kept.length = π.dagProof.steps.length := by simp [kept, dagKeptList_length]
  have hkept_val : ∀ k (hk : k < π.dagProof.steps.length),
      getOpt kept k = getOpt (dagKeptList colorOf α₀ (π.dagProof.steps.take (k + 1)) []) k := by
    intro k hk
    have hsp : π.dagProof.steps = π.dagProof.steps.take (k + 1) ++
        π.dagProof.steps.drop (k + 1) := (List.take_append_drop (k + 1) _).symm
    dsimp only [kept, getOpt]
    conv_lhs => rw [hsp, dagKeptList_append]
    apply dagKeptList_tail_getElem?
    rw [dagKeptList_length, List.length_nil, Nat.zero_add, List.length_take_of_le (by omega)]; omega
  dsimp only
  intro m
  induction m with
  | zero => intro _; exact ⟨rfl, rfl, Nat.zero_le _, fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ m' ih =>
      intro hm'; obtain ⟨hlen, hval, hsz, hinv⟩ := ih (by omega)
      let prev := pi3ForallLoop Φ π.annVars π.instantiations u₂Vars colorOf varOf α₀ kept
        π.dagProof.steps m'
      dsimp only [pi3ForallLoop]; have hm_lt : m' < π.dagProof.steps.length := by omega
      have hpres_inv : ∀ (acc' : List QBFResStep) (v : Option (Sum Nat Nat)), prev.1.length ≤ acc'.length →
          (∀ i (h1 : i < prev.1.length) (h2 : i < acc'.length), (acc'[i]'h2).clause = (prev.1[i]'h1).clause) →
          ∀ j < m', ∀ (hj : j < π.dagProof.steps.length), kept[j]? = some true →
            ∃ r, getOpt (prev.2 ++ [v]) j = some (some r) ∧
              pi3InvDataAt P π.annVars u₁Vars colorOf varOf α₀ π.dagProof.steps acc' r j hj := by
        intro acc' v hle hcl j hj hj_lt hk; obtain ⟨r, hr_eq, hr_sp⟩ := hinv j hj hj_lt hk
        refine ⟨r, ?_, pi3InvDataAt_mono hle hcl hr_sp⟩
        dsimp only [getOpt]; rw [List.getElem?_append_left (by rw [hlen]; exact hj)]; exact hr_eq
      dsimp only [pi3ForallStep]; rw [dite_eq_left_of_eq_true (eq_true hm_lt)]
      have hvm := dagStepsValid_getElem_valid π.dagProof.valid hm_lt; have hpm := hpreds m' hm_lt
      let dkl := dagKeptList (fun k : Fin π.annVars.length => (π.annVars[k.val]).annot)
        α₀ π.dagProof.steps []
      by_cases hkm : kept[m']?.getD false = false
      · have hkm' : dkl[m']?.getD false = false := hkm
        dsimp only [dkl] at hkm'; simp only [hkm', ↓reduceIte]
        refine ⟨by simp [hlen], hval, by nlinarith, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
        · exact hpres_inv prev.1 none (Nat.le_refl _) (fun _ _ _ => rfl) j hjm
        · intro _ hk_t; rw [hk_t] at hkm; cases hkm
      · have hkm_t : kept[m']? = some true := by
          have hm_klt : m' < kept.length := by rw [hkept_len]; exact hm_lt
          cases hget : kept[m']? with
          | none => rw [List.getElem?_eq_getElem hm_klt] at hget; cases hget
          | some b => cases b with | false => rw [hget] at hkm; cases hkm rfl | true => rfl
        have hkm_t' : dkl[m']? = some true := hkm_t; dsimp only [dkl] at hkm_t'
        simp only [hkm_t', Option.getD_some, Bool.true_eq_false, ↓reduceIte]
        have hec_kept_step : getOpt (dagKeptList colorOf α₀ (π.dagProof.steps.take (m' + 1)) []) m' = some true := by
          dsimp only [getOpt] at hkept_val ⊢; rw [← hkept_val m' hm_lt]; exact hkm_t
        have hmlen_take : (dagKeptList colorOf α₀ (π.dagProof.steps.take m') []).length = m' := by
          rw [dagKeptList_length, List.length_nil, Nat.zero_add, List.length_take_of_le (by omega)]
        cases hst : π.dagProof.steps[m'] with
        | axiomClause ec =>
            rw [hst] at hvm; dsimp only [DAGResStep.isValid] at hvm
            obtain ⟨⟨c, uMap⟩, hinst_mem, hax⟩ := List.mem_filterMap.mp (of_decide_eq_true hvm); dsimp only
            have hfnd : ∃ inst, π.instantiations.find?
                (fun inst => expandAxiom Φ π.annVars inst == some ec) = some inst := by
              cases hf : π.instantiations.find?
                  (fun inst => expandAxiom Φ π.annVars inst == some ec) with
              | some inst => exact ⟨inst, rfl⟩
              | none => have hn := List.find?_eq_none.mp hf (c, uMap) hinst_mem; simp [hax] at hn
            obtain ⟨⟨c₁, uMap₁⟩, hfnd_eq⟩ := hfnd; rw [hfnd_eq]; dsimp only
            have hax1 : expandAxiom Φ π.annVars (c₁, uMap₁) = some ec := beq_iff_eq.mp (list_find?_some_pred
                (p := fun inst => expandAxiom Φ π.annVars inst == some ec) hfnd_eq)
            dsimp only [expandAxiom] at hax1
            cases hcond : (decide (c₁ ∈ Φ.matrix) && univLitsFalsified Φ.qprefix c₁ uMap₁)
            · simp [hcond] at hax1
            · simp only [hcond, ↓reduceIte] at hax1
              obtain ⟨hc1_mem, hu1_f⟩ := Bool.and_eq_true_iff.mp hcond
              have hc1_in : c₁ ∈ Φ.matrix := of_decide_eq_true hc1_mem
              have hec_ne1 : ec ≠ [] := fun hnil =>
                hno_empty (c₁, uMap₁) (List.mem_of_find?_eq_some hfnd_eq)
                  (by dsimp only [expandAxiom]; rw [hcond]; simp [hax1, hnil])
              have hec_color : ∀ lt ∈ ec, colorOf lt.var = α₀ := by
                have hm_all := hec_kept_step
                rw [take_succ_eq_append_getElem _ hm_lt, hst, dagKeptList_append] at hm_all
                dsimp only [dagKeptList, getOpt] at hm_all
                rw [List.getElem?_append_right (Nat.le_of_eq hmlen_take), hmlen_take,
                  Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hm_all
                intro lt hlt; exact beq_iff_eq.mp (of_decide_eq_true (List.all_eq_true.mp hm_all lt hlt))
              have hα₀_eq_u1 : α₀ = u₁Vars.map fun u => (u, lookupUAssign uMap₁ u) := by
                cases ec with
                | nil => contradiction
                | cons lt₀ _ =>
                    have hcol0 := hec_color lt₀ List.mem_cons_self
                    obtain ⟨l₀, _, hql₀, ha₀, _⟩ := expandExistLits_mem_of_some hax1 List.mem_cons_self
                    dsimp only [colorOf] at hcol0; rw [ha₀] at hcol0; dsimp only [annotOf] at hcol0
                    rw [hsplit1 l₀.var hql₀] at hcol0; exact hcol0.symm
              have hα₀_uMap1 : ∀ u ∈ u₁Vars, lookupUAssign α₀ u = lookupUAssign uMap₁ u := by
                intro u hu; rw [hα₀_eq_u1]; dsimp only [lookupUAssign]; clear * - hu hnd1
                induction u₁Vars with
                | nil => cases hu
                | cons w ws ihu =>
                    obtain ⟨_, hws_nd⟩ := List.nodup_cons.mp hnd1; by_cases hwu : w = u
                    · simp [hwu]
                    · simp only [List.map_cons, List.find?_cons, beq_false_of_ne hwu]
                      exact ihu hws_nd ((List.mem_cons.mp hu).resolve_left fun h => hwu h.symm)
              by_cases hnt1 : isNonTaut c₁ = true
              · simp only [hnt1, ↓reduceIte]
                let idx0 := prev.1.length; let acc1 := prev.1 ++ [.axiomClause c₁]
                let res := stripClauseUnivRed P u₂Vars idx0 acc1
                have hval1 : qbfStepsValid false Φ [] acc1 = true := qbfStepsValid_append hval (by
                    simp only [qbfStepsValid, QBFResStep.isValid, decide_eq_true hc1_in, hnt1, Bool.and_self])
                have hidx1 : idx0 < acc1.length := by simp [acc1, idx0]
                have hnt_acc1 : isNonTaut (acc1[idx0]'hidx1).clause = true := by
                  simp only [acc1, idx0, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem_singleton]; exact hnt1
                obtain ⟨hs_val, hs_len, hs_lt, hs_rest⟩ := stripClauseUnivRed_spec u₂Vars
                  (fun u hu => (hsplit2 u hu).1) idx0 acc1 hval1 hidx1 hnt_acc1
                  (fun u hu l hl hql => (hsplit2 u hu).2 l.var hql)
                obtain ⟨hs_nt, hs_notu, hs_sub, _⟩ := hs_rest hs_lt
                have hlen_ge : acc1.length ≤ res.1.length := stripClauseUnivRed_len_le P u₂Vars idx0 acc1
                have hpres_acc : ∀ i (h1 : i < prev.1.length) (h2 : i < res.1.length),
                    (res.1[i]'h2).clause = (prev.1[i]'h1).clause := fun i h1 h2 => by
                  rw [stripClauseUnivRed_pres_clause P u₂Vars idx0 acc1 (by simp [acc1]; omega) h2]
                  simp [acc1, List.getElem_append_left h1]
                refine ⟨by simp [hlen], hs_val, by simp [acc1] at hs_len; nlinarith, fun j hj => ?_⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
                · exact hpres_inv res.1 (some (Sum.inr res.2)) (by simp [acc1] at hlen_ge; omega) hpres_acc j hjm
                · intro _ _
                  have hcl_acc1 : (acc1[idx0]'hidx1).clause = c₁ := by
                    simp only [acc1, idx0, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                      List.getElem_singleton]; rfl
                  refine ⟨Sum.inr res.2, getElem?_append_singleton_self hlen, hs_lt, hs_nt,
                    fun l hl hql => ?_, fun l hl hne_ex => ?_⟩
                  · obtain ⟨idx, ha_idx, hidx_ec⟩ := expandExistLits_complete_of_mem hax1 (hcl_acc1 ▸ hs_sub l hl) hql
                    exact ⟨⟨idx, l.sign⟩, hst ▸ hidx_ec, hec_color ⟨idx, l.sign⟩ hidx_ec,
                      by dsimp only [varOf]; rw [ha_idx]; rfl, rfl⟩
                  · have hl_c1 : l ∈ c₁ := hcl_acc1 ▸ hs_sub l hl
                    rcases hql : quantOf P l.var with _ | (_ | _)
                    · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hql) (Φ.wf_matrix c₁ hc1_in l hl_c1))
                    · exact False.elim (hne_ex hql)
                    · have hql' : quantOf Φ.qprefix l.var = some .univ := by simpa [P] using hql
                      have hl_u1 : l.var ∈ u₁Vars := (hsplit_cov l.var hql').resolve_right fun hin =>
                        hs_notu l.var hin l hl rfl
                      exact ⟨hl_u1, rfl, hα₀_uMap1 l.var hl_u1 ▸ univLitsFalsified_iff.mp hu1_f l hl_c1 hql'⟩
              · have hnt1_f : isNonTaut c₁ = false := Bool.eq_false_iff.mpr hnt1
                simp only [hnt1_f, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨l₀, hl₀, _, hs₀, hneg₀⟩ := isNonTaut_univLitsFalsified_taut hu1_f hnt1_f
                have hsp := findTautPosLit_spec c₁ c₁ (fun _ h => h)
                cases hf : findTautPosLit c₁ c₁ with
                | none => have hsome := hsp.2 ⟨l₀, hl₀, hs₀, hneg₀⟩; rw [hf] at hsome; cases hsome
                | some l_t =>
                    obtain ⟨hl_t, hs_t, hneg_t⟩ := hsp.1 l_t hf; dsimp only
                    have hql_t_ex : quantOf P l_t.var = some .exist := by
                      rcases hq : quantOf P l_t.var with _ | (_ | _)
                      · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) (Φ.wf_matrix c₁ hc1_in l_t hl_t))
                      · rfl
                      · have hu_iff := univLitsFalsified_iff.mp hu1_f
                        have h1 := hu_iff l_t hl_t hq; have h2 := hu_iff { var := l_t.var, sign := false } hneg_t hq
                        rw [hs_t] at h1; dsimp only at h2; rw [h1] at h2; cases h2
                    refine ⟨by simp [hlen], hval, by nlinarith, fun j hj => ?_⟩
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
                    · exact hpres_inv prev.1 (some (Sum.inl l_t.var)) (Nat.le_refl _) (fun _ _ _ => rfl) j hjm
                    · intro _ _
                      obtain ⟨idx1, ha1, hmem1⟩ := expandExistLits_complete_of_mem hax1 hl_t hql_t_ex
                      obtain ⟨idx2, ha2, hmem2⟩ := expandExistLits_complete_of_mem hax1 hneg_t hql_t_ex
                      rw [hs_t] at hmem1
                      refine ⟨Sum.inl l_t.var, getElem?_append_singleton_self hlen, hql_t_ex,
                        ⟨idx1, true⟩, hst ▸ hmem1, ⟨idx2, false⟩, hst ▸ hmem2,
                        hec_color ⟨idx1, true⟩ hmem1, hec_color ⟨idx2, false⟩ hmem2,
                        by dsimp only [varOf]; rw [ha1]; rfl, by dsimp only [varOf]; rw [ha2]; rfl, rfl, rfl⟩
        | weaken idx c =>
            rw [hst] at hpm; have hst_cl : (π.dagProof.steps[m']'hm_lt).clause = c := by rw [hst]; rfl
            have hc₀_sub := dag_valid_weaken_preds hpm hm_lt hst hvm
            have hkept_idx : kept[idx]? = some true := by
              have hm_all := hec_kept_step
              rw [take_succ_eq_append_getElem _ hm_lt, hst, dagKeptList_append] at hm_all
              dsimp only [dagKeptList, getOpt] at hm_all
              rw [List.getElem?_append_right (Nat.le_of_eq hmlen_take), hmlen_take,
                Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hm_all
              have hti := dagKeptList_take_getElem? colorOf α₀ π.dagProof.steps hpm (Nat.le_of_lt hm_lt)
              have hkv := hkept_val idx (by omega); dsimp only [getOpt] at hkv hti; rw [hkv, ← hti]
              cases hki : getOpt (dagKeptList colorOf α₀ (π.dagProof.steps.take m') []) idx with
              | none => dsimp only [getOpt] at hki; rw [hki] at hm_all; cases hm_all
              | some b =>
                  dsimp only [getOpt] at hki
                  cases b with | false => rw [hki] at hm_all; cases hm_all | true => exact hki
            obtain ⟨r, hr_eq, hr_sp⟩ := hinv idx hpm (by omega) hkept_idx
            have hget_m : prev.2[idx]?.getD none = some r := (by rw [hr_eq]; rfl); dsimp only; rw [hget_m]
            refine ⟨by simp [hlen], hval, by nlinarith, fun j hj => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
            · exact hpres_inv prev.1 (some r) (Nat.le_refl _) (fun _ _ _ => rfl) j hjm
            · intro hj_lt _
              exact ⟨r, getElem?_append_singleton_self hlen,
                pi3InvDataAt_lift (fun lt hlt _ => hst_cl ▸ hc₀_sub lt hlt) hr_sp⟩
        | resolve v iL iR c =>
            rw [hst] at hpm; have hst_cl : (π.dagProof.steps[m']'hm_lt).clause = c := by rw [hst]; rfl
            obtain ⟨hsubL, hsubR⟩ := dag_valid_resolve_preds hpm.1 hpm.2 hm_lt hst hvm
            have hsubL_m : ∀ lt ∈ (π.dagProof.steps[iL]'(by omega)).clause,
                lt = ⟨v, true⟩ ∨ lt ∈ (π.dagProof.steps[m']'hm_lt).clause := fun lt hlt =>
              (hsubL lt hlt).imp id fun hlc => hst_cl ▸ hlc
            have hsubR_m : ∀ lt ∈ (π.dagProof.steps[iR]'(by omega)).clause,
                lt = ⟨v, !true⟩ ∨ lt ∈ (π.dagProof.steps[m']'hm_lt).clause := fun lt hlt =>
              (hsubR lt hlt).imp id fun hlc => hst_cl ▸ hlc
            have hm_all := hec_kept_step; rw [take_succ_eq_append_getElem _ hm_lt, hst, dagKeptList_append] at hm_all
            dsimp only [dagKeptList, getOpt] at hm_all
            rw [List.getElem?_append_right (Nat.le_of_eq hmlen_take), hmlen_take,
              Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hm_all
            have htiL := dagKeptList_take_getElem? colorOf α₀ π.dagProof.steps hpm.1 (Nat.le_of_lt hm_lt)
            have htiR := dagKeptList_take_getElem? colorOf α₀ π.dagProof.steps hpm.2 (Nat.le_of_lt hm_lt)
            have hkvL := hkept_val iL (by omega); have hkvR := hkept_val iR (by omega)
            dsimp only [getOpt] at htiL htiR hkvL hkvR; rw [← hkvL] at htiL; rw [← hkvR] at htiR
            rw [htiL, htiR] at hm_all; dsimp only
            by_cases hcv : colorOf v = α₀
            · have hne_cv : ((fun k : Fin π.annVars.length => (π.annVars[k.val]).annot) v != α₀) = false := by
                simpa [colorOf] using hcv
              simp only [hne_cv, Bool.false_eq_true, ↓reduceIte]; dsimp only [colorOf] at hcv hm_all
              simp only [hcv, beq_self_eq_true, ↓reduceIte] at hm_all
              have hbL : kept[iL]? = some true := option_getD_true_eq_some (Bool.and_eq_true_iff.mp hm_all).1
              have hbR : kept[iR]? = some true := option_getD_true_eq_some (Bool.and_eq_true_iff.mp hm_all).2
              obtain ⟨rL, hrL_eq, hrL_sp⟩ := hinv iL hpm.1 (by omega) hbL
              obtain ⟨rR, hrR_eq, hrR_sp⟩ := hinv iR hpm.2 (by omega) hbR
              rw [show prev.2[iL]?.getD none = some rL by rw [hrL_eq]; rfl,
                  show prev.2[iR]?.getD none = some rR by rw [hrR_eq]; rfl]
              have hno_ext : ∀ (rNew : Sum Nat Nat),
                  pi3InvDataAt P π.annVars u₁Vars colorOf varOf α₀ π.dagProof.steps prev.1 rNew m' hm_lt →
                  (prev.2 ++ [some rNew]).length = m' + 1 ∧
                  qbfStepsValid false Φ [] prev.1 = true ∧
                  prev.1.length ≤ (u₂Vars.length + 1) * (m' + 1) ∧
                  ∀ j < m' + 1, ∀ (hj : j < π.dagProof.steps.length), kept[j]? = some true →
                    ∃ r, getOpt (prev.2 ++ [some rNew]) j = some (some r) ∧
                      pi3InvDataAt P π.annVars u₁Vars colorOf varOf α₀ π.dagProof.steps prev.1 r j hj :=
                fun rNew hr => ⟨by rw [List.length_append, List.length_singleton, hlen], hval, by nlinarith,
                  fun j hj => by
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
                    · exact hpres_inv prev.1 (some rNew) (Nat.le_refl _) (fun _ _ _ => rfl) j hjm
                    · intro _ _; exact ⟨rNew, getElem?_append_singleton_self hlen, hr⟩⟩
              cases rL with
              | inl w =>
                  dsimp only; rw [ite_pair_append]
                  have hr := hno_ext (if w == varOf v then rR else Sum.inl w)
                    (pi3InvDataAt_resolve_inl_side hsubL_m hsubR_m hrL_sp hrR_sp)
                  dsimp only [varOf, prev, P, colorOf, kept, getOpt] at hr ⊢
                  by_cases hwe : (w == π.annVars[v.val].var) = true <;>
                    simp only [hwe, ↓reduceIte] at hr ⊢ <;> exact hr
              | inr qL =>
                  cases rR with
                  | inl w =>
                      dsimp only; rw [ite_pair_append]
                      have hr := hno_ext (if w == varOf v then Sum.inr qL else Sum.inl w)
                        (pi3InvDataAt_resolve_inl_side
                          (fun lt hlt => by simpa using hsubR_m lt hlt)
                          (fun lt hlt => by simpa using hsubL_m lt hlt) hrR_sp hrL_sp)
                      dsimp only [varOf, prev, P, colorOf, kept, getOpt] at hr ⊢
                      by_cases hwe : (w == π.annVars[v.val].var) = true <;>
                        simp only [hwe, ↓reduceIte] at hr ⊢ <;> exact hr
                  | inr qR =>
                      have ⟨hqL, hntL, hexL, hunivL⟩ := hrL_sp; have ⟨hqR, hntR, hexR, hunivR⟩ := hrR_sp; dsimp only
                      rw [dite_eq_left_of_eq_true (eq_true hqL), dite_eq_left_of_eq_true (eq_true hqR)]
                      let cLq := (prev.1[qL]).clause; let cRq := (prev.1[qR]).clause; let xv := varOf v
                      by_cases hmL_q : ({ var := xv, sign := true } : QLit) ∈ cLq
                      · have hmL' := hmL_q; dsimp only [xv, cLq, prev, varOf, colorOf, kept] at hmL'
                        by_cases hmR_q : ({ var := xv, sign := false } : QLit) ∈ cRq
                        · have hmR' := hmR_q; dsimp only [xv, cRq, prev, varOf, colorOf, kept] at hmR'
                          simp only [decide_eq_true hmL', decide_eq_true hmR',
                            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          have hxv_ex : quantOf P xv = some .exist := by
                            by_contra hnex
                            have h1 := hunivL ⟨xv, true⟩ hmL_q hnex; have h2 := hunivR ⟨xv, false⟩ hmR_q hnex
                            dsimp only at h1 h2; rw [h1.2.2] at h2; cases h2.2.2
                          let D := cLq.filter (fun l => decide (l ≠ ⟨xv, true⟩)) ++
                            cRq.filter (fun l => decide (l ≠ ⟨xv, false⟩))
                          have hD_ex : ∀ l ∈ D, quantOf P l.var = some .exist →
                              ∃ lt ∈ c, colorOf lt.var = α₀ ∧ varOf lt.var = l.var ∧ lt.sign = l.sign := by
                            have hside_ok : ∀ {s : Bool} {dS : QClause} {cS : PigeonholeTreeResolution.Clause _},
                                (∀ l ∈ dS, quantOf P l.var = some .exist → ∃ lt ∈ cS, colorOf lt.var = α₀ ∧
                                  varOf lt.var = l.var ∧ lt.sign = l.sign) →
                                (∀ lt ∈ cS, lt = ⟨v, s⟩ ∨ lt ∈ c) → ∀ l ∈ dS.filter (fun l => decide (l ≠ ⟨xv, s⟩)),
                                  quantOf P l.var = some .exist →
                                  ∃ lt ∈ c, colorOf lt.var = α₀ ∧ varOf lt.var = l.var ∧ lt.sign = l.sign := by
                              intro s dS cS hexS hsubS l hl hql; obtain ⟨hlS, hne⟩ := List.mem_filter.mp hl
                              obtain ⟨lt, hlt, hcol, hvl, hsl⟩ := hexS l hlS hql
                              refine ⟨lt, ?_, hcol, hvl, hsl⟩
                              rcases hsubS lt hlt with rfl | hlc
                              · exact False.elim (of_decide_eq_true hne
                                  (by cases l; dsimp only at hvl hsl; subst hvl; subst hsl; rfl))
                              · exact hlc
                            intro l hl hql
                            rcases List.mem_append.mp hl with h1 | h2
                            · exact hside_ok hexL hsubL l h1 hql
                            · exact hside_ok hexR hsubR l h2 hql
                          have hD_univ : ∀ l ∈ D, quantOf P l.var ≠ some .exist →
                              l.var ∈ u₁Vars ∧ quantOf P l.var = some .univ ∧ lookupUAssign α₀ l.var = !l.sign := by
                            intro l hl hnq
                            rcases List.mem_append.mp hl with h1 | h2
                            · exact hunivL l (List.mem_filter.mp h1).1 hnq
                            · exact hunivR l (List.mem_filter.mp h2).1 hnq
                          by_cases hntD : isNonTaut D = true
                          · have hntD' := hntD; dsimp only [D, xv, cLq, cRq, prev, varOf, colorOf, kept] at hntD'
                            simp only [hntD', ↓reduceIte]; let acc1 := prev.1 ++ [.resolve xv qL qR D]
                            have hqL' : qL < prev.1.length := hqL; have hqR' : qR < prev.1.length := hqR
                            have hstepV : (QBFResStep.resolve xv qL qR D).isValid false Φ
                                (prev.1.map QBFResStep.clause) = true := qresResolve_filter_valid
                              (by rw [List.getElem?_map, List.getElem?_eq_getElem hqL']; rfl)
                              (by rw [List.getElem?_map, List.getElem?_eq_getElem hqR']; rfl)
                              hxv_ex hmL_q hmR_q hntD
                            have hval1 : qbfStepsValid false Φ [] acc1 = true := qbfStepsValid_append hval (by
                                simpa only [List.nil_append, qbfStepsValid, Bool.and_true] using hstepV)
                            have hq_acc1 : prev.1.length < acc1.length := by simp [acc1]
                            have hcl_acc1 : (acc1[prev.1.length]'hq_acc1).clause = D := by
                              simp only [acc1, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                                List.getElem_singleton]; rfl
                            have hlen_acc1 : acc1.length ≤ (u₂Vars.length + 1) * (m' + 1) := by
                              dsimp only [acc1, prev, varOf, colorOf, kept]
                              rw [List.length_append, List.length_singleton]; nlinarith
                            refine ⟨by rw [List.length_append, List.length_singleton, hlen], ?_, ?_, fun j hj => ?_⟩
                            · simpa only [acc1, D, xv, cLq, cRq, prev, varOf, colorOf, kept] using hval1
                            · simpa only [acc1, D, xv, cLq, cRq, prev, varOf, colorOf, kept] using hlen_acc1
                            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
                            · exact hpres_inv acc1 (some (Sum.inr prev.1.length)) (Nat.le_of_lt hq_acc1)
                                (fun i h1 _ => by simp [acc1, List.getElem_append_left h1]) j hjm
                            · intro hj_lt _
                              refine ⟨Sum.inr prev.1.length, getElem?_append_singleton_self hlen,
                                hq_acc1, by rw [hcl_acc1]; exact hntD, fun l hl hql => ?_, fun l hl hnq => ?_⟩
                              · rw [hcl_acc1] at hl; obtain ⟨lt, htc, hcol, hvl, hsl⟩ := hD_ex l hl hql
                                exact ⟨lt, hst_cl ▸ htc, hcol, hvl, hsl⟩
                              · rw [hcl_acc1] at hl; exact hD_univ l hl hnq
                          · have hntD_f : isNonTaut D = false := Bool.eq_false_iff.mpr hntD
                            have hntD_f' := hntD_f; dsimp only [D, xv, cLq, cRq, prev, varOf, colorOf, kept] at hntD_f'
                            simp only [hntD_f', Bool.false_eq_true, ↓reduceIte]
                            obtain ⟨l_t, hfnd_t, hl_t, hs_t, hneg_t⟩ := findTautPosLit_isSome_of_nonTaut_false hntD_f
                            rw [hfnd_t]; dsimp only
                            have hlt_ex : quantOf P l_t.var = some .exist := by
                              by_contra hnq
                              have h1 := hD_univ l_t hl_t hnq
                              have h2 := hD_univ { var := l_t.var, sign := false } hneg_t hnq; rw [hs_t] at h1
                              have hb1 : lookupUAssign α₀ l_t.var = false := by simpa using h1.2.2
                              have hb2 : lookupUAssign α₀ l_t.var = true := by simpa using h2.2.2
                              rw [hb1] at hb2; cases hb2
                            refine ⟨by simp [hlen], hval, by nlinarith, fun j hj => ?_⟩
                            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
                            · exact hpres_inv prev.1 (some (Sum.inl l_t.var)) (Nat.le_refl _)
                                (fun _ _ _ => rfl) j hjm
                            · intro hj_lt _
                              obtain ⟨lt1, htc1, hc1, hv1, hs1⟩ := hD_ex l_t hl_t hlt_ex
                              obtain ⟨lt2, htc2, hc2, hv2, hs2⟩ := hD_ex { var := l_t.var, sign := false } hneg_t hlt_ex
                              rw [hs_t] at hs1
                              exact ⟨Sum.inl l_t.var, getElem?_append_singleton_self hlen,
                                hlt_ex, lt1, hst_cl ▸ htc1, lt2, hst_cl ▸ htc2, hc1, hc2, hv1, hv2, hs1, hs2⟩
                        · have hmR' := hmR_q; dsimp only [xv, cRq, prev, varOf, colorOf, kept] at hmR'
                          simp only [decide_eq_true hmL', decide_eq_false hmR',
                            Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                          exact hno_ext (Sum.inr qR) (pi3InvDataAt_resolve_miss hsubR_m hrR_sp hmR_q)
                      · have hmL' := hmL_q; dsimp only [xv, cLq, prev, varOf, colorOf, kept] at hmL'
                        simp only [decide_eq_false hmL', Bool.not_false, ↓reduceIte]
                        exact hno_ext (Sum.inr qL) (pi3InvDataAt_resolve_miss hsubL_m hrL_sp hmL_q)
            · have hne_cv : ((fun k : Fin π.annVars.length => (π.annVars[k.val]).annot) v != α₀) = true := by
                simpa [colorOf, beq_iff_eq] using hcv
              simp only [hne_cv, ↓reduceIte]; dsimp only [colorOf] at hcv hm_all
              simp only [beq_false_of_ne hcv, Bool.false_eq_true, ↓reduceIte] at hm_all
              have hside_done : ∀ {iSide : Nat} (hiSide : iSide < m') (hs : Bool)
                  (hsub : ∀ lt ∈ (π.dagProof.steps[iSide]'(by omega)).clause,
                    lt = ⟨v, hs⟩ ∨ lt ∈ (π.dagProof.steps[m']'hm_lt).clause)
                  {rS : Sum Nat Nat} (hrS : pi3InvDataAt P π.annVars u₁Vars colorOf varOf α₀
                    π.dagProof.steps prev.1 rS iSide (by omega)),
                  (prev.2 ++ [some rS]).length = m' + 1 ∧ qbfStepsValid false Φ [] prev.1 = true ∧
                  prev.1.length ≤ (u₂Vars.length + 1) * (m' + 1) ∧
                  ∀ j < m' + 1, ∀ (hj : j < π.dagProof.steps.length), kept[j]? = some true →
                    ∃ r, getOpt (prev.2 ++ [some rS]) j = some (some r) ∧
                      pi3InvDataAt P π.annVars u₁Vars colorOf varOf α₀ π.dagProof.steps prev.1 r j hj := by
                intro iSide _ _ hsub rS hrS
                refine ⟨by rw [List.length_append, List.length_singleton, hlen], hval, by nlinarith, fun j hj => ?_⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
                · exact hpres_inv prev.1 (some rS) (Nat.le_refl _) (fun _ _ _ => rfl) j hjm
                · intro _ _; exact ⟨rS, getElem?_append_singleton_self hlen, pi3InvDataAt_resolve_other hcv hsub hrS⟩
              by_cases hbL : kept[iL]?.getD false = true
              · obtain ⟨rL, hrL_eq, hrL_sp⟩ := hinv iL hpm.1 (by omega) (option_getD_true_eq_some hbL)
                rw [show (if kept[iL]?.getD false then prev.2[iL]?.getD none else prev.2[iR]?.getD none) =
                  some rL by rw [hbL, hrL_eq]; rfl]
                exact hside_done hpm.1 true hsubL_m hrL_sp
              · have hbL_f : kept[iL]?.getD false = false := Bool.eq_false_iff.mpr hbL
                have hbR' : kept[iR]? = some true := option_getD_true_eq_some (by
                  rw [hbL_f, Bool.false_or] at hm_all; exact hm_all)
                obtain ⟨rR, hrR_eq, hrR_sp⟩ := hinv iR hpm.2 (by omega) hbR'
                rw [show (if kept[iL]?.getD false then prev.2[iL]?.getD none else prev.2[iR]?.getD none) =
                  some rR by rw [hbL_f, hrR_eq]; rfl]
                exact hside_done hpm.2 false hsubR_m hrR_sp

/-- **Simulation `∀Exp+Res ≤_p Q-Res` on `Π_3` (hence `Σ_2` and `Π_2`):**
Every `ForallExpResProof Φ` over a `Π_3` prefix (`∀ U₁ ∃ X ∀ U₂`) compiles into a `QResProof Φ`
of size `≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1`. -/
def pi3_forallExpRes_to_qRes {Φ : PCNF} (hPi3 : IsPi3 Φ.qprefix) (π : ForallExpResProof Φ) :
    { π' : QResProof Φ // π'.size ≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1 } := by
  let P := Φ.qprefix
  let splitLev := P.findIdx (fun p => p.1 == .exist)
  let u₁Vars := (P.filter fun p => (p.1 == .univ) && decide (levelOf P p.2 < splitLev)).map Prod.snd
  let u₂Vars := (P.filter fun p => (p.1 == .univ) && decide (splitLev ≤ levelOf P p.2)).map Prod.snd
  let colorOf : Fin π.annVars.length → List (Nat × Bool) := fun k => (π.annVars[k.val]).annot
  let varOf : Fin π.annVars.length → Nat := fun k => (π.annVars[k.val]).var
  have hpi3_split : (∀ x, quantOf P x = some .exist → precUnivVars P x = u₁Vars) ∧
      (∀ u ∈ u₁Vars, isOuterUniv P splitLev u = true) ∧
      (∀ u ∈ u₂Vars, quantOf P u = some .univ ∧ ∀ x, quantOf P x = some .exist → levelOf P x < levelOf P u) ∧
      (∀ u, quantOf P u = some .univ → u ∈ u₁Vars ∨ u ∈ u₂Vars) ∧ u₁Vars.Nodup := by
    classical
    obtain ⟨U₁, X, U₂, hP, hU1, hX, hU2⟩ := hPi3
    have hwf : (prefixVars (U₁ ++ X ++ U₂)).Nodup := by rw [← hP]; exact Φ.wf_prefix
    obtain ⟨hprec, hou, hnd1⟩ := pi3_precUnivVars_eq_u1 hwf hU1 hX hU2
    have hsplit_u2 := pi3_isPi3_splitLev ⟨U₁, X, U₂, rfl, hU1, hX, hU2⟩ hwf
    refine ⟨by simpa only [← hP] using hprec, by simpa only [← hP] using hou, fun u hu => ?_, fun u hqu => ?_,
      by simpa only [← hP] using hnd1⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu; have hpf := List.mem_filter.mp hp
      have hc := Bool.and_eq_true_iff.mp hpf.2; have hq := quantOf_eq_of_mem_nodup Φ.wf_prefix hpf.1
      rw [eq_of_beq hc.1] at hq
      exact ⟨hq, fun x hqx => by
        simpa only [← hP] using hsplit_u2.2 p.2 (by rw [← hP]; exact hq)
          (by simpa only [← hP] using of_decide_eq_true hc.2) x (by rw [← hP]; exact hqx)⟩
    · by_cases hlt : levelOf P u < splitLev
      · exact Or.inl (List.mem_map.mpr ⟨(.univ, u), List.mem_filter.mpr ⟨pair_mem_of_quantOf hqu,
          Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hlt⟩⟩, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨(.univ, u), List.mem_filter.mpr ⟨pair_mem_of_quantOf hqu,
          Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true (Nat.le_of_not_lt hlt)⟩⟩, rfl⟩)
  match hEmpty : π.instantiations.find? (fun inst => expandAxiom Φ π.annVars inst == some []) with
  | some (c₀, uMap₀) =>
      let uAllVars := (P.filter fun p => p.1 == .univ).map Prod.snd
      let initAcc : List QBFResStep := [.axiomClause c₀]; let res := stripClauseUnivRed P uAllVars 0 initAcc
      have hax : expandAxiom Φ π.annVars (c₀, uMap₀) = some [] := beq_iff_eq.mp (list_find?_some_pred
          (p := fun inst => expandAxiom Φ π.annVars inst == some []) hEmpty)
      obtain ⟨hc₀_in, hu_f⟩ : c₀ ∈ Φ.matrix ∧ univLitsFalsified P c₀ uMap₀ = true := by
        dsimp only [expandAxiom] at hax; split at hax
        · rename_i hc; exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1, (Bool.and_eq_true_iff.mp hc).2⟩
        · cases hax
      have hc₀_noex : ∀ l ∈ c₀, quantOf P l.var ≠ some .exist := fun l hl hql => by
        have hcond : (decide (c₀ ∈ Φ.matrix) && univLitsFalsified P c₀ uMap₀) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true hc₀_in, hu_f⟩
        dsimp only [expandAxiom] at hax; rw [hcond] at hax; simp only [↓reduceIte] at hax
        obtain ⟨_, _, hm⟩ := expandExistLits_complete_of_mem hax hl hql; cases hm
      have hc₀_nt : isNonTaut c₀ = true := by
        cases hnt : isNonTaut c₀ with
        | true => rfl
        | false =>
            obtain ⟨l, hl, hnq, _, _⟩ := isNonTaut_univLitsFalsified_taut hu_f hnt
            rcases hq : quantOf P l.var with _ | (_ | _)
            · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) (Φ.wf_matrix c₀ hc₀_in l hl))
            · exact False.elim (hc₀_noex l hl hq)
            · exact False.elim (hnq hq)
      have hvs : ∀ u ∈ uAllVars, quantOf P u = some .univ := fun u hu => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu; have hpf := List.mem_filter.mp hp
        have hq := quantOf_eq_of_mem_nodup Φ.wf_prefix hpf.1; rw [eq_of_beq hpf.2] at hq; exact hq
      have hinit_val : qbfStepsValid false Φ [] initAcc = true := by
        simp [initAcc, qbfStepsValid, QBFResStep.isValid, hc₀_in, hc₀_nt]
      obtain ⟨hs_val, hs_len, hs_lt, hs_rest⟩ := stripClauseUnivRed_spec uAllVars hvs 0 initAcc hinit_val
        (by simp [initAcc]) hc₀_nt (fun u _ l hl hql => False.elim (hc₀_noex l hl hql))
      obtain ⟨_, hs_notu, hs_sub, _⟩ := hs_rest hs_lt
      have hnil_res : (res.1[res.2]'hs_lt).clause = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr; intro l hl
        have hlc : l ∈ c₀ := hs_sub l hl; rcases hq : quantOf P l.var with _ | (_ | _)
        · exact (quantOf_eq_none_iff_not_mem.mp hq) (Φ.wf_matrix c₀ hc₀_in l hlc)
        · exact hc₀_noex l hlc hq
        · exact hs_notu l.var (List.mem_map.mpr
            ⟨(.univ, l.var), List.mem_filter.mpr ⟨pair_mem_of_quantOf hq, rfl⟩, rfl⟩) l hl rfl
      have hne_res : res.1 ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hs_lt)
      have hlen_uAll : uAllVars.length ≤ P.length := by
        dsimp only [uAllVars]; rw [List.length_map]; exact List.Sublist.length_le List.filter_sublist
      have hres_last_idx : res.2 + 1 = res.1.length := stripClauseUnivRed_last_idx P uAllVars initAcc 0 rfl
      have hlast_nil : (res.1.getLast hne_res).clause = [] := by
        rw [List.getLast_eq_getElem]; simp only [show res.1.length - 1 = res.2 by omega]; exact hnil_res
      have hsz : res.1.length ≤ (P.length + 1) * π.size + P.length + 1 := by
        have h1 : res.1.length ≤ 1 + uAllVars.length := by simpa only [initAcc, List.length_singleton] using hs_len
        have hmul : P.length + 1 ≤ (P.length + 1) * π.size := by nlinarith [π.one_le_size]
        omega
      exact ⟨⟨res.1, hs_val, hne_res, hlast_nil⟩, hsz⟩
  | none =>
      let colors := π.instantiations.map fun inst => u₁Vars.map fun u => (u, lookupUAssign inst.2 u)
      have hno_empty : ∀ inst ∈ π.instantiations, expandAxiom Φ π.annVars inst ≠ some [] := fun inst hinst heq => by
        have hnone := List.find?_eq_none.mp hEmpty inst hinst; simp [heq] at hnone
      have hmono : ∀ ec, DAGResStep.axiomClause ec ∈ π.dagProof.steps →
          ∃ α ∈ colors, ec.all (fun lt => decide (colorOf lt.var == α)) = true := by
        intro ec hs; obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hs
        have hvj := dagStepsValid_getElem_valid π.dagProof.valid hj; rw [hjs] at hvj
        obtain ⟨⟨c, uMap⟩, hinst_in, hax⟩ := List.mem_filterMap.mp (of_decide_eq_true hvj)
        refine ⟨u₁Vars.map fun u => (u, lookupUAssign uMap u),
          List.mem_map.mpr ⟨(c, uMap), hinst_in, rfl⟩, List.all_eq_true.mpr fun lt hlt => ?_⟩
        dsimp only [expandAxiom] at hax; split at hax
        · obtain ⟨l, _, hql, ha, _⟩ := expandExistLits_mem_of_some hax hlt
          have hc_annot : colorOf lt.var = u₁Vars.map fun u => (u, lookupUAssign uMap u) := by
            dsimp only [colorOf]; rw [ha]; dsimp only [annotOf]; rw [hpi3_split.1 l.var hql]
          simp [hc_annot]
        · cases hax
      have hpreds := dagStepsValid_preds_lt π.dagProof.valid
      have hlast_idx : π.dagProof.steps.length - 1 < π.dagProof.steps.length :=
        Nat.sub_lt π.dagProof.one_le_size (Nat.zero_lt_succ 0)
      let α₀ := findKeptColor colorOf colors π.dagProof.steps
      have hkept_full : getOpt (dagKeptList colorOf α₀ π.dagProof.steps []) (π.dagProof.steps.length - 1) = some true :=
        findKeptColor_spec colorOf colors π.dagProof.steps π.dagProof.one_le_size hmono hpreds
      dsimp only [getOpt] at hkept_full
      have hres_all := pi3ForallLoop_inv π u₁Vars u₂Vars α₀ hpi3_split.1 hpi3_split.2.2.1
        hpi3_split.2.2.2.1 hpi3_split.2.2.2.2 hno_empty π.dagProof.steps.length (Nat.le_refl _)
      let outAll := pi3ForallLoop Φ π.annVars π.instantiations u₂Vars colorOf varOf α₀
        (dagKeptList colorOf α₀ π.dagProof.steps []) π.dagProof.steps π.dagProof.steps.length
      have hnil_step : (π.dagProof.steps[π.dagProof.steps.length - 1]'hlast_idx).clause = [] := by
        rw [← List.getLast_eq_getElem π.dagProof.nonempty]; exact π.dagProof.last_nil
      let qLast : Nat := match outAll.2[π.dagProof.steps.length - 1]? with
        | some (some (Sum.inr q)) => q | _ => 0
      have hrLast_sp : pi3InvDataAt P π.annVars u₁Vars colorOf varOf α₀ π.dagProof.steps
          outAll.1 (Sum.inr qLast) (π.dagProof.steps.length - 1) hlast_idx := by
        rcases hres_all.2.2.2 (π.dagProof.steps.length - 1) hlast_idx hlast_idx hkept_full with ⟨rLast, hr_eq, hr_sp⟩
        cases rLast with
        | inl y => obtain ⟨_, lt1, hlt1, _⟩ := hr_sp; exfalso; rw [hnil_step] at hlt1; cases hlt1
        | inr q => have hq_eq : qLast = q := (by dsimp only [qLast]; rw [hr_eq]); subst hq_eq; exact hr_sp
      have hq_lt : qLast < outAll.1.length := hrLast_sp.1
      have hq_noex : ∀ l ∈ (outAll.1[qLast]'hq_lt).clause, quantOf P l.var ≠ some .exist :=
        fun l hl hql => by obtain ⟨lt, hlt, _⟩ := hrLast_sp.2.2.1 l hl hql; rw [hnil_step] at hlt; cases hlt
      let stripped := stripClauseUnivRed P u₁Vars qLast outAll.1
      obtain ⟨hs1_val, hs1_len, hs1_lt, hs1_rest⟩ := stripClauseUnivRed_spec u₁Vars (fun u hu => by
          have hou := hpi3_split.2.1 u hu; simp only [isOuterUniv, Bool.and_eq_true, beq_iff_eq] at hou; exact hou.1)
          qLast outAll.1 hres_all.2.1 hq_lt hrLast_sp.2.1 (fun u _ l hl hql => False.elim (hq_noex l hl hql))
      have hs1_lt' : stripped.2 < stripped.1.length := hs1_lt; obtain ⟨_, hs1_notu, hs1_sub, _⟩ := hs1_rest hs1_lt
      have hnil_str : (stripped.1[stripped.2]'hs1_lt').clause = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr; intro l hl
        have hl_orig := hs1_sub l hl; exact hs1_notu l.var (hrLast_sp.2.2.2 l hl_orig (hq_noex l hl_orig)).1 l hl rfl
      let finalSteps := stripped.1.take (stripped.2 + 1)
      have hfinal_val : qbfStepsValid false Φ [] finalSteps = true := qbfStepsValid_take (stripped.2 + 1) hs1_val
      have hfinal_ne : finalSteps ≠ [] :=
        List.ne_nil_of_length_pos (by dsimp only [finalSteps]; rw [List.length_take]; omega)
      have hfinal_last : (finalSteps.getLast hfinal_ne).clause = [] := by
        rw [List.getLast_eq_getElem]
        have hlen_f : finalSteps.length = stripped.2 + 1 := by
          dsimp only [finalSteps]; rw [List.length_take]; exact Nat.min_eq_left hs1_lt'
        simp only [hlen_f, Nat.add_sub_cancel]
        have hget : finalSteps[stripped.2]'(by rw [hlen_f]; omega) = stripped.1[stripped.2]'hs1_lt' := by
          dsimp only [finalSteps]; exact List.getElem_take
        rw [hget]; exact hnil_str
      have hfinal_sz : finalSteps.length ≤ (P.length + 1) * π.size + P.length + 1 := by
        have ht_le : finalSteps.length ≤ stripped.1.length := by
          dsimp only [finalSteps]; rw [List.length_take]; exact Nat.min_le_right _ _
        have hu_sum : u₁Vars.length + u₂Vars.length ≤ P.length := by
          have hnd_u12 : (u₁Vars ++ u₂Vars).Nodup := by
            refine List.nodup_append.mpr ⟨hpi3_split.2.2.2.2,
              List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) Φ.wf_prefix, ?_⟩
            intro a ha b hb heq; subst heq; obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
            obtain ⟨pb, hpb, hpeq⟩ := List.mem_map.mp hb
            have hlt : levelOf P pa.2 < splitLev :=
              of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hpa).2).2
            have hge : splitLev ≤ levelOf P pb.2 :=
              of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hpb).2).2
            rw [← hpeq] at hlt; omega
          have hsub_P : ∀ u ∈ u₁Vars ++ u₂Vars, u ∈ prefixVars P := fun u hu => by
            rcases List.mem_append.mp hu with h1 | h2 <;>
              (obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ‹_›; exact List.mem_map_of_mem (List.mem_filter.mp hp).1)
          simpa only [List.length_append, prefixVars, List.length_map] using
            List.Nodup.length_le_of_subset hnd_u12 hsub_P
        have hmul : (u₂Vars.length + 1) * π.size ≤ (P.length + 1) * π.size := Nat.mul_le_mul_right _ (by omega)
        have h1 : stripped.1.length ≤ outAll.1.length + u₁Vars.length := hs1_len
        have h2 : outAll.1.length ≤ (u₂Vars.length + 1) * π.size := hres_all.2.2.1; omega
      exact ⟨⟨finalSteps, hfinal_val, hfinal_ne, hfinal_last⟩, hfinal_sz⟩

/-- **Mutual Linear `p`-Simulation on `Π_3` (`Q-Res ≡_p ∀Exp+Res`):**
On every closed `PCNF` with a `Π_3` quantifier prefix (`∀ U₁ ∃ X ∀ U₂`), `Q-Res` and `∀Exp+Res`
polynomially simulate each other with explicit linear bounds. -/
theorem pi3_qRes_forallExp_mutual_p_sim {Φ : PCNF} (hPi3 : IsPi3 Φ.qprefix) :
    (∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ π.size) ∧ (∀ π : ForallExpResProof Φ,
      ∃ π' : QResProof Φ, π'.size ≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1) :=
  ⟨fun π => let r := pi3_qRes_to_forallExpRes hPi3 π; ⟨r.1, r.2⟩,
   fun π => let r := pi3_forallExpRes_to_qRes hPi3 π; ⟨r.1, r.2⟩⟩

/-- **Mutual Linear `p`-Simulation on `Σ_2` (`∃ X ∀ U`) (`Q-Res ≡_p ∀Exp+Res`):** -/
theorem sigma2_qRes_forallExp_mutual_p_sim {Φ : PCNF} (hS2 : IsSigma2 Φ.qprefix) :
    (∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ π.size) ∧ (∀ π : ForallExpResProof Φ,
      ∃ π' : QResProof Φ, π'.size ≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1) :=
  pi3_qRes_forallExp_mutual_p_sim (isSigma2_to_isPi3 hS2)

/-- **Mutual Linear `p`-Simulation on `Π_2` (`∀ U ∃ X`) (`Q-Res ≡_p ∀Exp+Res`):** -/
theorem pi2_qRes_forallExp_mutual_p_sim {Φ : PCNF} (hP2 : IsPi2 Φ.qprefix) :
    (∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ π.size) ∧ (∀ π : ForallExpResProof Φ,
      ∃ π' : QResProof Φ, π'.size ≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1) :=
  pi3_qRes_forallExp_mutual_p_sim (isPi2_to_isPi3 hP2)

/-! ## Section 3: `Σ_3` Quadratic `Q-Res ≤_p ∀Exp+Res` Simulation & Strict Asymmetry -/

private def isZVarP (P : Prefix) (v : Nat) : Bool := (quantOf P v == some .exist) &&
  P.any (fun p => (p.1 == .univ) && decide (levelOf P p.2 < levelOf P v))

private def hasZLitP (P : Prefix) (c : QClause) : Bool := c.any fun l => isZVarP P l.var

private theorem isSigma3_z_props {P : Prefix} (hS3 : IsSigma3 P) (hnd : (prefixVars P).Nodup) :
    (∀ x, quantOf P x = some .exist → isZVarP P x = false → precUnivVars P x = []) ∧
    (∀ u z, quantOf P u = some .univ → isZVarP P z = true → levelOf P u < levelOf P z) := by
  classical obtain ⟨P_X, P_U, P_Z, rfl, hX, hU, hZ⟩ := hS3
  obtain ⟨hpX, hpU, hpZ⟩ := prefix_split3_props rfl hnd hX hU hZ
  refine ⟨fun x hqx hnz => List.eq_nil_iff_forall_not_mem.mpr fun u hu => ?_, fun u z hqu hzz => ?_⟩
  · obtain ⟨hqu, hlt⟩ := (mem_precUnivVars_iff hnd).mp hu
    have hany : (P_X ++ P_U ++ P_Z).any (fun p =>
        (p.1 == .univ) && decide (levelOf (P_X ++ P_U ++ P_Z) p.2 < levelOf (P_X ++ P_U ++ P_Z) x)) = true :=
      List.any_eq_true.mpr ⟨(.univ, u), pair_mem_of_quantOf hqu,
        by dsimp only; simp only [beq_self_eq_true, Bool.true_and, decide_eq_true hlt]⟩
    dsimp only [isZVarP] at hnz; rw [hqx, hany] at hnz; cases hnz
  · simp only [isZVarP, Bool.and_eq_true, beq_iff_eq] at hzz
    have hu_mem := mem_vars_of_quantOf_eq_some hqu; have hz_mem := mem_vars_of_quantOf_eq_some hzz.1
    simp only [prefixVars, List.map_append, List.mem_append] at hu_mem hz_mem
    rcases hu_mem with (hu1 | hu2) | hu3
    · exfalso; have := (hpX u hu1).1; rw [hqu] at this; cases this
    · have hu_lev := (hpU u hu2).2.2; rcases hz_mem with (hz1 | hz2) | hz3
      · exfalso; obtain ⟨⟨qp, vp⟩, hp_in, hpc⟩ := List.any_eq_true.mp hzz.2
        have hqp : qp = .univ := eq_of_beq (Bool.and_eq_true_iff.mp hpc).1
        have hlt := of_decide_eq_true (Bool.and_eq_true_iff.mp hpc).2; dsimp only at hlt
        have hq_vp : quantOf (P_X ++ P_U ++ P_Z) vp = some .univ := hqp ▸ quantOf_eq_of_mem_nodup hnd hp_in
        have hvp : vp ∈ prefixVars (P_X ++ P_U ++ P_Z) := List.mem_map.mpr ⟨(qp, vp), hp_in, rfl⟩
        simp only [prefixVars, List.map_append, List.mem_append] at hvp
        have hlev_vp : P_X.length ≤ levelOf (P_X ++ P_U ++ P_Z) vp := by
          rcases hvp with (h1 | h2) | h3
          · exfalso; have := (hpX vp h1).1; rw [hq_vp] at this; cases this
          · exact (hpU vp h2).2.1
          · exfalso; have := (hpZ vp h3).1; rw [hq_vp] at this; cases this
        have := (hpX z hz1).2; omega
      · exfalso; have := (hpU z hz2).1; rw [hzz.1] at this; cases this
      · have hz_lev := (hpZ z hz3).2; omega
    · exfalso; have := (hpZ u hu3).1; rw [hqu] at this; cases this

private def eraseDupAnnAux : List AnnVar → List AnnVar → List AnnVar
  | acc, [] => acc
  | acc, x :: xs => if x ∈ acc then eraseDupAnnAux acc xs else eraseDupAnnAux (acc ++ [x]) xs

private theorem mem_eraseDupAnnAux {acc xs : List AnnVar} {x : AnnVar} :
    x ∈ eraseDupAnnAux acc xs ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [eraseDupAnnAux]
  | cons a as ih =>
      dsimp only [eraseDupAnnAux]
      by_cases ha : a ∈ acc
      · simp only [ha, ↓reduceIte, ih, List.mem_cons]
        constructor
        · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
        · rintro (h | (hx | h)) <;> [exact Or.inl h; exact Or.inl (hx ▸ ha); exact Or.inr h]
      · simp only [ha, ↓reduceIte, ih, List.mem_append, List.mem_cons,
          List.mem_nil_iff, or_false]
        constructor
        · rintro ((h | hx) | h) <;> [exact Or.inl h; exact Or.inr (Or.inl hx); exact Or.inr (Or.inr h)]
        · rintro (h | (hx | h)) <;>
            [exact Or.inl (Or.inl h); exact Or.inl (Or.inr hx); exact Or.inr h]

private theorem nodup_eraseDupAnnAux {acc xs : List AnnVar} (hacc : acc.Nodup) : (eraseDupAnnAux acc xs).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a as ih =>
      dsimp only [eraseDupAnnAux]
      by_cases ha : a ∈ acc
      · simp only [ha, ↓reduceIte]; exact ih hacc
      · simp only [ha, ↓reduceIte]
        exact ih (List.nodup_append.mpr ⟨hacc, List.nodup_singleton a,
          fun u hu v hv heq => ha (by obtain rfl := List.mem_singleton.mp hv; exact heq ▸ hu)⟩)

private def sigma3ConeStep {annVars : List AnnVar} (Φ : PCNF) (uMap : List (Nat × Bool))
    (S : List QBFResStep) (memo : List (Option Nat)) (j : Nat)
    (acc : List (DAGResStep annVars.length)) (cone : List (Option Nat)) :
    List (DAGResStep annVars.length) × List (Option Nat) :=
  if hj : j < S.length then
    let st := S[j]
    if !hasZLitP Φ.qprefix st.clause then
      (acc, cone ++ [memo[j]?.getD none])
    else if !(st.clause.all fun l =>
        if quantOf Φ.qprefix l.var == some .univ then !(lookupUAssign uMap l.var == l.sign) else true) then
      (acc, cone ++ [none])
    else
      match st with
      | .axiomClause c =>
          match expandAxiom Φ annVars (c, uMap) with
          | some ec => (acc ++ [.axiomClause ec], cone ++ [some acc.length])
          | none => (acc, cone ++ [none])
      | .univRed _ _ _ => (acc, cone ++ [none])
      | .resolve piv iL iR _ =>
          match cone[iL]?, cone[iR]? with
          | some (some oL), some (some oR) =>
              if hoL : oL < acc.length then
                if hoR : oR < acc.length then
                  match indexOfAnnVar? annVars (annotOf Φ.qprefix piv uMap) with
                  | some av => let res := appendDAGResolveOrReuse acc av oL oR hoL hoR; (res.1, cone ++ [some res.2])
                  | none => (acc, cone ++ [none])
                else (acc, cone ++ [none])
              else (acc, cone ++ [none])
          | _, _ => (acc, cone ++ [none])
  else (acc, cone)

private def sigma3ConeLoop {annVars : List AnnVar} (Φ : PCNF) (uMap : List (Nat × Bool))
    (S : List QBFResStep) (memo : List (Option Nat)) (initAcc : List (DAGResStep annVars.length)) :
    Nat → List (DAGResStep annVars.length) × List (Option Nat)
  | 0 => (initAcc, [])
  | j + 1 => let prev := sigma3ConeLoop Φ uMap S memo initAcc j; sigma3ConeStep Φ uMap S memo j prev.1 prev.2

private def sigma3OuterStep {annVars : List AnnVar} (Φ : PCNF) (S : List QBFResStep)
    (k : Nat) (acc : List (DAGResStep annVars.length)) (memo : List (Option Nat)) :
    List (DAGResStep annVars.length) × List (Option Nat) :=
  if hk : k < S.length then
    let st := S[k]
    if hasZLitP Φ.qprefix st.clause then
      (acc, memo ++ [none])
    else
      match st with
      | .axiomClause c =>
          let uMap := falsifyUClausePred Φ.qprefix (fun _ => true) c
          match expandAxiom Φ annVars (c, uMap) with
          | some ec => (acc ++ [.axiomClause ec], memo ++ [some acc.length])
          | none => (acc, memo ++ [none])
      | .univRed _ pIdx _ => (acc, memo ++ [memo[pIdx]?.getD none])
      | .resolve piv iL iR c =>
          if isZVarP Φ.qprefix piv then
            let uMap := falsifyUClausePred Φ.qprefix (fun _ => true) c
            let replay := sigma3ConeLoop Φ uMap S memo acc k
            match replay.2[iL]?, replay.2[iR]? with
            | some (some oL), some (some oR) =>
                if hoL : oL < replay.1.length then
                  if hoR : oR < replay.1.length then
                    match indexOfAnnVar? annVars (annotOf Φ.qprefix piv uMap) with
                    | some av =>
                        let res := appendDAGResolveOrReuse replay.1 av oL oR hoL hoR
                        (res.1, memo ++ [some res.2])
                    | none => (replay.1, memo ++ [none])
                  else (replay.1, memo ++ [none])
                else (replay.1, memo ++ [none])
            | _, _ => (replay.1, memo ++ [none])
          else
            match memo[iL]?, memo[iR]? with
            | some (some oL), some (some oR) =>
                if hoL : oL < acc.length then
                  if hoR : oR < acc.length then
                    match indexOfAnnVar? annVars (annotOf Φ.qprefix piv []) with
                    | some av =>
                        let res := appendDAGResolveOrReuse acc av oL oR hoL hoR
                        (res.1, memo ++ [some res.2])
                    | none => (acc, memo ++ [none])
                  else (acc, memo ++ [none])
                else (acc, memo ++ [none])
            | _, _ => (acc, memo ++ [none])
  else (acc, memo)

private def sigma3OuterLoop {annVars : List AnnVar} (Φ : PCNF) (S : List QBFResStep) :
    Nat → List (DAGResStep annVars.length) × List (Option Nat)
  | 0 => ([], [])
  | k + 1 => let prev := sigma3OuterLoop Φ S k; sigma3OuterStep Φ S k prev.1 prev.2

private theorem sigma3ConeStep_bounds {annVars : List AnnVar} (Φ : PCNF) (uMap : List (Nat × Bool))
    (S : List QBFResStep) (memo : List (Option Nat)) (j : Nat)
    (acc : List (DAGResStep annVars.length)) (cone : List (Option Nat)) :
    let res := sigma3ConeStep Φ uMap S memo j acc cone
    acc.length ≤ res.1.length ∧ res.1.length ≤ acc.length + 1 ∧
    res.2.length = (if j < S.length then cone.length + 1 else cone.length) := by
  dsimp only [sigma3ConeStep]; by_cases hj : j < S.length
  · simp only [hj, ↓reduceDIte]
    by_cases h1 : (!hasZLitP Φ.qprefix S[j].clause) = true
    · simp only [h1, ↓reduceIte, Nat.le_refl, true_and, List.length_append, List.length_singleton, and_true]; omega
    · have h1f : (!hasZLitP Φ.qprefix S[j].clause) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!(S[j].clause.all fun l =>
          if quantOf Φ.qprefix l.var == some .univ then !(lookupUAssign uMap l.var == l.sign) else true)) = true
      · simp only [h2, ↓reduceIte, Nat.le_refl, true_and, List.length_append, List.length_singleton, and_true]; omega
      · have h2f : (!(S[j].clause.all fun l =>
            if quantOf Φ.qprefix l.var == some .univ then !(lookupUAssign uMap l.var == l.sign) else true)) = false :=
          Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte]
        cases S[j] with
        | axiomClause c => dsimp only; split <;> simp
        | univRed _ _ _ => simp
        | resolve piv iL iR _ =>
            dsimp only
            rcases cone[iL]? with _ | (_ | oL) <;> try simp
            rcases cone[iR]? with _ | (_ | oR) <;> try simp
            by_cases hoL : oL < acc.length <;> simp only [hoL, ↓reduceDIte] <;> try simp
            by_cases hoR : oR < acc.length <;> simp only [hoR, ↓reduceDIte] <;> try simp
            rcases indexOfAnnVar? annVars (annotOf Φ.qprefix piv uMap) with _ | av
            · simp
            · have hb := appendDAGResolveOrReuse_bounds acc av oL oR hoL hoR; exact ⟨hb.1, hb.2, by simp⟩
  · simp [hj]

private theorem sigma3OuterStep_bounds {annVars : List AnnVar} (Φ : PCNF) (S : List QBFResStep)
    (k : Nat) (acc : List (DAGResStep annVars.length)) (memo : List (Option Nat)) :
    let res := sigma3OuterStep Φ S k acc memo
    acc.length ≤ res.1.length ∧ res.1.length ≤ acc.length + k + 1 ∧
    res.2.length = (if k < S.length then memo.length + 1 else memo.length) := by
  have hcone_b : ∀ (uMap : List (Nat × Bool)) (m : Nat), m ≤ S.length →
      let r := sigma3ConeLoop Φ uMap S memo acc m
      acc.length ≤ r.1.length ∧ r.1.length ≤ acc.length + m ∧ r.2.length = m := by
    intro uMap m hmS; induction m with
    | zero => exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
    | succ m' ihm =>
        obtain ⟨ih1, ih2, ih3⟩ := ihm (by omega)
        have hb := sigma3ConeStep_bounds Φ uMap S memo m'
          (sigma3ConeLoop Φ uMap S memo acc m').1 (sigma3ConeLoop Φ uMap S memo acc m').2
        dsimp only [sigma3ConeLoop]; have hm'S : m' < S.length := by omega
        refine ⟨Nat.le_trans ih1 hb.1, Nat.le_trans hb.2.1 (by omega), ?_⟩
        rw [hb.2.2]; simp only [hm'S, ↓reduceIte, ih3]
  have hres_pair : ∀ (a0 : List (DAGResStep annVars.length)) (mp : List (Option Nat))
      (iL iR : Nat) (av? : Option (Fin annVars.length)),
      let res := match mp[iL]?, mp[iR]? with
        | some (some oL), some (some oR) =>
            if hoL : oL < a0.length then
              if hoR : oR < a0.length then
                match av? with
                | some av => let r := appendDAGResolveOrReuse a0 av oL oR hoL hoR; (r.1, memo ++ [some r.2])
                | none => (a0, memo ++ [none])
              else (a0, memo ++ [none])
            else (a0, memo ++ [none])
        | _, _ => (a0, memo ++ [none])
      a0.length ≤ res.1.length ∧ res.1.length ≤ a0.length + 1 ∧ res.2.length = memo.length + 1 := by
    intro a0 mp iL iR av?
    rcases mp[iL]? with _ | (_ | oL) <;> try simp
    rcases mp[iR]? with _ | (_ | oR) <;> try simp
    by_cases hoL : oL < a0.length <;> simp only [hoL, ↓reduceDIte] <;> try simp
    by_cases hoR : oR < a0.length <;> simp only [hoR, ↓reduceDIte] <;> try simp
    rcases av? with _ | av
    · simp
    · have hb := appendDAGResolveOrReuse_bounds a0 av oL oR hoL hoR; exact ⟨hb.1, hb.2, by simp⟩
  dsimp only [sigma3OuterStep]
  by_cases hk : k < S.length
  · simp only [hk, ↓reduceDIte]
    by_cases hzk : hasZLitP Φ.qprefix S[k].clause = true
    · simp only [hzk, ↓reduceIte]; exact ⟨Nat.le_refl _, by omega, by simp⟩
    · have hzk_f : hasZLitP Φ.qprefix S[k].clause = false := Bool.eq_false_iff.mpr hzk
      simp only [hzk_f, Bool.false_eq_true, ↓reduceIte]
      cases hsk : S[k] with
      | axiomClause c => dsimp only; split <;> (simp; try omega)
      | univRed _ _ _ => simp; omega
      | resolve piv iL iR c =>
          dsimp only; by_cases hz : isZVarP Φ.qprefix piv = true
          · simp only [hz, ↓reduceIte]; let uM := falsifyUClausePred Φ.qprefix (fun _ => true) c
            obtain ⟨hc1, hc2, _⟩ := hcone_b uM k (Nat.le_of_lt hk)
            obtain ⟨hb1, hb2, hb3⟩ := hres_pair _ (sigma3ConeLoop Φ uM S memo acc k).2 iL iR
              (indexOfAnnVar? annVars (annotOf Φ.qprefix piv uM))
            exact ⟨Nat.le_trans hc1 hb1, Nat.le_trans hb2 (by omega), hb3⟩
          · have hzf : isZVarP Φ.qprefix piv = false := Bool.eq_false_iff.mpr hz
            simp only [hzf, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hb1, hb2, hb3⟩ := hres_pair acc memo iL iR (indexOfAnnVar? annVars (annotOf Φ.qprefix piv []))
            exact ⟨hb1, Nat.le_trans hb2 (by omega), hb3⟩
  · simp [hk]; omega

private theorem sigma3ConeLoop_len_le {annVars : List AnnVar} (Φ : PCNF) (uMap : List (Nat × Bool))
    (S : List QBFResStep) (memo : List (Option Nat)) (initAcc : List (DAGResStep annVars.length))
    (m : Nat) :
    initAcc.length ≤ (sigma3ConeLoop Φ uMap S memo initAcc m).1.length := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ r ihr =>
      let prev := sigma3ConeLoop Φ uMap S memo initAcc r
      exact Nat.le_trans ihr (sigma3ConeStep_bounds Φ uMap S memo r prev.1 prev.2).1

private theorem sigma3Resolve_ok {P : Prefix} {annVars : List AnnVar} (hnd_ann : annVars.Nodup)
    (F : PigeonholeTreeResolution.CNF annVars.length) (acc : List (DAGResStep annVars.length))
    (hval : dagStepsValid F [] acc = true)
    {piv : Nat} {c cL cR : QClause} {uMapS uMapT : List (Nat × Bool)}
    {oL oR : Nat} (hoL : oL < acc.length) (hoR : oR < acc.length)
    {av : Fin annVars.length} (hav : annVars[av.val] = annotOf P piv uMapS)
    (hoL_sp : ∀ lt ∈ (acc[oL]'hoL).clause, ∃ l ∈ cL, quantOf P l.var = some .exist ∧
      annVars[lt.var.val] = annotOf P l.var uMapS ∧ lt.sign = l.sign)
    (hoR_sp : ∀ lt ∈ (acc[oR]'hoR).clause, ∃ l ∈ cR, quantOf P l.var = some .exist ∧
      annVars[lt.var.val] = annotOf P l.var uMapS ∧ lt.sign = l.sign)
    (hsubL : ∀ l ∈ cL, l = ⟨piv, true⟩ ∨ l ∈ c) (hsubR : ∀ l ∈ cR, l = ⟨piv, false⟩ ∨ l ∈ c)
    (hmemT : ∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMapT ∈ annVars)
    (hannot : ∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMapS = annotOf P l.var uMapT) :
    let res := appendDAGResolveOrReuse acc av oL oR hoL hoR
    dagStepsValid F [] res.1 = true ∧ res.1.length ≤ acc.length + 1 ∧
    ∃ (hi : res.2 < res.1.length), (∀ i (h1 : i < acc.length) (h2 : i < res.1.length),
        (res.1[i]'h2).clause = (acc[i]'h1).clause) ∧
      (∀ lt ∈ (res.1[res.2]'hi).clause, ∃ l ∈ c, quantOf P l.var = some .exist ∧
        annVars[lt.var.val] = annotOf P l.var uMapT ∧ lt.sign = l.sign) := by
  let target : PigeonholeTreeResolution.Clause annVars.length := c.filterMap fun l =>
    if quantOf P l.var == some .exist then
      (indexOfAnnVar? annVars (annotOf P l.var uMapT)).map fun kv => ⟨kv, l.sign⟩
    else none
  have hres := appendDAGResolveOrReuse_spec F acc hval av oL oR hoL hoR target
    (dagTargetSubSide hnd_ann hav hoL_sp hsubL hmemT hannot)
    (dagTargetSubSide hnd_ann hav hoR_sp hsubR hmemT hannot)
  obtain ⟨hv', hlen', ho_lt, hpres, hsub_t⟩ := hres
  exact ⟨hv', hlen', ho_lt, hpres, fun lt hlt => dagTarget_mem_spec (hsub_t lt hlt)⟩

private def sigma3OuterOK {annVars : List AnnVar} (P : Prefix) (S : List QBFResStep)
    (acc : List (DAGResStep annVars.length)) (memo : List (Option Nat)) (k : Nat) : Prop :=
  ∀ (hk : k < S.length), hasZLitP P (S[k]'hk).clause = false → ∃ oi, memo[k]? = some (some oi) ∧
      ∃ (hoi : oi < acc.length), ∀ lt ∈ (acc[oi]'hoi).clause, ∃ l ∈ (S[k]'hk).clause,
            quantOf P l.var = some .exist ∧ isZVarP P l.var = false ∧
            annVars[lt.var.val] = annotOf P l.var [] ∧ lt.sign = l.sign

private def sigma3ConeOK (P : Prefix) (annVars : List AnnVar) (uMap : List (Nat × Bool))
    (S : List QBFResStep) (r : List (DAGResStep annVars.length) × List (Option Nat))
    (j : Nat) : Prop :=
  ∀ (hjS : j < S.length), (!hasZLitP P (S[j]'hjS).clause ∨ (S[j]'hjS).clause.all (fun l =>
        if quantOf P l.var == some .univ then !(lookupUAssign uMap l.var == l.sign) else true)) →
    ∃ oi, r.2[j]? = some (some oi) ∧ ∃ (hoi : oi < r.1.length), ∀ lt ∈ (r.1[oi]'hoi).clause, ∃ l ∈ (S[j]'hjS).clause,
            quantOf P l.var = some .exist ∧ annVars[lt.var.val] = annotOf P l.var uMap ∧ lt.sign = l.sign

private def sigma3ClausesPreserved {m : Nat} (initAcc acc : List (DAGResStep m)) : Prop :=
  ∀ i (h1 : i < initAcc.length) (h2 : i < acc.length), (acc[i]'h2).clause = (initAcc[i]'h1).clause

private theorem sigma3ConeLoop_inv {Φ : PCNF} (hS3 : IsSigma3 Φ.qprefix) (π : QResProof Φ)
    (uMaps : List (List (Nat × Bool))) (annVars : List AnnVar) (hnd_ann : annVars.Nodup)
    (hmem_ann : ∀ {x : Nat} {uMap : List (Nat × Bool)}, quantOf Φ.qprefix x = some .exist → uMap = [] ∨ uMap ∈ uMaps →
      annotOf Φ.qprefix x uMap ∈ annVars)
    (insts : List (QClause × List (Nat × Bool)))
    (hinsts : ∀ c ∈ Φ.matrix, ∀ uMap ∈ uMaps, (c, uMap) ∈ insts)
    (k : Nat) (hk : k < π.steps.length) (uMap : List (Nat × Bool))
    (memo : List (Option Nat)) (initAcc : List (DAGResStep annVars.length))
    (hu_in : uMap ∈ uMaps)
    (hval_init : dagStepsValid (expandedCNF Φ annVars insts) [] initAcc = true)
    (hmemo : ∀ j < k, sigma3OuterOK Φ.qprefix π.steps initAcc memo j) :
    ∀ m ≤ k,
      let P := Φ.qprefix; let S := π.steps; let F := expandedCNF Φ annVars insts
      let r := sigma3ConeLoop Φ uMap S memo initAcc m
      dagStepsValid F [] r.1 = true ∧ r.2.length = m ∧ sigma3ClausesPreserved initAcc r.1 ∧
      ∀ j < m, sigma3ConeOK P annVars uMap S r j := by
  let P := Φ.qprefix
  let S := π.steps
  let F := expandedCNF Φ annVars insts
  have hz_props := isSigma3_z_props hS3 Φ.wf_prefix; dsimp only
  intro m
  induction m with
  | zero => intro _; exact ⟨hval_init, rfl, fun _ _ _ => rfl, fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ m' ih =>
      intro hm'; obtain ⟨hval_p, hlen_p, hpres_p, hinv_p⟩ := ih (by omega)
      let prev := sigma3ConeLoop Φ uMap S memo initAcc m'; dsimp only [sigma3ConeLoop]
      have hm_lt : m' < S.length := by dsimp only [S]; omega
      have hpres_step : ∀ (acc' : List (DAGResStep annVars.length)) (v : Option Nat), prev.1.length ≤ acc'.length →
          sigma3ClausesPreserved prev.1 acc' → ∀ j < m', sigma3ConeOK P annVars uMap S (acc', prev.2 ++ [v]) j := by
        intro acc' v hle hcl j hj hjS hcond; obtain ⟨oi, hoi_eq, hoi_lt, hoi_sp⟩ := hinv_p j hj hjS hcond
        have hoi_lt' : oi < acc'.length := Nat.lt_of_lt_of_le hoi_lt hle
        refine ⟨oi, by dsimp only [getOpt]; rw [List.getElem?_append_left (by rw [hlen_p]; exact hj)]; exact hoi_eq,
          hoi_lt', fun lt hlt => ?_⟩
        rw [hcl oi hoi_lt hoi_lt'] at hlt; exact hoi_sp lt hlt
      dsimp only [sigma3ConeStep]; rw [dite_eq_left_of_eq_true (eq_true hm_lt)]
      by_cases hnz : hasZLitP P (S[m']'hm_lt).clause = false
      · have hbnz : (!hasZLitP Φ.qprefix (π.steps[m']'hm_lt).clause) = true := by
          dsimp only [P, S] at hnz; simp [hnz]
        simp only [hbnz, ↓reduceIte]; obtain ⟨oi, hoi_eq, hoi_lt, hoi_sp⟩ := hmemo m' (by omega) hm_lt hnz
        have hgb : initAcc.length ≤ prev.1.length := sigma3ConeLoop_len_le Φ uMap S memo initAcc m'
        have hoi_lt' : oi < prev.1.length := Nat.lt_of_lt_of_le hoi_lt hgb
        refine ⟨hval_p, by simp [hlen_p], hpres_p, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
        · exact hpres_step prev.1 _ (Nat.le_refl _) (fun _ _ _ => rfl) j hjm
        · intro _ _
          refine ⟨oi, by rw [List.getElem?_append_right (Nat.le_of_eq hlen_p), hlen_p, Nat.sub_self,
            List.getElem?_cons_zero, hoi_eq]; rfl, hoi_lt', fun lt hlt => ?_⟩
          rw [hpres_p oi hoi_lt hoi_lt'] at hlt; obtain ⟨l, hl, hql, hlz, ha, hs⟩ := hoi_sp lt hlt
          refine ⟨l, hl, hql, ?_, hs⟩
          rw [ha]; dsimp only [annotOf]; rw [hz_props.1 l.var hql hlz]; simp only [List.map_nil]
      · have hz_t : hasZLitP P (S[m']'hm_lt).clause = true := Bool.eq_true_of_not_eq_false hnz
        have hz_t' : hasZLitP Φ.qprefix (π.steps[m']'hm_lt).clause = true := hz_t
        simp only [hz_t', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hu_ok : (S[m']'hm_lt).clause.all (fun l =>
            if quantOf P l.var == some .univ then !(lookupUAssign uMap l.var == l.sign) else true) = true
        · have hu_ok' : (π.steps[m']'hm_lt).clause.all (fun l =>
              if quantOf Φ.qprefix l.var == some .univ then !(lookupUAssign uMap l.var == l.sign) else true) =
              true := hu_ok
          simp only [hu_ok', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hvalm := qbfStepsValid_getElem_valid π.valid hm_lt
          cases hst : (S[m']'hm_lt) with
          | axiomClause c =>
              have hst_cl : (S[m']'hm_lt).clause = c := (by rw [hst]; rfl); rw [hst] at hvalm
              dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvalm
              have hc_in : c ∈ Φ.matrix := of_decide_eq_true (Bool.and_eq_true_iff.mp hvalm).1
              have hu_f : univLitsFalsified P c uMap = true := univLitsFalsified_iff.mpr fun l hl hql => by
                have h1 := List.all_eq_true.mp hu_ok l (hst_cl ▸ hl)
                simp only [hql, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
                cases hlu : lookupUAssign uMap l.var <;> cases hls : l.sign <;> simp_all
              obtain ⟨ec, hec, hec_iff⟩ := expandExistLits_spec hnd_ann
                (fun l _ hql => hmem_ann hql (Or.inr hu_in))
              have hax : expandAxiom Φ annVars (c, uMap) = some ec := by
                dsimp only [expandAxiom]; rw [decide_eq_true hc_in, hu_f]; exact hec
              have hec_in : ec ∈ F := List.mem_filterMap.mpr ⟨(c, uMap), hinsts c hc_in uMap hu_in, hax⟩
              have hval_next : dagStepsValid F [] (prev.1 ++ [.axiomClause ec]) = true :=
                dagStepsValid_append hval_p (by
                  simpa only [List.nil_append, dagStepsValid, DAGResStep.isValid, Bool.and_true, F]
                    using decide_eq_true hec_in)
              have hgb := sigma3ConeLoop_len_le Φ uMap S memo initAcc m'; dsimp only; rw [hax]; dsimp only
              refine ⟨hval_next, by simp [hlen_p], fun i h1 h2 => ?_, fun j hj => ?_⟩
              · have h1' : i < prev.1.length := Nat.lt_of_lt_of_le h1 hgb
                rw [List.getElem_append_left h1']; exact hpres_p i h1 h1'
              · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
                · exact hpres_step (prev.1 ++ [.axiomClause ec]) (some prev.1.length) (by simp)
                    (fun i h1 h2 => by simp [List.getElem_append_left h1]) j hjm
                · intro _ _
                  refine ⟨prev.1.length, getElem?_append_singleton_self hlen_p,
                    show prev.1.length < (prev.1 ++ [DAGResStep.axiomClause ec]).length from by
                      dsimp only [prev, P, S]; simp,
                    fun lt hlt => ?_⟩
                  have hlt' := mem_append_singleton_clause rfl hlt
                  obtain ⟨l, hl, hql, ha, hs⟩ := (hec_iff lt).mp hlt'; exact ⟨l, hst_cl ▸ hl, hql, ha, hs⟩
          | univRed u pIdx c =>
              exfalso
              obtain ⟨_, hp_S, hu_q, hlev, _, hc_sub⟩ := qbf_valid_univRed_preds hm_lt hst hvalm
              have hst_cl : (S[m']'hm_lt).clause = c := (by rw [hst]; rfl); rw [hst_cl] at hz_t
              obtain ⟨lz, hlz, hzz⟩ := List.any_eq_true.mp hz_t
              have hzq : quantOf Φ.qprefix lz.var = some .exist := eq_of_beq (Bool.and_eq_true_iff.mp hzz).1
              have hlt_lev : levelOf Φ.qprefix lz.var < levelOf Φ.qprefix u :=
                (hlev lz (hc_sub lz hlz).1).resolve_left fun h => h hzq
              dsimp only [P] at hu_q hzz; have := hz_props.2 u lz.var hu_q hzz; omega
          | resolve piv iL iR c =>
              have hst_cl : (S[m']'hm_lt).clause = c := (by rw [hst]; rfl)
              obtain ⟨hiL_lt, hiL_S, hiR_lt, hiR_S, hpiv_ex, hsubL, hsubR⟩ :=
                qbf_valid_resolve_preds hm_lt hst hvalm
              have hcond_side : ∀ {cS : QClause} {sgn : Bool}, (∀ l ∈ cS, l = ⟨piv, sgn⟩ ∨ l ∈ c) →
                  cS.all (fun l =>
                    if quantOf P l.var == some .univ then !(lookupUAssign uMap l.var == l.sign)
                    else true) = true := fun {cS sgn} hss => List.all_eq_true.mpr fun l hl => by
                rcases hss l hl with rfl | hlc
                · dsimp only [P]; rw [hpiv_ex]; rfl
                · exact List.all_eq_true.mp hu_ok l (hst_cl ▸ hlc)
              obtain ⟨oL, hoL_eq, hoL_lt, hoL_sp⟩ := hinv_p iL hiL_lt hiL_S (Or.inr (hcond_side hsubL))
              obtain ⟨oR, hoR_eq, hoR_lt, hoR_sp⟩ := hinv_p iR hiR_lt hiR_S (Or.inr (hcond_side hsubR))
              obtain ⟨av, hav⟩ := indexOfAnnVar?_eq_some_of_mem (hmem_ann hpiv_ex (Or.inr hu_in))
              have hav_eq := indexOfAnnVar?_getElem hav; dsimp only
              simp only [hoL_eq, hoR_eq, dite_eq_left_of_eq_true (eq_true hoL_lt),
                dite_eq_left_of_eq_true (eq_true hoR_lt), hav]
              obtain ⟨hv', hlen', ho_lt, hpres, hspec_t⟩ := sigma3Resolve_ok hnd_ann F prev.1
                hval_p hoL_lt hoR_lt hav_eq hoL_sp hoR_sp hsubL hsubR
                (fun l _ hql => hmem_ann hql (Or.inr hu_in)) (fun _ _ _ => rfl)
              have hrep_ge := (appendDAGResolveOrReuse_bounds prev.1 av oL oR hoL_lt hoR_lt).1
              have hgb := sigma3ConeLoop_len_le Φ uMap S memo initAcc m'
              refine ⟨hv', by simp [hlen_p], fun i h1 h2 => ?_, fun j hj => ?_⟩
              · have h1' := Nat.lt_of_lt_of_le h1 hgb; rw [hpres i h1' h2]; exact hpres_p i h1 h1'
              · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
                · exact hpres_step _ _ hrep_ge hpres j hjm
                · intro _ _
                  refine ⟨_, getElem?_append_singleton_self hlen_p, ho_lt, fun lt hlt => ?_⟩
                  obtain ⟨l, hl, hql, ha, hs⟩ := hspec_t lt hlt; exact ⟨l, hst_cl ▸ hl, hql, ha, hs⟩
        · have hu_f : (S[m']'hm_lt).clause.all (fun l =>
              if quantOf P l.var == some .univ then !(lookupUAssign uMap l.var == l.sign) else true) =
              false := Bool.eq_false_iff.mpr hu_ok
          have hu_f' : (π.steps[m']'hm_lt).clause.all (fun l =>
              if quantOf Φ.qprefix l.var == some .univ then !(lookupUAssign uMap l.var == l.sign) else true) =
              false := hu_f
          simp only [hu_f', Bool.not_false, ↓reduceIte]; refine ⟨hval_p, by simp [hlen_p], hpres_p, fun j hj => ?_⟩
          by_cases hjm : j = m'
          · intro hjS hcond; exfalso
            have hs_eq : π.steps[j]'hjS = S[m']'hm_lt := (by cases hjm; rfl); rw [hs_eq] at hcond
            rcases hcond with h1 | h2
            · have hzt : hasZLitP Φ.qprefix S[m'].clause = true := hz_t; rw [hzt] at h1; cases h1
            · rw [hu_f'] at h2; cases h2
          · exact hpres_step prev.1 none (Nat.le_refl _) (fun _ _ _ => rfl) j (by omega)

private theorem sigma3OuterLoop_inv {Φ : PCNF} (hS3 : IsSigma3 Φ.qprefix) (π : QResProof Φ)
    (uMaps : List (List (Nat × Bool)))
    (huMaps : ∀ s ∈ π.steps, falsifyUClausePred Φ.qprefix (fun _ => true) s.clause ∈ uMaps)
    (annVars : List AnnVar) (hnd_ann : annVars.Nodup)
    (hmem_ann : ∀ {x : Nat} {uMap : List (Nat × Bool)}, quantOf Φ.qprefix x = some .exist → uMap = [] ∨ uMap ∈ uMaps →
      annotOf Φ.qprefix x uMap ∈ annVars)
    (insts : List (QClause × List (Nat × Bool)))
    (hinsts : ∀ c ∈ Φ.matrix, ∀ uMap ∈ uMaps, (c, uMap) ∈ insts) :
    ∀ m ≤ π.steps.length,
      let P := Φ.qprefix; let S := π.steps; let F := expandedCNF Φ annVars insts; let out := sigma3OuterLoop Φ S m
      dagStepsValid F [] out.1 = true ∧ out.2.length = m ∧ out.1.length ≤ m * S.length ∧
      ∀ k < m, sigma3OuterOK P S out.1 out.2 k := by
  let P := Φ.qprefix
  let S := π.steps
  let F := expandedCNF Φ annVars insts
  have hz_props := isSigma3_z_props hS3 Φ.wf_prefix; dsimp only
  intro m
  induction m with
  | zero => intro _; exact ⟨rfl, rfl, Nat.zero_le _, fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | succ m' ih =>
      intro hm'; obtain ⟨hval, hlen, hsz, hinv⟩ := ih (by omega); let prev := @sigma3OuterLoop annVars Φ S m'
      dsimp only [sigma3OuterLoop]; have hm_lt : m' < S.length := by dsimp only [S]; omega
      have hpres_outer : ∀ (acc' : List (DAGResStep annVars.length)) (v : Option Nat), prev.1.length ≤ acc'.length →
          (∀ i (h1 : i < prev.1.length) (h2 : i < acc'.length), (acc'[i]'h2).clause = (prev.1[i]'h1).clause) →
          ∀ k < m', sigma3OuterOK P S acc' (prev.2 ++ [v]) k := by
        intro acc' v hle hcl k hk hkS hnz; obtain ⟨oi, hoi_eq, hoi_lt, hoi_sp⟩ := hinv k hk hkS hnz
        have hoi_lt' : oi < acc'.length := Nat.lt_of_lt_of_le hoi_lt hle
        refine ⟨oi, by rw [List.getElem?_append_left (by rw [hlen]; exact hk)]; exact hoi_eq, hoi_lt',
          fun lt hlt => ?_⟩
        rw [hcl oi hoi_lt hoi_lt'] at hlt; exact hoi_sp lt hlt
      dsimp only [sigma3OuterStep]; rw [dite_eq_left_of_eq_true (eq_true hm_lt)]
      by_cases hzm : hasZLitP P (S[m']'hm_lt).clause = true
      · have hzm' : hasZLitP Φ.qprefix (π.steps[m']'hm_lt).clause = true := hzm
        simp only [hzm', ↓reduceIte]; refine ⟨hval, by simp [hlen], Nat.le_trans hsz (by nlinarith), fun k hk => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | rfl
        · exact hpres_outer prev.1 none (Nat.le_refl _) (fun _ _ _ => rfl) k hkm
        · intro _ hnz; rw [hzm] at hnz; cases hnz
      · have hzm_f : hasZLitP P (S[m']'hm_lt).clause = false := Bool.eq_false_iff.mpr hzm
        have hzm_f' : hasZLitP Φ.qprefix (π.steps[m']'hm_lt).clause = false := hzm_f
        simp only [hzm_f', Bool.false_eq_true, ↓reduceIte]; have hvalm := qbfStepsValid_getElem_valid π.valid hm_lt
        have hnoZ_elem : ∀ l ∈ (S[m']'hm_lt).clause, isZVarP P l.var = false := fun l hl => by
          cases hz : isZVarP P l.var with
          | false => rfl
          | true =>
              have htr : hasZLitP P (S[m']'hm_lt).clause = true := List.any_eq_true.mpr ⟨l, hl, hz⟩
              rw [hzm_f] at htr; cases htr
        cases hst : (S[m']'hm_lt) with
        | axiomClause c =>
            have hst_cl : (S[m']'hm_lt).clause = c := (by rw [hst]; rfl); rw [hst] at hvalm
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvalm
            obtain ⟨hc_mem, hc_nt⟩ := Bool.and_eq_true_iff.mp hvalm
            have hc_in : c ∈ Φ.matrix := of_decide_eq_true hc_mem; let uMap := falsifyUClausePred P (fun _ => true) c
            have hu_in : uMap ∈ uMaps := by
              have hu := huMaps (S[m']'hm_lt) (List.getElem_mem hm_lt); rwa [hst_cl] at hu
            have hu_f : univLitsFalsified P c uMap = true := univLitsFalsified_iff.mpr fun l hl hql =>
              lookupUAssign_falsifyUClausePred hc_nt hl hql rfl
            obtain ⟨ec, hec, hec_iff⟩ := expandExistLits_spec hnd_ann
              (fun l _ hql => hmem_ann hql (Or.inr hu_in))
            have hax : expandAxiom Φ annVars (c, uMap) = some ec := by
              dsimp only [expandAxiom]; rw [decide_eq_true hc_in, hu_f]; exact hec
            have hec_in : ec ∈ F := List.mem_filterMap.mpr ⟨(c, uMap), hinsts c hc_in uMap hu_in, hax⟩
            have hax' : expandAxiom Φ annVars (c, falsifyUClausePred Φ.qprefix (fun _ => true) c) = some ec := hax
            dsimp only; rw [hax']; dsimp only
            refine ⟨dagStepsValid_append hval (by
                simpa only [List.nil_append, dagStepsValid, DAGResStep.isValid, Bool.and_true, F]
                  using decide_eq_true hec_in),
              by simp [hlen], by simp; nlinarith, fun k hk => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | rfl
            · exact hpres_outer (prev.1 ++ [.axiomClause ec]) (some prev.1.length) (by simp)
                (fun i h1 h2 => by simp [List.getElem_append_left h1]) k hkm
            · intro _ _
              refine ⟨prev.1.length, getElem?_append_singleton_self hlen,
                show prev.1.length < (prev.1 ++ [DAGResStep.axiomClause ec]).length from by
                  dsimp only [prev, S]; simp,
                fun lt hlt => ?_⟩
              have hlt' := mem_append_singleton_clause rfl hlt; obtain ⟨l, hl, hql, ha, hs⟩ := (hec_iff lt).mp hlt'
              have hlz := hnoZ_elem l (hst_cl ▸ hl); refine ⟨l, hst_cl ▸ hl, hql, hlz, ?_, hs⟩
              rw [ha]; dsimp only [annotOf]; rw [hz_props.1 l.var hql hlz]; simp only [List.map_nil]
        | univRed u pIdx c =>
            have hst_cl : (S[m']'hm_lt).clause = c := by rw [hst]; rfl
            obtain ⟨hp_lt, hp_S, hu_q, _, hc₀_sub, _⟩ := qbf_valid_univRed_preds hm_lt hst hvalm
            have hp_noz : hasZLitP P (S[pIdx]'hp_S).clause = false := by
              cases hz : hasZLitP P (S[pIdx]'hp_S).clause with
              | false => rfl
              | true =>
                  obtain ⟨l, hl, hlz⟩ := List.any_eq_true.mp hz
                  have hql : quantOf P l.var = some .exist := eq_of_beq (Bool.and_eq_true_iff.mp hlz).1
                  rcases hc₀_sub l hl with hlu | hlc
                  · rw [hlu, hu_q] at hql; cases hql
                  · have hflz := hnoZ_elem l (hst_cl ▸ hlc); rw [hflz] at hlz; cases hlz
            obtain ⟨oi, hoi_eq, hoi_lt, hoi_sp⟩ := hinv pIdx hp_lt hp_S hp_noz
            dsimp only; rw [show prev.2[pIdx]?.getD none = some oi by rw [hoi_eq]; rfl]
            refine ⟨hval, by simp [hlen], Nat.le_trans hsz (by nlinarith), fun k hk => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | rfl
            · exact hpres_outer prev.1 (some oi) (Nat.le_refl _) (fun _ _ _ => rfl) k hkm
            · intro _ _
              refine ⟨oi, getElem?_append_singleton_self hlen, hoi_lt, fun lt hlt => ?_⟩
              obtain ⟨l, hl, hql, hlz, ha, hs⟩ := hoi_sp lt hlt
              rcases hc₀_sub l hl with hlu | hlc
              · exfalso; rw [hlu, hu_q] at hql; cases hql
              · exact ⟨l, hst_cl ▸ hlc, hql, hlz, ha, hs⟩
        | resolve piv iL iR c =>
            have hst_cl : (S[m']'hm_lt).clause = c := by rw [hst]; rfl
            obtain ⟨hiL_lt, hiL_S, hiR_lt, hiR_S, hpiv_ex, hsubL, hsubR⟩ :=
              qbf_valid_resolve_preds hm_lt hst hvalm
            have hnt_m := (qbfStepsValid_getElem_wf π.valid m' hm_lt).1
            by_cases hpiv_z : isZVarP P piv = true
            · have hpiv_z' : isZVarP Φ.qprefix piv = true := hpiv_z
              simp only [hpiv_z', ↓reduceIte]; let uMap := falsifyUClausePred P (fun _ => true) c
              have hu_in : uMap ∈ uMaps := by
                have hu := huMaps (S[m']'hm_lt) (List.getElem_mem hm_lt); rwa [hst_cl] at hu
              have hrep := sigma3ConeLoop_inv hS3 π uMaps annVars hnd_ann hmem_ann insts hinsts
                m' hm_lt uMap prev.2 prev.1 hu_in hval hinv m' (Nat.le_refl _)
              have hu_ok : ∀ {cSide : QClause} {sgn : Bool}, (∀ l ∈ cSide, l = ⟨piv, sgn⟩ ∨ l ∈ c) →
                  cSide.all (fun l =>
                    if quantOf P l.var == some .univ then !(lookupUAssign uMap l.var == l.sign)
                    else true) = true := fun {cSide sgn} hss => List.all_eq_true.mpr fun l hl => by
                rcases hss l hl with rfl | hlc
                · dsimp only [P]; rw [hpiv_ex]; rfl
                · by_cases hql : quantOf P l.var = some .univ
                  · simp only [hql, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true']
                    rw [lookupUAssign_falsifyUClausePred (hst_cl ▸ hnt_m) hlc hql rfl]
                    cases l.sign <;> rfl
                  · simp [beq_false_of_ne hql]
              obtain ⟨oL, hoL_eq, hoL_lt, hoL_sp⟩ := hrep.2.2.2 iL hiL_lt hiL_S (Or.inr (hu_ok hsubL))
              obtain ⟨oR, hoR_eq, hoR_lt, hoR_sp⟩ := hrep.2.2.2 iR hiR_lt hiR_S (Or.inr (hu_ok hsubR))
              obtain ⟨av, hav⟩ := indexOfAnnVar?_eq_some_of_mem (hmem_ann hpiv_ex (Or.inr hu_in))
              have hav_eq := indexOfAnnVar?_getElem hav
              dsimp only [P, S, prev, uMap] at hoL_eq hoR_eq hoL_lt hoR_lt hav
              simp only [hoL_eq, hoR_eq, dite_eq_left_of_eq_true (eq_true hoL_lt),
                dite_eq_left_of_eq_true (eq_true hoR_lt), hav]
              obtain ⟨hv', hlen', ho_lt, hpres, hspec_t⟩ := sigma3Resolve_ok hnd_ann F _
                hrep.1 hoL_lt hoR_lt hav_eq hoL_sp hoR_sp hsubL hsubR
                (fun l _ hql => hmem_ann hql (Or.inl rfl))
                (fun l hlc hql => by
                  dsimp only [annotOf]; rw [hz_props.1 l.var hql (hnoZ_elem l (hst_cl ▸ hlc))]
                  simp only [List.map_nil])
              have hcone_le := sigma3ConeLoop_len_le Φ uMap S prev.2 prev.1 m'
              have hcone_ub : (sigma3ConeLoop Φ uMap S prev.2 prev.1 m').1.length ≤ prev.1.length + m' := by
                suffices hsub : ∀ t, (sigma3ConeLoop Φ uMap S prev.2 prev.1 t).1.length ≤ prev.1.length + t from hsub m'
                intro t; induction t with | zero => exact Nat.le_refl _ | succ r ihr =>
                  exact Nat.le_trans (sigma3ConeStep_bounds Φ uMap S prev.2 r _ _).2.1 (Nat.add_le_add_right ihr 1)
              have hrep_ge := (appendDAGResolveOrReuse_bounds _ av oL oR hoL_lt hoR_lt).1
              dsimp only [P, S, prev, uMap, F] at hv' hlen' ho_lt hpres hcone_le hcone_ub hrep_ge
              refine ⟨hv', by simp [hlen], by nlinarith, fun k hk => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | rfl
              · exact hpres_outer _ _ (Nat.le_trans hcone_le hrep_ge)
                  (fun i h1 h2 => by
                    have h1' := Nat.lt_of_lt_of_le h1 hcone_le
                    rw [hpres i h1' h2]; exact hrep.2.2.1 i h1 h1') k hkm
              · intro _ _
                refine ⟨_, getElem?_append_singleton_self hlen, ho_lt, fun lt hlt => ?_⟩
                obtain ⟨l, hlc, hql, ha, hs⟩ := hspec_t lt hlt
                exact ⟨l, hst_cl ▸ hlc, hql, hnoZ_elem l (hst_cl ▸ hlc), ha, hs⟩
            · have hpiv_nz : isZVarP P piv = false := Bool.eq_false_iff.mpr hpiv_z
              have hpiv_nz' : isZVarP Φ.qprefix piv = false := hpiv_nz
              simp only [hpiv_nz', Bool.false_eq_true, ↓reduceIte]
              have hside_nz : ∀ {cS : QClause} {sgn : Bool},
                  (∀ l ∈ cS, l = ⟨piv, sgn⟩ ∨ l ∈ c) → hasZLitP P cS = false := fun hss => by
                cases hz : hasZLitP P _ with
                | false => rfl
                | true =>
                    obtain ⟨l, hl, hlz⟩ := List.any_eq_true.mp hz
                    rcases hss l hl with rfl | hlc
                    · rw [hpiv_nz] at hlz; cases hlz
                    · have hflz := hnoZ_elem l (hst_cl ▸ hlc); rw [hflz] at hlz; cases hlz
              obtain ⟨oL, hoL_eq, hoL_lt, hoL_sp⟩ := hinv iL hiL_lt hiL_S (hside_nz hsubL)
              obtain ⟨oR, hoR_eq, hoR_lt, hoR_sp⟩ := hinv iR hiR_lt hiR_S (hside_nz hsubR)
              obtain ⟨av, hav⟩ := indexOfAnnVar?_eq_some_of_mem (hmem_ann hpiv_ex (Or.inl rfl))
              have hav_eq := indexOfAnnVar?_getElem hav
              simp only [hoL_eq, hoR_eq, dite_eq_left_of_eq_true (eq_true hoL_lt),
                dite_eq_left_of_eq_true (eq_true hoR_lt), hav]
              obtain ⟨hv', hlen', ho_lt, hpres, hspec_t⟩ := sigma3Resolve_ok hnd_ann F prev.1
                hval hoL_lt hoR_lt hav_eq
                (fun lt hlt => let ⟨l, hl, hql, _, ha, hs⟩ := hoL_sp lt hlt; ⟨l, hl, hql, ha, hs⟩)
                (fun lt hlt => let ⟨l, hl, hql, _, ha, hs⟩ := hoR_sp lt hlt; ⟨l, hl, hql, ha, hs⟩)
                hsubL hsubR (fun l _ hql => hmem_ann hql (Or.inl rfl)) (fun _ _ _ => rfl)
              have hrep_ge := (appendDAGResolveOrReuse_bounds prev.1 av oL oR hoL_lt hoR_lt).1
              dsimp only [P, S, prev, F] at hv' hlen' ho_lt hpres hrep_ge
              refine ⟨hv', by simp [hlen], by nlinarith, fun k hk => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | rfl
              · exact hpres_outer _ _ hrep_ge hpres k hkm
              · intro _ _
                refine ⟨_, getElem?_append_singleton_self hlen, ho_lt, fun lt hlt => ?_⟩
                obtain ⟨l, hlc, hql, ha, hs⟩ := hspec_t lt hlt
                exact ⟨l, hst_cl ▸ hlc, hql, hnoZ_elem l (hst_cl ▸ hlc), ha, hs⟩

/-- **Quadratic Simulation `Q-Res ≤_p ∀Exp+Res` on `Σ_3` (`∃ X ∀ U ∃ Z`):**
On any `Σ_3` PCNF, every `QResProof Φ` compiles into a `ForallExpResProof Φ` of size
`≤ (π.size + 1) ^ 2` with no exponential blowup in the number of universal variables. -/
def sigma3_qRes_to_forallExpRes {Φ : PCNF} (hS3 : IsSigma3 Φ.qprefix) (π : QResProof Φ) :
    { π' : ForallExpResProof Φ // π'.size ≤ (π.size + 1) ^ 2 } := by
  let P := Φ.qprefix
  let S := π.steps
  let uMaps : List (List (Nat × Bool)) := S.map fun s => falsifyUClausePred P (fun _ => true) s.clause
  let existVars := collectExistVars P
  let rawAnn : List AnnVar := existVars.flatMap fun x => annotOf P x [] :: uMaps.map (annotOf P x ·)
  let annVars : List AnnVar := eraseDupAnnAux [] rawAnn
  let insts : List (QClause × List (Nat × Bool)) := ([] :: uMaps).flatMap fun uMap => Φ.matrix.map fun c => (c, uMap)
  let F := expandedCNF Φ annVars insts
  have hnd_ann : annVars.Nodup := nodup_eraseDupAnnAux List.nodup_nil
  have hmem_ann : ∀ {x : Nat} {uMap : List (Nat × Bool)},
      quantOf P x = some .exist → uMap = [] ∨ uMap ∈ uMaps → annotOf P x uMap ∈ annVars := by
    intro x uMap hqx hu; apply mem_eraseDupAnnAux.mpr
    right
    refine List.mem_flatMap.mpr ⟨x, mem_collectExistVars_of_quantOf hqx, ?_⟩
    rcases hu with rfl | hu_in
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨uMap, hu_in, rfl⟩)
  have hres := sigma3OuterLoop_inv hS3 π uMaps
    (fun s hs => List.mem_map.mpr ⟨s, hs, rfl⟩) annVars hnd_ann hmem_ann insts
    (fun c hc uMap hu => List.mem_flatMap.mpr ⟨uMap, List.mem_cons_of_mem _ hu,
      List.mem_map.mpr ⟨c, hc, rfl⟩⟩) S.length (Nat.le_refl _)
  let out := @sigma3OuterLoop annVars Φ S S.length
  have hlast_idx : S.length - 1 < S.length := Nat.sub_lt π.one_le_size (Nat.zero_lt_succ 0)
  have hlast_nil : (S[S.length - 1]'hlast_idx).clause = [] := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
  have hlast_noz : hasZLitP P (S[S.length - 1]'hlast_idx).clause = false := by simp [hlast_nil, hasZLitP]
  have hoi_ex := hres.2.2.2 (S.length - 1) hlast_idx hlast_idx hlast_noz
  let oi : Nat := (out.2[S.length - 1]?.getD none).getD 0
  have hoi_prop : ∃ (hoi : oi < out.1.length),
      ∀ lt ∈ (out.1[oi]'hoi).clause, ∃ l ∈ (S[S.length - 1]'hlast_idx).clause,
        quantOf P l.var = some .exist ∧ isZVarP P l.var = false ∧
        annVars[lt.var.val] = annotOf P l.var [] ∧ lt.sign = l.sign := by
    rcases hoi_ex with ⟨o, ho_eq, hrest⟩
    have ho_val : oi = o := (by dsimp only [oi]; rw [ho_eq]; rfl)
    subst ho_val; exact hrest
  have hoi_lt : oi < out.1.length := hoi_prop.1
  have hoi_nil : (out.1[oi]'hoi_lt).clause = [] := List.eq_nil_iff_forall_not_mem.mpr fun lt hlt => by
    obtain ⟨_, hm, _⟩ := hoi_prop.2 lt hlt; rw [hlast_nil] at hm; cases hm
  have hout_ne : out.1 ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hoi_lt)
  let finalSteps : List (DAGResStep annVars.length) :=
    if hoi_last : oi + 1 = out.1.length then out.1 else out.1 ++ [.weaken oi []]
  have hfinal_val : dagStepsValid F [] finalSteps = true := by
    dsimp only [finalSteps]; split
    · exact hres.1
    · exact dagStepsValid_append hres.1 (by simp [dagStepsValid, DAGResStep.isValid, hoi_lt, hoi_nil])
  have hfinal_ne : finalSteps ≠ [] := by
    dsimp only [finalSteps]; split <;> [exact hout_ne; exact List.append_ne_nil_of_right_ne_nil _ (by simp)]
  have hfinal_last : (finalSteps.getLast hfinal_ne).clause = [] := by
    dsimp only [finalSteps]; split
    · next hlast_eq =>
        rw [List.getLast_eq_getElem]; simp only [show out.1.length - 1 = oi by omega]; exact hoi_nil
    · simp only [List.getLast_append_singleton]; rfl
  have hfinal_sz : finalSteps.length ≤ (π.size + 1) ^ 2 := by
    have h1 := hres.2.2.1; dsimp only [finalSteps, out, S, QResProof.size] at h1 ⊢
    split <;> [nlinarith; (rw [List.length_append, List.length_singleton]; nlinarith)]
  exact ⟨⟨annVars, insts, ⟨finalSteps, hfinal_val, hfinal_ne, hfinal_last⟩⟩, hfinal_sz⟩

/-- **Sharp Asymmetry at `Σ_3` (`QParity_n`):**
Even though `Q-Res ≤_p ∀Exp+Res` holds quadratically on every `Σ_3` PCNF, the converse fails
superpolynomially on the `Σ_3` family `qparityPCNF n` (`O(n)` in `∀Exp+Res` vs superpolynomial
in `Q-Res`). -/
theorem sigma3_asymmetry_via_qparity :
    (∀ n : Nat, IsSigma3 (qparityPCNF n).qprefix ∧ quantBlocks (qparityPCNF n).qprefix ≤ 3) ∧
    (∀ {Φ : PCNF}, IsSigma3 Φ.qprefix → ∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ (π.size + 1) ^ 2) ∧
    (∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
    (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
      ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) :=
  ⟨qparityPCNF_isSigma3, fun hS3 π => let r := sigma3_qRes_to_forallExpRes hS3 π; ⟨r.1, r.2⟩,
   fun _ hn => forallExpRes_qparity_poly_refutation hn, qres_qparity_superpoly_lower_bound⟩

/-! ## Section 4: Tree-Like Simulation, `IR-calc` Bridge, & Unbounded-Alternation Synthesis -/

/-- **Unconditional Tree-Like Simulation (`Tree-Q-Res ≤_p Tree-∀Exp+Res`):**
Every `TreeQResProof Φ` compiles to a `TreeForallExpResProof Φ` with identical leaf count,
identical Strahler space, node size `≤ π.nodeSize`, and hence a `ForallExpResProof Φ` of size
`≤ π.nodeSize`. -/
theorem treeQRes_unconditional_to_forallExpRes {Φ : PCNF} (π : TreeQResProof Φ) : ∃ tr : TreeForallExpResProof Φ,
      tr.leaves = π.leaves ∧ strahlerRank (treeResToBinTree tr.tree) = π.strahlerSpace ∧ tr.size ≤ π.nodeSize ∧
      tr.toForallExpRes.size ≤ π.nodeSize := by
  obtain ⟨tr, hlv, hstr, hsz⟩ := treeQRes_to_treeForallExp π
  exact ⟨tr, hlv, hstr, hsz, (treeForallExpRes_embeds_in_forallExpRes tr).symm ▸ hsz⟩

/-- **Grand Bounded-Alternation vs Unbounded-Alternation Synthesis (`BCCM '19`):**
Unifies `Σ_2`/`Π_2`/`Π_3` mutual linear `p`-simulations (`quantBlocks ≤ 3`), quadratic `Σ_3` simulation
vs `QParity_n` asymmetry, Strahler-preserving `Tree-Q-Res ≤_p Tree-∀Exp+Res`, `IR-calc` bridges, and
exponential separations on unbounded-alternation `JMS_n` / `KBKF_n`. -/
theorem boundedAlt_vs_unboundedAlt_synthesis :
    ((∀ {Φ : PCNF}, IsSigma2 Φ.qprefix → (∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ π.size) ∧
        (∀ π : ForallExpResProof Φ,
          ∃ π' : QResProof Φ, π'.size ≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1)) ∧
     (∀ {Φ : PCNF}, IsPi2 Φ.qprefix → (∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ π.size) ∧
        (∀ π : ForallExpResProof Φ,
          ∃ π' : QResProof Φ, π'.size ≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1)) ∧
     (∀ {Φ : PCNF}, IsPi3 Φ.qprefix → (∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ π.size) ∧
        (∀ π : ForallExpResProof Φ,
          ∃ π' : QResProof Φ, π'.size ≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1))) ∧
    ((∀ {Φ : PCNF}, IsSigma3 Φ.qprefix → ∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ (π.size + 1) ^ 2) ∧
     (∀ n : Nat, IsSigma3 (qparityPCNF n).qprefix ∧ quantBlocks (qparityPCNF n).qprefix ≤ 3) ∧
     (∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ {Φ : PCNF} (π : TreeQResProof Φ), ∃ tr : TreeForallExpResProof Φ, tr.leaves = π.leaves ∧
          strahlerRank (treeResToBinTree tr.tree) = π.strahlerSpace ∧ tr.size ≤ π.nodeSize) ∧
     (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : IRCalcProof Φ, π'.size ≤ 3 * π.size + 1) ∧
     (∀ {Φ : PCNF} (π : ForallExpResProof Φ), ∃ π' : IRCalcProof Φ, π'.size ≤ 2 * π.size + 1)) ∧
    ((∀ n : Nat, 1 ≤ n → 2 * n + 1 ≤ quantBlocks (jmsPrefix n)) ∧
     (∀ n : Nat, ∃ π : QResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size) ∧
     (∀ n : Nat, 2 * n ≤ quantBlocks (kbkfPrefix n)) ∧
     (∀ n : Nat, ∃ π : QUResProof (kbkfPCNF n), π.size ≤ 13 * n + 5) ∧
     (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (kbkfPCNF n), 2 ^ n ≤ 2 * π.size + 1)) := by
  refine ⟨⟨fun h => sigma2_qRes_forallExp_mutual_p_sim h, fun h => pi2_qRes_forallExp_mutual_p_sim h,
      fun h => pi3_qRes_forallExp_mutual_p_sim h⟩,
    ⟨sigma3_asymmetry_via_qparity.2.1, sigma3_asymmetry_via_qparity.1, sigma3_asymmetry_via_qparity.2.2⟩,
    ⟨fun π => let ⟨tr, h1, h2, h3, _⟩ := treeQRes_unconditional_to_forallExpRes π; ⟨tr, h1, h2, h3⟩,
     fun π => irCalc_p_simulates_qRes π, fun π => irCalc_p_simulates_forallExpRes π⟩,
    ⟨quantBlocks_jmsPrefix_ge, qres_jms_poly_refutation, forallExpRes_jms_exp_lower_bound,
     quantBlocks_kbkfPrefix_ge, qures_kbkf_poly_refutation, qres_kbkf_exp_lower_bound,
     forallExpRes_kbkf_exp_lower_bound⟩⟩

end PNP.BoundedAltQResExpansionSimulation

