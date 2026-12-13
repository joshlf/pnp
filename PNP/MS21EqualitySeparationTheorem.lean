/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MS21SymbolicQBFProofCore
import PNP.QBFSemanticHardFamilies

/-!
# Mengel–Slivovsky `EQ_n`, `EQ'_n`, and `QUParity_n` Separations (`PNP.MS21EqualitySeparationTheorem`)

This module formalizes the proof-complexity separations of Stefan Mengel and Friedrich Slivovsky
(*"Proof Complexity of Symbolic QBF Reasoning"*, *SAT 2021*, Lecture Notes in Computer Science
vol. 12831, pp. 402–419, DOI `10.1007/978-3-030-80223-3_28`, `https://arxiv.org/abs/2104.02563`, §4):

1. **Explicit `O(n^2)` Width-`≤ 4` `OBDD(∧, ∃, ∀)` Refutation of `equalityQBF n` (`Section 1`):**
   `eqInterleaveOrder n` interleaves `(x_j, u_j, t_j)` triples across `3 * n` variables;
   `obddProj_equalityQBF_poly_refutation` builds a `QOBDDProjProof` with `maxWidth ≤ 4`,
   `lineCount ≤ 9 * n + 5`, and `totalSize ≤ 108 * (n + 1) ^ 2 + 1`.
2. **Bounded-Clause Equality Variant `eqPrimeQBF n` (`EQ'_n`, §4.3) (`Section 2`):**
   `eqPrimeQBF n` splits `t_0 ∨ ⋯ ∨ t_{n-1}` via chain variables `e_0..e_{n-1}`, proving **Lemma 5**
   (`eqPrimeQBF_false`, `eqPrimeQBF_unique_winning_strategy`), **Proposition 4** (`2 ^ n` bounds for
   `Q-Res`, `QU-Res`, `∀Exp+Res`, `Tree-∀Exp+Res`, `IR-calc`), and `obddProj_eqPrimeQBF_poly_refutation`.
3. **Weak Parity-Gadget Formula `quParityQBF n` (`QUParity_n`, §4.2) (`Section 3`):**
   proving `quParityQBF_false` and `quParityQBF_unique_winning_strategy` (`z_0 = z_1 = parityWord x`).
4. **Strict Separation Theorems (`Section 4`):**
   **Theorem 3** (`ms21_theorem3_quRes_strictly_weaker_obddProj`: `QU-Res ⊊_p OBDD(∧, ∃, ∀)`) and
   **Theorem 5** (`ms21_theorem5_irCalc_not_simulates_obddProj`: `IR-calc, ∀Exp+Res ≰_p OBDD(∧, ∃, ∀)`).
-/

namespace PNP.MS21EqualitySeparationTheorem

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Lit Clause CNF
open PNP.AC0ParityLowerBound (parityWord parityWord_nil parityWord_cons parityWord_append)
open PNP.OBDDProofSystemCore
open PNP.QBFProofComplexityCore
open PNP.QBFFregeStrategyCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFCostAndCapacityCore
open PNP.QBFCapacityQResLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.IRMCalcCore
open PNP.QBFLatticeCompleteSeparations
open PNP.QBFSemanticHardFamilies
open PNP.MS21SymbolicQBFProofCore

private theorem pcnfVarBound_le_of_prefix_lt {Φ : PCNF} {M : Nat}
    (h : ∀ v ∈ prefixVars Φ.qprefix, v < M) : pcnfVarBound Φ ≤ M := by
  dsimp only [pcnfVarBound]
  suffices aux : ∀ vs : List Nat, (∀ v ∈ vs, v < M) → vs.foldr (fun v acc => max (v + 1) acc) 0 ≤ M from aux _ h
  intro vs; induction vs with
  | nil => intro _; exact Nat.zero_le _
  | cons v vs ih =>
      intro hv; simp only [List.foldr_cons]
      exact max_le (hv v List.mem_cons_self) (ih fun w hw => hv w (List.mem_cons_of_mem _ hw))

private theorem foldr_max_le :
    ∀ (l : List Nat) {B : Nat}, (∀ x ∈ l, x ≤ B) → l.foldr max 0 ≤ B
  | [], _, _ => Nat.zero_le _
  | x :: xs, _, h => max_le (h x List.mem_cons_self) (foldr_max_le xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_foldl_size_le {α : Type} (sz : α → Nat) (B : Nat) :
    ∀ (ls : List α) (init : Nat), (∀ s ∈ ls, sz s ≤ B) →
      ls.foldl (fun acc s => acc + sz s) init ≤ init + ls.length * B
  | [], _, _ => by simp
  | a :: as, init, hb => by
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have ha := hb a List.mem_cons_self
      have hrec := list_foldl_size_le sz B as (init + sz a) fun s hs => hb s (List.mem_cons_of_mem _ hs)
      omega

private theorem qobddProjStepsValid_append {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)} :
    ∀ (prev : List (OBDD m)) (s₁ s₂ : List (QOBDDProjStep m)),
      qobddProjStepsValid Φ m π prev s₁ = true →
      qobddProjStepsValid Φ m π (prev ++ s₁.map QOBDDProjStep.obdd) s₂ = true →
      qobddProjStepsValid Φ m π prev (s₁ ++ s₂) = true
  | _, [], _, _, h2 => by simpa using h2
  | prev, s :: ss, s₂, h1, h2 => by
      simp only [qobddProjStepsValid, Bool.and_eq_true, List.cons_append] at h1 h2 ⊢
      refine ⟨h1.1, qobddProjStepsValid_append (prev ++ [s.obdd]) ss s₂ h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private theorem qobddProjStepsValid_single {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)}
    (prev : List (OBDD m)) (s : QOBDDProjStep m) (hs : s.isValid Φ m π prev = true) :
    qobddProjStepsValid Φ m π prev [s] = true := by simp [qobddProjStepsValid, hs]

private theorem eval_qClauseToClause_fin {m : Nat} (x : Assignment m) (d : QClause) (hvars : ∀ l ∈ d, l.var < m) :
    PigeonholeTreeResolution.Clause.eval (qClauseToClause m d) x = QClause.eval d (finToQAssign x) := by
  calc PigeonholeTreeResolution.Clause.eval (qClauseToClause m d) x
      = PigeonholeTreeResolution.Clause.eval (qClauseToClause m d) (qAssignToFin (finToQAssign x)) := by
          rw [qAssignToFin_finToQAssign]
    _ = QClause.eval d (finToQAssign x) := eval_qClauseToClause (finToQAssign x) d hvars

/-- Width-`≤ 2` `π`-OBDD representing `qClauseToClause m c`, of exact node count `(m + 1) * 2`. -/
def qClauseLayeredOBDD {m : Nat} (π : Equiv.Perm (Fin m)) (c : QClause) : OBDD m :=
  layeredOBDD π 2 (by omega) 0 (fun st => st.val == 1) fun lvl st b =>
    if st.val == 1 || c.any (fun lt => decide (lt.var = (π lvl).val) && (b == lt.sign)) then 1 else 0

private theorem wellOrdered_qClauseLayeredOBDD {m : Nat} (π : Equiv.Perm (Fin m)) (c : QClause) :
    WellOrderedOBDD π (qClauseLayeredOBDD π c) = true := wellOrdered_layeredOBDD _ 2 (by omega) _ _ _

private theorem width_qClauseLayeredOBDD {m : Nat} (π : Equiv.Perm (Fin m)) (c : QClause) :
    obddWidth π (qClauseLayeredOBDD π c) ≤ 2 := layeredOBDD_obddWidth_le _ 2 (by omega) _ _ _

private theorem size_qClauseLayeredOBDD {m : Nat} (π : Equiv.Perm (Fin m)) (c : QClause) :
    (qClauseLayeredOBDD π c).size = (m + 1) * 2 := layeredOBDD_size _ 2 (by omega) _ _ _

private theorem foldl_qClauseLayered {m : Nat} (π : Equiv.Perm (Fin m)) (c : QClause) (x : Assignment m) :
    ∀ (ls : List (Fin m)) (st : Fin 2),
      ((ls.foldl (fun s lvl =>
        (if s.val == 1 || c.any (fun lt => decide (lt.var = (π lvl).val) && (x (π lvl) == lt.sign))
          then (1 : Fin 2) else 0)) st).val == 1) =
        ((st.val == 1) || c.any (fun lt =>
          ls.any (fun lvl => decide (lt.var = (π lvl).val)) && QLit.eval lt (finToQAssign x)))
  | [], st => by simp [List.any_nil]
  | lvl :: ls, st => by
      rw [List.foldl_cons, foldl_qClauseLayered π c x ls]
      have hany_eq : c.any (fun lt => decide (lt.var = (π lvl).val) && (x (π lvl) == lt.sign)) =
          c.any (fun lt => decide (lt.var = (π lvl).val) && QLit.eval lt (finToQAssign x)) := by
        congr 1; funext lt; by_cases h : lt.var = (π lvl).val <;> simp [h, QLit.eval, finToQAssign, (π lvl).isLt]
      have hst : (((if st.val == 1 || c.any (fun lt => decide (lt.var = (π lvl).val) && (x (π lvl) == lt.sign))
          then (1 : Fin 2) else 0)).val == 1) =
          ((st.val == 1) || c.any (fun lt => decide (lt.var = (π lvl).val) && QLit.eval lt (finToQAssign x))) := by
        rw [hany_eq]
        cases (st.val == 1) || c.any (fun lt => decide (lt.var = (π lvl).val) && QLit.eval lt (finToQAssign x)) <;> rfl
      rw [hst, Bool.or_assoc]; congr 1
      suffices hcb : ∀ d : QClause,
          ((d.any fun lt => decide (lt.var = (π lvl).val) && QLit.eval lt (finToQAssign x)) ||
            (d.any fun lt =>
              ls.any (fun lvl => decide (lt.var = (π lvl).val)) && QLit.eval lt (finToQAssign x))) =
          (d.any fun lt =>
            (decide (lt.var = (π lvl).val) || ls.any (fun l => decide (lt.var = (π l).val))) &&
              QLit.eval lt (finToQAssign x)) from hcb c
      intro d
      have h4or : ∀ a b e f : Bool, ((a || b) || (e || f)) = ((a || e) || (b || f)) :=
        fun a b e f => by cases a <;> cases b <;> cases e <;> cases f <;> rfl
      induction d with
      | nil => rfl
      | cons lt ds ihd =>
          simp only [List.any_cons]; rw [h4or, ihd]; congr 1
          cases decide (lt.var = (π lvl).val) <;>
            cases ls.any (fun l => decide (lt.var = (π l).val)) <;> cases QLit.eval lt (finToQAssign x) <;> rfl

private theorem evalOBDD_qClauseLayeredOBDD {m : Nat} (π : Equiv.Perm (Fin m)) (c : QClause)
    (x : Assignment m) (hvars : ∀ l ∈ c, l.var < m) :
    evalOBDD (qClauseLayeredOBDD π c) x = QClause.eval c (finToQAssign x) := by
  dsimp only [qClauseLayeredOBDD]
  rw [evalOBDD_layeredOBDD, foldl_qClauseLayered]
  have h0 : ((0 : Fin 2).val == 1) = false := rfl
  rw [h0, Bool.false_or]
  dsimp only [QClause.eval]
  induction c with
  | nil => rfl
  | cons lt cs ih =>
      have hlt : lt.var < m := hvars lt List.mem_cons_self
      have hall : (List.finRange m).any (fun lvl => decide (lt.var = (π lvl).val)) = true := by
        rw [List.any_eq_true]
        exact ⟨π.symm ⟨lt.var, hlt⟩, List.mem_finRange _,
          decide_eq_true (congrArg Fin.val (π.apply_symm_apply ⟨lt.var, hlt⟩).symm)⟩
      simp only [List.any_cons, hall, Bool.true_and,
        ih (fun l hl => hvars l (List.mem_cons_of_mem _ hl))]

private theorem eq_ax_step_valid {Φ : PCNF} {m : Nat} (hm : pcnfVarBound Φ ≤ m)
    {π : Equiv.Perm (Fin m)} {ob : List (OBDD m)} {c : QClause} (hc : c ∈ Φ.matrix) :
    (QOBDDProjStep.axiomClause c (qClauseLayeredOBDD π c)).isValid Φ m π ob = true := by
  have hvars : ∀ l ∈ c, l.var < m := fun l hl =>
    Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hc hl) hm
  have himp : obddImplies π (clauseOBDD π (qClauseToClause m c)) (qClauseLayeredOBDD π c) = true := by
    refine (obddImplies_iff (wellOrdered_clauseOBDD π _) (wellOrdered_qClauseLayeredOBDD π c)).2.mpr
      fun x hx => ?_
    rw [evalOBDD_clauseOBDD, eval_qClauseToClause_fin x c hvars] at hx
    rwa [evalOBDD_qClauseLayeredOBDD π c x hvars]
  simp [QOBDDProjStep.isValid, hc, wellOrdered_qClauseLayeredOBDD, himp]

private theorem eq_conj_step_valid {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)}
    {ob : List (OBDD m)} {i₁ i₂ : Nat} {A B C : OBDD m}
    (h1 : ob[i₁]? = some A) (h2 : ob[i₂]? = some B)
    (wA : WellOrderedOBDD π A = true) (wB : WellOrderedOBDD π B = true)
    (wC : WellOrderedOBDD π C = true)
    (hsem : ∀ x : Assignment m, evalOBDD A x = true → evalOBDD B x = true → evalOBDD C x = true) :
    (QOBDDProjStep.conjImplies i₁ i₂ C).isValid Φ m π ob = true := by
  dsimp only [QOBDDProjStep.isValid]
  rw [h1, h2]
  exact Bool.and_eq_true_iff.mpr ⟨wC, (obddImpliesPair_iff wA wB wC).2.mpr hsem⟩

/-! ## Section 1: Explicit `O(n^2)` Width-`≤ 4` `OBDD(∧, ∃, ∀)` Refutation of `equalityQBF n` -/

private theorem foldl_finRange_take_succ {m : Nat} {α : Type} (f : Fin m → α → α) (a : α)
    {k : Nat} (hk : k < m) :
    ((List.finRange m).take (k + 1)).foldl (fun acc lvl => f lvl acc) a =
      f ⟨k, hk⟩ (((List.finRange m).take k).foldl (fun acc lvl => f lvl acc) a) := by
  have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; exact hk), List.getElem_finRange]
    rfl
  rw [htake, List.foldl_append]
  rfl

private theorem foldl_finRange_eq_take {m : Nat} {α : Type} (f : Fin m → α → α) (a : α) :
    (List.finRange m).foldl (fun acc lvl => f lvl acc) a =
      ((List.finRange m).take m).foldl (fun acc lvl => f lvl acc) a := by
  have h : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
  rw [h]

/-- Triple-interleaved variable ordering `(x_0, u_0, t_0, x_1, u_1, t_1, ...)` for `3 * n`
variables (`equalityQBF n`). -/
def eqInterleaveOrder (n : Nat) : Equiv.Perm (Fin (3 * n)) where
  toFun k :=
    let j := k.val / 3
    let r := k.val % 3
    if r = 0 then ⟨j, by omega⟩
    else if r = 1 then ⟨n + j, by omega⟩
    else ⟨2 * n + j, by omega⟩
  invFun v :=
    have hv : v.val < 3 * n := v.isLt
    if h1 : v.val < n then ⟨3 * v.val, by omega⟩
    else if h2 : v.val < 2 * n then ⟨3 * (v.val - n) + 1, by omega⟩
    else ⟨3 * (v.val - 2 * n) + 2, by omega⟩
  left_inv k := by
    apply Fin.ext; dsimp only; have hk := k.isLt; have hdiv := Nat.div_add_mod k.val 3
    by_cases h0 : k.val % 3 = 0
    · have a1 : (⟨k.val / 3, by omega⟩ : Fin (3 * n)).val < n := by dsimp only; omega
      simp [h0, a1]; omega
    · by_cases h1 : k.val % 3 = 1
      · have b1 : ¬((⟨n + k.val / 3, by omega⟩ : Fin (3 * n)).val < n) := by dsimp only; omega
        have b2 : (⟨n + k.val / 3, by omega⟩ : Fin (3 * n)).val < 2 * n := by dsimp only; omega
        simp [h1, b1, b2]; omega
      · have h2 : k.val % 3 = 2 := by omega
        have c1 : ¬((⟨2 * n + k.val / 3, by omega⟩ : Fin (3 * n)).val < n) := by dsimp only; omega
        have c2 : ¬((⟨2 * n + k.val / 3, by omega⟩ : Fin (3 * n)).val < 2 * n) := by dsimp only; omega
        simp [h2, c1, c2]; omega
  right_inv v := by
    dsimp only
    by_cases h1 : v.val < n
    · simp only [h1, ↓reduceDIte, Fin.ext_iff]
      have h0 : (3 * v.val) % 3 = 0 := by omega
      simp [h0]
    · by_cases h2 : v.val < 2 * n
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff]
        have h0 : (3 * (v.val - n) + 1) % 3 = 1 := by omega
        simp [h0]; omega
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff]
        have h0 : (3 * (v.val - 2 * n) + 2) % 3 = 2 := by omega
        simp [h0]; omega

private theorem eqInterleaveOrder_apply_triple (n j : Nat) (hj : j < n) :
    eqInterleaveOrder n ⟨3 * j, by omega⟩ = ⟨j, by omega⟩ ∧
    eqInterleaveOrder n ⟨3 * j + 1, by omega⟩ = ⟨n + j, by omega⟩ ∧
    eqInterleaveOrder n ⟨3 * j + 2, by omega⟩ = ⟨2 * n + j, by omega⟩ := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · dsimp only [eqInterleaveOrder]
    have hm : (3 * j) % 3 = 0 := by omega
    simp [hm]
  · dsimp only [eqInterleaveOrder]
    have hm : (3 * j + 1) % 3 = 1 := by omega
    simp [hm]; omega
  · dsimp only [eqInterleaveOrder]
    have hm : (3 * j + 2) % 3 = 2 := by omega
    simp [hm]; omega

private def eqScanStep (checkXU onT : Nat → Bool) (acceptX : Nat → Option Bool)
    {n : Nat} (lvl : Fin (3 * n)) (st : Fin 4) (b : Bool) : Fin 4 :=
  let j := lvl.val / 3
  let r := lvl.val % 3
  if st.val = 0 then 0
  else if r = 0 then
    if checkXU j then (if b then 3 else 2)
    else match acceptX j with | some want => if b == want then 0 else 1 | none => 1
  else if r = 1 then
    if checkXU j then
      if st.val = 2 then (if b then 0 else 1)
      else if st.val = 3 then (if b then 1 else 0)
      else 1
    else 1
  else if onT j then (if b then 0 else 1) else 1

private def eqScanBlockHit (checkXU onT : Nat → Bool) (acceptX : Nat → Option Bool)
    {n : Nat} (x : Assignment (3 * n)) (j : Nat) (hj : j < n) : Prop :=
  (checkXU j = true ∧ x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
  (checkXU j = false ∧ ∃ want, acceptX j = some want ∧ x ⟨j, by omega⟩ = want) ∨
  (onT j = true ∧ x ⟨2 * n + j, by omega⟩ = true)

private theorem eqScanStep_zero (checkXU onT : Nat → Bool) (acceptX : Nat → Option Bool)
    {n : Nat} (lvl : Fin (3 * n)) (b : Bool) :
    eqScanStep checkXU onT acceptX lvl 0 b = 0 := by
  simp [eqScanStep]

/-- Unified width-`≤ 4` `eqInterleaveOrder`-OBDD scanning `(x_j, u_j, t_j)` blocks. -/
def eqScanOBDD (n : Nat) (checkXU onT : Nat → Bool) (acceptX : Nat → Option Bool) : OBDD (3 * n) :=
  layeredOBDD (eqInterleaveOrder n) 4 (by omega) 1 (fun s => decide (s.val = 0))
    (eqScanStep checkXU onT acceptX)

private theorem wellOrdered_eqScanOBDD (n : Nat) (checkXU onT : Nat → Bool)
    (acceptX : Nat → Option Bool) :
    WellOrderedOBDD (eqInterleaveOrder n) (eqScanOBDD n checkXU onT acceptX) = true :=
  wellOrdered_layeredOBDD _ 4 (by omega) _ _ _

private theorem width_eqScanOBDD (n : Nat) (checkXU onT : Nat → Bool)
    (acceptX : Nat → Option Bool) :
    obddWidth (eqInterleaveOrder n) (eqScanOBDD n checkXU onT acceptX) ≤ 4 :=
  layeredOBDD_obddWidth_le _ 4 (by omega) _ _ _

private theorem size_eqScanOBDD (n : Nat) (checkXU onT : Nat → Bool)
    (acceptX : Nat → Option Bool) :
    (eqScanOBDD n checkXU onT acceptX).size = 4 * (3 * n + 1) := by
  dsimp only [eqScanOBDD]; rw [layeredOBDD_size]; omega

private theorem eqScanStep_block (checkXU onT : Nat → Bool) (acceptX : Nat → Option Bool)
    {n b : Nat} (hb : b < n) (b0 b1 b2 : Bool) :
    eqScanStep checkXU onT acceptX (n := n) ⟨3 * b + 2, by omega⟩
      (eqScanStep checkXU onT acceptX (n := n) ⟨3 * b + 1, by omega⟩
        (eqScanStep checkXU onT acceptX (n := n) ⟨3 * b, by omega⟩ 1 b0) b1) b2 =
    if ((checkXU b = true ∧ b0 ≠ b1) ∨
        (checkXU b = false ∧ ∃ want, acceptX b = some want ∧ b0 = want) ∨
        (onT b = true ∧ b2 = true))
    then 0 else 1 := by
  classical
  have hr0 : (3 * b) / 3 = b ∧ (3 * b) % 3 = 0 := ⟨by omega, by omega⟩
  have hr1 : (3 * b + 1) / 3 = b ∧ (3 * b + 1) % 3 = 1 := ⟨by omega, by omega⟩
  have hr2 : (3 * b + 2) / 3 = b ∧ (3 * b + 2) % 3 = 2 := ⟨by omega, by omega⟩
  dsimp only [eqScanStep]; simp only [hr0, hr1, hr2]
  cases acceptX b with
  | none => cases checkXU b <;> cases onT b <;> cases b0 <;> cases b1 <;> cases b2 <;> simp
  | some want =>
      cases want <;> cases checkXU b <;> cases onT b <;> cases b0 <;> cases b1 <;> cases b2 <;> simp

private theorem eqScanOBDD_eval (n : Nat) (checkXU onT : Nat → Bool)
    (acceptX : Nat → Option Bool) (x : Assignment (3 * n)) :
    evalOBDD (eqScanOBDD n checkXU onT acceptX) x = true ↔
      ∃ j, ∃ (hj : j < n), eqScanBlockHit checkXU onT acceptX x j hj := by
  classical
  dsimp only [eqScanOBDD]
  rw [evalOBDD_layeredOBDD, foldl_finRange_eq_take]
  let P (b : Nat) : Prop := ∃ j, j < b ∧ ∃ (hj : j < n), eqScanBlockHit checkXU onT acceptX x j hj
  have hinv : ∀ b : Nat, b ≤ n →
      ((List.finRange (3 * n)).take (3 * b)).foldl
        (fun acc lvl => eqScanStep checkXU onT acceptX lvl acc (x (eqInterleaveOrder n lvl))) 1 =
      if P b then 0 else 1 := by
    intro b; induction b with
    | zero =>
        intro _; have hnp : ¬P 0 := by rintro ⟨j, hj, _⟩; omega
        rw [Nat.mul_zero, List.take_zero, List.foldl_nil]; simp only [hnp, ↓reduceIte]
    | succ b ih =>
        intro hb; have ihb := ih (by omega)
        rw [show 3 * (b + 1) = (3 * b + 2) + 1 by omega,
          foldl_finRange_take_succ _ _ (by omega), foldl_finRange_take_succ _ _ (by omega),
          foldl_finRange_take_succ _ _ (by omega)]
        change eqScanStep checkXU onT acceptX ⟨3 * b + 2, by omega⟩
            (eqScanStep checkXU onT acceptX ⟨3 * b + 1, by omega⟩
              (eqScanStep checkXU onT acceptX ⟨3 * b, by omega⟩ _ _) _) _ = _
        rw [ihb]
        obtain ⟨ho0, ho1, ho2⟩ := eqInterleaveOrder_apply_triple n b (by omega)
        rw [ho0, ho1, ho2]
        by_cases hPb : P b
        · have hPb1 : P (b + 1) := by obtain ⟨j, hj1, hj2, hh⟩ := hPb; exact ⟨j, by omega, hj2, hh⟩
          simp only [hPb, hPb1, ↓reduceIte, eqScanStep_zero]
        · have hP_iff : P (b + 1) ↔ eqScanBlockHit checkXU onT acceptX x b (by omega) := by
            constructor
            · rintro ⟨j, hj1, _, hh⟩
              by_cases hjb : j = b
              · subst hjb; exact hh
              · exact False.elim (hPb ⟨j, by omega, by omega, hh⟩)
            · intro hh; exact ⟨b, Nat.lt_succ_self b, by omega, hh⟩
          simp only [hPb, ↓reduceIte]
          rw [eqScanStep_block checkXU onT acceptX (by omega)]
          simp only [hP_iff, eqScanBlockHit]
  rw [hinv n (Nat.le_refl n)]
  have hP_eq : P n ↔ ∃ j, ∃ (hj : j < n), eqScanBlockHit checkXU onT acceptX x j hj :=
    ⟨fun ⟨j, _, hj, hh⟩ => ⟨j, hj, hh⟩, fun ⟨j, hj, hh⟩ => ⟨j, hj, hj, hh⟩⟩
  by_cases h : P n
  · simp only [h, ↓reduceIte]; exact ⟨fun _ => hP_eq.mp h, fun _ => rfl⟩
  · simp only [h, ↓reduceIte]; exact ⟨fun h0 => (by cases h0), fun hex => absurd (hP_eq.mpr hex) h⟩

/-- Width-`≤ 4` `eqInterleaveOrder`-OBDD representing
`(∃ j < k, x_j ≠ u_j) ∨ (∃ j, k ≤ j ∧ j < n ∧ t_j = true)`. -/
def eqGadgetOBDD (n k : Nat) : OBDD (3 * n) :=
  eqScanOBDD n (fun j => decide (j < k)) (fun j => decide (k ≤ j)) (fun _ => none)

private theorem wellOrdered_eqGadgetOBDD (n k : Nat) :
    WellOrderedOBDD (eqInterleaveOrder n) (eqGadgetOBDD n k) = true :=
  wellOrdered_eqScanOBDD _ _ _ _

private theorem width_eqGadgetOBDD (n k : Nat) :
    obddWidth (eqInterleaveOrder n) (eqGadgetOBDD n k) ≤ 4 :=
  width_eqScanOBDD _ _ _ _

private theorem size_eqGadgetOBDD (n k : Nat) :
    (eqGadgetOBDD n k).size = 4 * (3 * n + 1) :=
  size_eqScanOBDD _ _ _ _

private theorem eqGadgetOBDD_eval (n k : Nat) (x : Assignment (3 * n)) :
    evalOBDD (eqGadgetOBDD n k) x = true ↔
      (∃ j, j < k ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
      (∃ j, k ≤ j ∧ ∃ (hj : j < n), x ⟨2 * n + j, by omega⟩ = true) := by
  dsimp only [eqGadgetOBDD]
  rw [eqScanOBDD_eval]
  constructor
  · rintro ⟨j, hj, ⟨hc, hne⟩ | ⟨_, want, hnone, _⟩ | ⟨ht, htv⟩⟩
    · exact Or.inl ⟨j, of_decide_eq_true hc, hj, hne⟩
    · cases hnone
    · exact Or.inr ⟨j, of_decide_eq_true ht, hj, htv⟩
  · rintro (⟨j, hjk, hj, hne⟩ | ⟨j, hkj, hj, htv⟩)
    · exact ⟨j, hj, Or.inl ⟨decide_eq_true hjk, hne⟩⟩
    · exact ⟨j, hj, Or.inr (Or.inr ⟨decide_eq_true hkj, htv⟩)⟩

private def eqPairXorStep (n k : Nat) (lvl : Fin (3 * n)) (st : Fin 4) (b : Bool) : Fin 4 :=
  let j := lvl.val / 3
  let r := lvl.val % 3
  if j ≠ k then st
  else if r = 0 then if b then 2 else 1
  else if r = 1 then
    if st.val = 1 then (if b then 0 else 3)
    else if st.val = 2 then (if b then 3 else 0)
    else 3
  else if st.val = 0 then 0
  else if b then 3 else 0

/-- Width-`≤ 4` `eqInterleaveOrder`-OBDD representing `(x_k ≠ u_k) ∨ ¬t_k`. -/
def eqPairXorOBDD (n k : Nat) : OBDD (3 * n) :=
  layeredOBDD (eqInterleaveOrder n) 4 (by omega) 0 (fun s => decide (s.val = 0))
    (eqPairXorStep n k)

private theorem wellOrdered_eqPairXorOBDD (n k : Nat) :
    WellOrderedOBDD (eqInterleaveOrder n) (eqPairXorOBDD n k) = true :=
  wellOrdered_layeredOBDD _ 4 (by omega) _ _ _

private theorem width_eqPairXorOBDD (n k : Nat) :
    obddWidth (eqInterleaveOrder n) (eqPairXorOBDD n k) ≤ 4 :=
  layeredOBDD_obddWidth_le _ 4 (by omega) _ _ _

private theorem size_eqPairXorOBDD (n k : Nat) :
    (eqPairXorOBDD n k).size = 4 * (3 * n + 1) := by
  dsimp only [eqPairXorOBDD]; rw [layeredOBDD_size]; omega

private theorem eqPairXorStep_hit {n k : Nat} (hk : k < n) (b0 b1 b2 : Bool) :
    eqPairXorStep n k ⟨3 * k + 2, by omega⟩
      (eqPairXorStep n k ⟨3 * k + 1, by omega⟩
        (eqPairXorStep n k ⟨3 * k, by omega⟩ 0 b0) b1) b2 =
    if decide (b0 ≠ b1) || !b2 then 0 else 3 := by
  have hr0 : (3 * k) / 3 = k ∧ (3 * k) % 3 = 0 := ⟨by omega, by omega⟩
  have hr1 : (3 * k + 1) / 3 = k ∧ (3 * k + 1) % 3 = 1 := ⟨by omega, by omega⟩
  have hr2 : (3 * k + 2) / 3 = k ∧ (3 * k + 2) % 3 = 2 := ⟨by omega, by omega⟩
  dsimp only [eqPairXorStep]; cases b0 <;> cases b1 <;> cases b2 <;> simp [hr0, hr1, hr2]

private theorem eqPairXorOBDD_eval (n k : Nat) (hk : k < n) (x : Assignment (3 * n)) :
    evalOBDD (eqPairXorOBDD n k) x =
      (decide (x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) || !x ⟨2 * n + k, by omega⟩) := by
  dsimp only [eqPairXorOBDD]
  rw [evalOBDD_layeredOBDD, foldl_finRange_eq_take]
  have hinv : ∀ (t : Bool),
      t = (decide (x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) || !x ⟨2 * n + k, by omega⟩) →
      ∀ b : Nat, b ≤ n →
        ((List.finRange (3 * n)).take (3 * b)).foldl
          (fun acc lvl => eqPairXorStep n k lvl acc (x (eqInterleaveOrder n lvl))) 0 =
        if b ≤ k then 0 else if t then 0 else 3 := by
    intro t ht b
    induction b with
    | zero => intro _; simp
    | succ b ih =>
        intro hb; have ihb := ih (by omega)
        rw [show 3 * (b + 1) = (3 * b + 2) + 1 by omega,
          foldl_finRange_take_succ _ _ (by omega), foldl_finRange_take_succ _ _ (by omega),
          foldl_finRange_take_succ _ _ (by omega)]
        change eqPairXorStep n k ⟨3 * b + 2, by omega⟩
            (eqPairXorStep n k ⟨3 * b + 1, by omega⟩
              (eqPairXorStep n k ⟨3 * b, by omega⟩ _ _) _) _ = _
        rw [ihb]
        obtain ⟨ho0, ho1, ho2⟩ := eqInterleaveOrder_apply_triple n b (by omega)
        rw [ho0, ho1, ho2]
        by_cases hbk : b = k
        · subst hbk
          simp only [Nat.le_refl, show ¬(b + 1 ≤ b) from by omega, ↓reduceIte]
          rw [eqPairXorStep_hit hk, ht]
        · have hnoop : ∀ {m} (hm : m / 3 ≠ k) (hlt : m < 3 * n) st bt,
              eqPairXorStep n k ⟨m, hlt⟩ st bt = st := fun hm _ _ _ => by
            dsimp only [eqPairXorStep]; simp [hm]
          rw [hnoop (by omega), hnoop (by omega), hnoop (by omega)]
          by_cases hlt : b < k <;> simp [hlt, show b ≤ k ↔ b < k from by omega,
            show b + 1 ≤ k ↔ b < k from by omega]
  rw [hinv _ rfl n (Nat.le_refl n)]; simp only [show ¬(n ≤ k) from by omega, ↓reduceIte]
  cases decide (x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) || !x ⟨2 * n + k, by omega⟩ <;> rfl

private def eqMidStep (n k : Nat) (lvl : Fin (3 * n)) (st : Fin 4) (b : Bool) : Fin 4 :=
  let j := lvl.val / 3
  let r := lvl.val % 3
  if j < k then
    if st.val = 0 then 0
    else if r = 0 then if b then 3 else 2
    else if r = 1 then
      if st.val = 2 then (if b then 0 else 1)
      else if st.val = 3 then (if b then 1 else 0)
      else 1
    else 1
  else if j = k then
    if r = 0 then
      if st.val = 0 then (if b then 3 else 2) else (if b then 1 else 0)
    else if r = 1 then
      if st.val = 0 then (if b then 2 else 3)
      else if st.val = 1 then (if b then 3 else 2)
      else if st.val = 2 then (if b then 0 else 1)
      else (if b then 1 else 0)
    else
      if st.val = 0 then 0
      else if st.val = 1 then (if b then 3 else 0)
      else if st.val = 2 then (if b then 0 else 1)
      else (if b then 3 else 1)
  else
    if st.val = 0 then 0
    else if st.val = 3 then 3
    else if r = 2 then (if b then 0 else 1)
    else 1

/-- Width-`≤ 4` `eqInterleaveOrder`-OBDD representing `(eqGadgetOBDD n k) ∧ ((x_k ≠ u_k) ∨ ¬t_k)`. -/
def eqMidOBDD (n k : Nat) : OBDD (3 * n) :=
  layeredOBDD (eqInterleaveOrder n) 4 (by omega) 1 (fun s => decide (s.val = 0))
    (eqMidStep n k)

private theorem wellOrdered_eqMidOBDD (n k : Nat) :
    WellOrderedOBDD (eqInterleaveOrder n) (eqMidOBDD n k) = true :=
  wellOrdered_layeredOBDD _ 4 (by omega) _ _ _

private theorem width_eqMidOBDD (n k : Nat) :
    obddWidth (eqInterleaveOrder n) (eqMidOBDD n k) ≤ 4 :=
  layeredOBDD_obddWidth_le _ 4 (by omega) _ _ _

private theorem size_eqMidOBDD (n k : Nat) :
    (eqMidOBDD n k).size = 4 * (3 * n + 1) := by
  dsimp only [eqMidOBDD]; rw [layeredOBDD_size]; omega

private theorem eqMidStep_lt {n k b : Nat} (hb : b < k) (hbn : b < n) (st0 : Prop)
    [Decidable st0] (b0 b1 b2 : Bool) :
    eqMidStep n k ⟨3 * b + 2, by omega⟩
      (eqMidStep n k ⟨3 * b + 1, by omega⟩
        (eqMidStep n k ⟨3 * b, by omega⟩ (if st0 then 0 else 1) b0) b1) b2 =
    if st0 ∨ b0 ≠ b1 then 0 else 1 := by
  have hr0 : (3 * b) / 3 = b ∧ (3 * b) % 3 = 0 := ⟨by omega, by omega⟩
  have hr1 : (3 * b + 1) / 3 = b ∧ (3 * b + 1) % 3 = 1 := ⟨by omega, by omega⟩
  have hr2 : (3 * b + 2) / 3 = b ∧ (3 * b + 2) % 3 = 2 := ⟨by omega, by omega⟩
  dsimp only [eqMidStep]; simp only [hr0, hr1, hr2, hb, ↓reduceIte]
  by_cases hst : st0 <;> cases b0 <;> cases b1 <;> cases b2 <;> simp [hst]

private theorem eqMidStep_eq {n k : Nat} (hk : k < n) (st0 : Prop) [Decidable st0]
    (b0 b1 b2 : Bool) :
    eqMidStep n k ⟨3 * k + 2, by omega⟩
      (eqMidStep n k ⟨3 * k + 1, by omega⟩
        (eqMidStep n k ⟨3 * k, by omega⟩ (if st0 then 0 else 1) b0) b1) b2 =
    if (st0 ∨ b2 = true) ∧ (b0 ≠ b1 ∨ b2 = false) then 0
    else if (b0 ≠ b1 ∨ b2 = false) then 1 else 3 := by
  have hr0 : (3 * k) / 3 = k ∧ (3 * k) % 3 = 0 := ⟨by omega, by omega⟩
  have hr1 : (3 * k + 1) / 3 = k ∧ (3 * k + 1) % 3 = 1 := ⟨by omega, by omega⟩
  have hr2 : (3 * k + 2) / 3 = k ∧ (3 * k + 2) % 3 = 2 := ⟨by omega, by omega⟩
  dsimp only [eqMidStep]
  simp only [hr0, hr1, hr2, show ¬(k < k) from Nat.lt_irrefl k, ↓reduceIte]
  by_cases hst : st0 <;> cases b0 <;> cases b1 <;> cases b2 <;> simp [hst]

private theorem eqMidStep_gt {n k b : Nat} (hb : k < b) (hbn : b < n) (gk bk : Prop)
    [Decidable gk] [Decidable bk] (b0 b1 b2 : Bool) :
    eqMidStep n k ⟨3 * b + 2, by omega⟩
      (eqMidStep n k ⟨3 * b + 1, by omega⟩
        (eqMidStep n k ⟨3 * b, by omega⟩
          (if gk ∧ bk then 0 else if bk then 1 else 3) b0) b1) b2 =
    if (gk ∨ b2 = true) ∧ bk then 0 else if bk then 1 else 3 := by
  have hr0 : (3 * b) / 3 = b ∧ (3 * b) % 3 = 0 := ⟨by omega, by omega⟩
  have hr1 : (3 * b + 1) / 3 = b ∧ (3 * b + 1) % 3 = 1 := ⟨by omega, by omega⟩
  have hr2 : (3 * b + 2) / 3 = b ∧ (3 * b + 2) % 3 = 2 := ⟨by omega, by omega⟩
  dsimp only [eqMidStep]
  simp only [hr0, hr1, hr2, show ¬(b < k) from by omega, show b ≠ k from by omega, ↓reduceIte]
  by_cases hbk : bk <;> by_cases hgk : gk <;> cases b2 <;> simp [hbk, hgk]

private theorem eqMidOBDD_eval (n k : Nat) (hk : k < n) (x : Assignment (3 * n)) :
    evalOBDD (eqMidOBDD n k) x =
      (evalOBDD (eqGadgetOBDD n k) x && evalOBDD (eqPairXorOBDD n k) x) := by
  classical
  dsimp only [eqMidOBDD]
  rw [evalOBDD_layeredOBDD, foldl_finRange_eq_take]
  let P_tail (b : Nat) : Prop :=
    ∃ j, k < j ∧ j < b ∧ ∃ (hj : j < n), x ⟨2 * n + j, by omega⟩ = true
  have hinv : ∀ b : Nat, b ≤ n →
      ((List.finRange (3 * n)).take (3 * b)).foldl
        (fun acc lvl => eqMidStep n k lvl acc (x (eqInterleaveOrder n lvl))) 1 =
        if b ≤ k then
          if (∃ j, j < b ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) then 0 else 1
        else
          let gk := (∃ j, j < k ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
            x ⟨2 * n + k, by omega⟩ = true ∨ P_tail b
          let bk := (x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) ∨ x ⟨2 * n + k, by omega⟩ = false
          if gk ∧ bk then 0 else if bk then 1 else 3 := by
    intro b; induction b with
    | zero =>
        intro _
        rw [Nat.mul_zero, List.take_zero, List.foldl_nil]; simp
    | succ b ih =>
        intro hb; have ihb := ih (by omega)
        rw [show 3 * (b + 1) = (3 * b + 2) + 1 by omega,
          foldl_finRange_take_succ _ _ (by omega), foldl_finRange_take_succ _ _ (by omega),
          foldl_finRange_take_succ _ _ (by omega), ihb]
        obtain ⟨ho0, ho1, ho2⟩ := eqInterleaveOrder_apply_triple n b (by omega)
        change eqMidStep n k ⟨3 * b + 2, by omega⟩
            (eqMidStep n k ⟨3 * b + 1, by omega⟩
              (eqMidStep n k ⟨3 * b, by omega⟩ _ _) _) _ = _
        rw [ho0, ho1, ho2]
        by_cases hbk : b < k
        · have hP_iff : (∃ j, j < b + 1 ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ↔
              (∃ j, j < b ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
              x ⟨b, by omega⟩ ≠ x ⟨n + b, by omega⟩ :=
            ⟨fun ⟨j, hj1, _, hne⟩ => if hjb : j = b then Or.inr (hjb ▸ hne)
               else Or.inl ⟨j, by omega, by omega, hne⟩,
             Or.rec (fun ⟨j, hj1, hj2, hne⟩ => ⟨j, by omega, hj2, hne⟩)
               (fun hne => ⟨b, Nat.lt_succ_self b, by omega, hne⟩)⟩
          simp only [show b ≤ k from by omega, show b + 1 ≤ k from by omega, ↓reduceIte]
          rw [eqMidStep_lt (n := n) hbk (by omega)]
          simp only [hP_iff]
        · by_cases heq : b = k
          · subst heq
            have hnpt : P_tail (b + 1) = False :=
              propext ⟨fun ⟨j, hj1, hj2, _⟩ => by omega, False.elim⟩
            simp only [Nat.le_refl, show ¬(b + 1 ≤ b) from by omega, ↓reduceIte]
            rw [eqMidStep_eq hk]; simp only [hnpt, or_false]
          · have hgt : k < b := by omega
            have hpt_iff : P_tail (b + 1) ↔ P_tail b ∨ x ⟨2 * n + b, by omega⟩ = true :=
              ⟨fun ⟨j, hj1, hj2, _, ht⟩ => if hjb : j = b then Or.inr (hjb ▸ ht)
                 else Or.inl ⟨j, hj1, by omega, by omega, ht⟩,
               Or.rec (fun ⟨j, hj1, hj2, hj3, ht⟩ => ⟨j, hj1, by omega, hj3, ht⟩)
                 (fun ht => ⟨b, hgt, Nat.lt_succ_self b, by omega, ht⟩)⟩
            simp only [show ¬(b ≤ k) from by omega, show ¬(b + 1 ≤ k) from by omega, ↓reduceIte]
            rw [eqMidStep_gt (n := n) hgt (by omega)]
            simp only [hpt_iff, or_assoc]
  have hn := hinv n (Nat.le_refl n)
  simp only [show ¬(n ≤ k) from by omega, ↓reduceIte] at hn
  rw [hn]
  have hgk_eq : ((∃ j, j < k ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
        x ⟨2 * n + k, by omega⟩ = true ∨ P_tail n) ↔
      evalOBDD (eqGadgetOBDD n k) x = true := by
    rw [eqGadgetOBDD_eval]; constructor
    · rintro (⟨j, hj1, hj2, hne⟩ | ht | ⟨j, hj1, _, hj3, ht⟩)
      · exact Or.inl ⟨j, hj1, hj2, hne⟩
      · exact Or.inr ⟨k, Nat.le_refl k, hk, ht⟩
      · exact Or.inr ⟨j, by omega, hj3, ht⟩
    · rintro (⟨j, hj1, hj2, hne⟩ | ⟨j, hj1, hj2, ht⟩)
      · exact Or.inl ⟨j, hj1, hj2, hne⟩
      · by_cases hjk : j = k
        · subst hjk; exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ⟨j, by omega, hj2, hj2, ht⟩)
  have hbk_eq : ((x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) ∨
        x ⟨2 * n + k, by omega⟩ = false) ↔
      evalOBDD (eqPairXorOBDD n k) x = true := by
    rw [eqPairXorOBDD_eval n k hk]
    cases x ⟨k, by omega⟩ <;> cases x ⟨n + k, by omega⟩ <;>
      cases x ⟨2 * n + k, by omega⟩ <;> simp
  cases hg : evalOBDD (eqGadgetOBDD n k) x <;> cases hb : evalOBDD (eqPairXorOBDD n k) x
  · have h1 : ¬((∃ j, j < k ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
        x ⟨2 * n + k, by omega⟩ = true ∨ P_tail n) := fun hp => by
      have := hgk_eq.mp hp; rw [hg] at this; cases this
    have h2 : ¬((x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) ∨ x ⟨2 * n + k, by omega⟩ = false) :=
      fun hp => by have := hbk_eq.mp hp; rw [hb] at this; cases this
    simp [h1, h2]
  · have h1 : ¬((∃ j, j < k ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
        x ⟨2 * n + k, by omega⟩ = true ∨ P_tail n) := fun hp => by
      have := hgk_eq.mp hp; rw [hg] at this; cases this
    simp [h1, hbk_eq.mpr hb]
  · have h2 : ¬((x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) ∨ x ⟨2 * n + k, by omega⟩ = false) :=
      fun hp => by have := hbk_eq.mp hp; rw [hb] at this; cases this
    simp [h2]
  · simp [hgk_eq.mpr hg, hbk_eq.mpr hb]

/-- Width-`≤ 4` `eqInterleaveOrder`-OBDD representing `(∃ j < k, x_j ≠ u_j) ∨ (extra_k)`. -/
def eqTailFreeOBDD (n k : Nat) (extra : Option Bool) : OBDD (3 * n) :=
  eqScanOBDD n (fun j => decide (j < k)) (fun _ => false) (fun j => if j = k then extra else none)

private theorem wellOrdered_eqTailFreeOBDD (n k : Nat) (extra : Option Bool) :
    WellOrderedOBDD (eqInterleaveOrder n) (eqTailFreeOBDD n k extra) = true :=
  wellOrdered_eqScanOBDD _ _ _ _

private theorem width_eqTailFreeOBDD (n k : Nat) (extra : Option Bool) :
    obddWidth (eqInterleaveOrder n) (eqTailFreeOBDD n k extra) ≤ 4 :=
  width_eqScanOBDD _ _ _ _

private theorem size_eqTailFreeOBDD (n k : Nat) (extra : Option Bool) :
    (eqTailFreeOBDD n k extra).size = 4 * (3 * n + 1) :=
  size_eqScanOBDD _ _ _ _

private theorem eqTailFreeOBDD_eval (n k : Nat) (extra : Option Bool) (x : Assignment (3 * n)) :
    evalOBDD (eqTailFreeOBDD n k extra) x = true ↔
      (∃ j, j < k ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
      match extra with
      | none => False
      | some want => ∃ (hk : k < n), x ⟨k, by omega⟩ = want := by
  dsimp only [eqTailFreeOBDD]
  rw [eqScanOBDD_eval]
  constructor
  · rintro ⟨j, hj, ⟨hc, hne⟩ | ⟨_, want, hax, hxw⟩ | ⟨ht, _⟩⟩
    · exact Or.inl ⟨j, of_decide_eq_true hc, hj, hne⟩
    · by_cases hjk : j = k
      · subst hjk; simp at hax; exact Or.inr (by rw [hax]; exact ⟨hj, hxw⟩)
      · simp [hjk] at hax
    · cases ht
  · rintro (⟨j, hjk, hj, hne⟩ | hm)
    · exact ⟨j, hj, Or.inl ⟨decide_eq_true hjk, hne⟩⟩
    · cases extra with
      | none => cases hm
      | some want =>
          exact ⟨k, hm.1, Or.inr (Or.inl ⟨decide_eq_false (Nat.lt_irrefl k), want, by simp, hm.2⟩)⟩

private theorem range_add_map (a b : Nat) :
    List.range a ++ (List.range b).map (a + ·) = List.range (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 from by omega, List.range_succ, List.range_succ,
        List.map_append, List.map_singleton, ← List.append_assoc, ih]

private theorem levelOf_of_prefixVars_range {P : Prefix} {N v : Nat}
    (hp : prefixVars P = List.range N) (hv : v < N) : levelOf P v = v := by
  have haux : ∀ (Q : Prefix) (start : Nat),
      Q.map Prod.snd = (List.range N).drop start →
      ∀ w, start ≤ w → w < N → levelOf Q w = w - start := by
    intro Q
    induction Q with
    | nil =>
        intro start hd w hs hw
        have hnil : (List.range N).drop start = [] := hd.symm
        have hlen := congrArg List.length hnil
        rw [List.length_drop, List.length_range, List.length_nil] at hlen
        omega
    | cons p ps ih =>
        intro start hd w hs hw
        have hlt : start < N := by omega
        have hcons : (List.range N).drop start = start :: (List.range N).drop (start + 1) := by
          rw [← List.getElem_cons_drop (i := start) (by rw [List.length_range]; exact hlt),
            List.getElem_range]
        rw [hcons] at hd
        have hp2 : p.2 = start := (List.cons.inj hd).1
        have hps : ps.map Prod.snd = (List.range N).drop (start + 1) := (List.cons.inj hd).2
        dsimp only [levelOf]
        rw [hp2]
        by_cases hws : w = start
        · subst hws; simp
        · have ih' := ih (start + 1) hps w (by omega) hw
          simp only [hws, ↓reduceIte, ih']
          omega
  have h0 := haux P 0 (by simpa using hp) v (Nat.zero_le v) hv
  simpa using h0

private theorem eqPrefix_vars_eq (n : Nat) : prefixVars (eqPCNF n).qprefix = List.range (3 * n) := by
  dsimp only [eqPCNF, prefixVars]
  simp only [List.map_append, List.map_map]
  change (List.range n).map id ++ (List.range n).map (n + ·) ++
    (List.range n).map (2 * n + ·) = List.range (3 * n)
  rw [List.map_id, range_add_map n n, show n + n = 2 * n from by omega,
    range_add_map (2 * n) n, show 2 * n + n = 3 * n from by omega]

private theorem eqTailFree_onlyDepsIn (n k : Nat) (hk : k < n) :
    obddOnlyDepsIn (eqInterleaveOrder n)
      (fun w : Fin (3 * n) => isAllowedVarBefore (equalityQBF n) (n + k) true w.val)
      (eqTailFreeOBDD n (k + 1) none) = true := by
  rw [obddOnlyDepsIn, List.all_eq_true]
  intro w _
  by_cases hw : isAllowedVarBefore (equalityQBF n) (n + k) true w.val = true
  · simp [hw]
  · simp only [hw, Bool.false_or]
    rw [obddSemIndepVar_iff (wellOrdered_eqTailFreeOBDD n (k + 1) none)]
    intro x b
    apply Bool.eq_iff_iff.mpr
    rw [eqTailFreeOBDD_eval, eqTailFreeOBDD_eval]
    have hmem_var : ∀ j < k + 1, j < n → (j = w.val ∨ n + j = w.val) → False := by
      intro j hj hn hvw
      have hw_mem : w.val ∈ prefixVars (equalityQBF n).qprefix := by
        change w.val ∈ prefixVars (eqPCNF n).qprefix
        rw [eqPrefix_vars_eq n, List.mem_range]; exact w.isLt
      have hw_lvl : levelOf (equalityQBF n).qprefix w.val = w.val := by
        change levelOf (eqPCNF n).qprefix w.val = w.val
        exact levelOf_of_prefixVars_range (eqPrefix_vars_eq n) w.isLt
      have hu_lvl : levelOf (equalityQBF n).qprefix (n + k) = n + k := by
        change levelOf (eqPCNF n).qprefix (n + k) = n + k
        exact levelOf_of_prefixVars_range (eqPrefix_vars_eq n) (by omega)
      have hallow : isAllowedVarBefore (equalityQBF n) (n + k) true w.val = true := by
        simp only [isAllowedVarBefore, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          hw_lvl, hu_lvl]
        exact ⟨hw_mem, by rcases hvw with hvw | hvw <;> omega⟩
      exact hw hallow
    have hcongr : ∀ j (hj1 : j < k + 1) (hj2 : j < n),
        (Function.update x w b ⟨j, by omega⟩ ≠ Function.update x w b ⟨n + j, by omega⟩) ↔
        (x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) := fun j hj1 hj2 => by
      have h1 : (⟨j, by omega⟩ : Fin (3 * n)) ≠ w :=
        fun heq => hmem_var j hj1 hj2 (Or.inl (congrArg Fin.val heq))
      have h2 : (⟨n + j, by omega⟩ : Fin (3 * n)) ≠ w :=
        fun heq => hmem_var j hj1 hj2 (Or.inr (congrArg Fin.val heq))
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
    have hex : (∃ j, j < k + 1 ∧ ∃ (hj : j < n),
          Function.update x w b ⟨j, by omega⟩ ≠ Function.update x w b ⟨n + j, by omega⟩) ↔
        (∃ j, j < k + 1 ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) :=
      ⟨fun ⟨j, h1, h2, hne⟩ => ⟨j, h1, h2, (hcongr j h1 h2).mp hne⟩,
       fun ⟨j, h1, h2, hne⟩ => ⟨j, h1, h2, (hcongr j h1 h2).mpr hne⟩⟩
    dsimp only; simp only [or_false]; exact hex

private theorem eq_univRed_valid {N k : Nat} (hk : k < N) (cVal : Bool)
    {prev : List (QOBDDProjStep (3 * N))} (hpos : 0 < prev.length)
    (hlast : (prev[prev.length - 1]'(by omega)).obdd = eqTailFreeOBDD N (k + 1) none) :
    (QOBDDProjStep.univRed (prev.length - 1) (N + k) cVal
      (eqTailFreeOBDD N k (some !cVal))).isValid (equalityQBF N) (3 * N)
        (eqInterleaveOrder N) (prev.map QOBDDProjStep.obdd) = true := by
  dsimp only [QOBDDProjStep.isValid]
  let ob := prev.map QOBDDProjStep.obdd
  have hlp : ob[prev.length - 1]? = some (eqTailFreeOBDD N (k + 1) none) := by
    dsimp only [ob]; rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
      Option.map_some, hlast]
  have hqu : quantOf (equalityQBF N).qprefix (N + k) = some .univ :=
    (sigma3_var_props (eqSplit N)).2.2.1 (N + k)
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) |>.1
  rw [hlp]
  simp only [show N + k < 3 * N from by omega, ↓reduceDIte, hqu, beq_self_eq_true,
    Bool.true_and, wellOrdered_eqTailFreeOBDD, eqTailFree_onlyDepsIn N k hk]
  refine (obddEquivSameOrder_iff (wellOrdered_eqTailFreeOBDD N k (some !cVal))
    (wellOrdered_obddRestrict (wellOrdered_eqTailFreeOBDD N (k + 1) none) _ _).1).mpr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  rw [evalOBDD_obddRestrict (wellOrdered_eqTailFreeOBDD N (k + 1) none),
    eqTailFreeOBDD_eval, eqTailFreeOBDD_eval]
  let uk : Fin (3 * N) := ⟨N + k, by omega⟩
  have hune : ∀ {a : Nat} (ha : a < 3 * N), a ≠ N + k → (⟨a, ha⟩ : Fin (3 * N)) ≠ uk :=
    fun _ hne => Fin.ne_of_val_ne hne
  have hcon : (∃ j, j < k ∧ ∃ (hj : j < N), x ⟨j, by omega⟩ ≠ x ⟨N + j, by omega⟩) ∨
      (∃ (_ : k < N), x ⟨k, by omega⟩ = !cVal) ↔
      (∃ j, j < k + 1 ∧ ∃ (hj : j < N),
        Function.update x uk cVal ⟨j, by omega⟩ ≠ Function.update x uk cVal ⟨N + j, by omega⟩) :=
    ⟨Or.rec (fun ⟨j, hj1, hj2, hne⟩ => ⟨j, by omega, hj2, by
       rwa [Function.update_of_ne (hune _ (by omega)), Function.update_of_ne (hune _ (by omega))]⟩)
      (fun ⟨hkn, hxk⟩ => ⟨k, Nat.lt_succ_self k, hkn, by
       rw [Function.update_of_ne (hune _ (by omega)), Function.update_self, hxk]; cases cVal <;> decide⟩),
     fun ⟨j, hj1, hj2, hne⟩ => if hjk : j = k then Or.inr ⟨hjk ▸ hj2, by
       subst hjk; rw [Function.update_of_ne (hune _ (by omega)), Function.update_self] at hne
       cases hx : x ⟨j, by omega⟩ <;> cases cVal <;> simp_all⟩
     else Or.inl ⟨j, by omega, hj2, by
       rwa [Function.update_of_ne (hune _ (by omega)), Function.update_of_ne (hune _ (by omega))] at hne⟩⟩
  dsimp only [uk] at hcon; dsimp only; simp only [hcon, or_false]

/-- **Explicit `O(n^2)` Width-`≤ 4` `OBDD(∧, ∃, ∀)` Refutation of `equalityQBF n`:**
Every `n : Nat` admits a `QOBDDProjProof (equalityQBF n) (3 * n) _ (eqInterleaveOrder n)`
with `maxWidth ≤ 4`, `lineCount ≤ 9 * n + 5`, and `totalSize ≤ 108 * (n + 1) ^ 2 + 1`. -/
theorem obddProj_equalityQBF_poly_refutation (n : Nat) :
    ∃ (hm : pcnfVarBound (equalityQBF n) ≤ 3 * n)
      (P : QOBDDProjProof (equalityQBF n) (3 * n) hm (eqInterleaveOrder n)),
      P.maxWidth ≤ 4 ∧ P.lineCount ≤ 9 * n + 5 ∧ P.totalSize ≤ 108 * (n + 1) ^ 2 + 1 := by
  have hm : pcnfVarBound (equalityQBF n) ≤ 3 * n :=
    pcnfVarBound_le_of_prefix_lt fun v hv => by
      change v ∈ prefixVars (eqPCNF n).qprefix at hv
      rwa [eqPrefix_vars_eq n, List.mem_range] at hv
  let π := eqInterleaveOrder n
  cases n with
  | zero =>
      let st : QOBDDProjStep 0 := .axiomClause [] (OBDD.falseConst 0)
      have hax : [] ∈ (equalityQBF 0).matrix := by simp [equalityQBF, eqPCNF, eqMatrix]
      have hst : st.isValid (equalityQBF 0) 0 π [] = true := by
        dsimp only [QOBDDProjStep.isValid, st]
        have himp : obddImplies π (clauseOBDD π (qClauseToClause 0 [])) (OBDD.falseConst 0) = true := by
          refine (obddImplies_iff (wellOrdered_clauseOBDD π _) (wellOrdered_falseConst π)).2.mpr
            fun x hx => ?_
          rw [evalOBDD_clauseOBDD, eval_qClauseToClause_fin x [] (fun _ h => by cases h)] at hx
          cases hx
        simp [hax, wellOrdered_falseConst, himp]
      let P : QOBDDProjProof (equalityQBF 0) 0 hm π :=
        { steps := [st], valid := qobddProjStepsValid_single [] st hst,
          nonempty := List.cons_ne_nil _ _, last_false := rfl }
      refine ⟨hm, P, ?_, by simp [P, QOBDDProjProof.lineCount],
        by dsimp only [P, QOBDDProjProof.totalSize, st, QOBDDProjStep.obdd, OBDD.falseConst,
             OBDD.size]; simp⟩
      have hw0 := obddWidth_le_size π (OBDD.falseConst 0)
      simp only [OBDD.size, OBDD.falseConst, List.length_singleton] at hw0
      have : P.maxWidth ≤ 1 := foldr_max_le _ fun w hw => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        rcases List.mem_singleton.mp hs with rfl; exact hw0
      omega
  | succ m =>
      let N := m + 1
      let goalCl : QClause := (List.range N).map fun j => ⟨2 * N + j, true⟩
      have hgoal_mem : goalCl ∈ (equalityQBF N).matrix := by
        dsimp only [equalityQBF, eqPCNF, eqMatrix]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have hpair_mem : ∀ k < N,
          ([⟨k, true⟩, ⟨N + k, true⟩, ⟨2 * N + k, false⟩] : QClause) ∈ (equalityQBF N).matrix ∧
          ([⟨k, false⟩, ⟨N + k, false⟩, ⟨2 * N + k, false⟩] : QClause) ∈ (equalityQBF N).matrix := by
        intro k hk
        dsimp only [equalityQBF, eqPCNF, eqMatrix]
        exact ⟨List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩),
          List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨k, List.mem_range.mpr hk, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
      have hphase1 : ∀ k ≤ N,
          ∃ prev : List (QOBDDProjStep (3 * N)),
            qobddProjStepsValid (equalityQBF N) (3 * N) π [] prev = true ∧
            ∃ (hpos : 0 < prev.length),
              (prev[prev.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).obdd = eqGadgetOBDD N k ∧
              (∀ s ∈ prev, obddWidth π s.obdd ≤ 4 ∧ s.obdd.size ≤ 4 * (3 * N + 1)) ∧
              prev.length ≤ 5 * k + 1 := by
        intro k
        induction k with
        | zero =>
            intro _
            let st0 : QOBDDProjStep (3 * N) := .axiomClause goalCl (eqGadgetOBDD N 0)
            have hst0 : st0.isValid (equalityQBF N) (3 * N) π [] = true := by
              have hord : WellOrderedOBDD π (eqGadgetOBDD N 0) = true := by
                dsimp only [π]; exact wellOrdered_eqGadgetOBDD N 0
              have himp : obddImplies π (clauseOBDD π (qClauseToClause (3 * N) goalCl))
                  (eqGadgetOBDD N 0) = true := by
                refine (obddImplies_iff (wellOrdered_clauseOBDD π _) hord).2.mpr fun x hx => ?_
                rw [evalOBDD_clauseOBDD, eval_qClauseToClause_fin x goalCl (fun l hl => by
                  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl; rw [List.mem_range] at hj
                  dsimp only; omega), QClause.eval_eq_true_iff] at hx
                obtain ⟨l, hl, hlev⟩ := hx
                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl; rw [List.mem_range] at hj
                dsimp only [QLit.eval, finToQAssign, N] at hlev
                simp only [show 2 * (m + 1) + j < 3 * (m + 1) from by omega, ↓reduceDIte, beq_true] at hlev
                exact (eqGadgetOBDD_eval N 0 x).mpr (Or.inr ⟨j, Nat.zero_le j, hj, hlev⟩)
              dsimp only [QOBDDProjStep.isValid, st0]
              simp only [hgoal_mem, decide_true, hord, himp, Bool.and_self]
            refine ⟨[st0], qobddProjStepsValid_single [] st0 hst0, by simp, rfl, ?_, by simp⟩
            intro s hs; rcases List.mem_singleton.mp hs with rfl
            exact ⟨width_eqGadgetOBDD N 0, le_of_eq (size_eqGadgetOBDD N 0)⟩
        | succ k ih =>
            intro hk1; have hk : k < N := by omega
            obtain ⟨prev, hprev_val, hprev_pos, hprev_last, hprev_bnd, hprev_len⟩ := ih (by omega)
            let c0 : QClause := [⟨k, true⟩, ⟨N + k, true⟩, ⟨2 * N + k, false⟩]
            let c1 : QClause := [⟨k, false⟩, ⟨N + k, false⟩, ⟨2 * N + k, false⟩]
            let sA0 : QOBDDProjStep (3 * N) := .axiomClause c0 (qClauseLayeredOBDD π c0)
            let sA1 : QOBDDProjStep (3 * N) := .axiomClause c1 (qClauseLayeredOBDD π c1)
            let sPair : QOBDDProjStep (3 * N) := .conjImplies prev.length (prev.length + 1) (eqPairXorOBDD N k)
            let sMid : QOBDDProjStep (3 * N) := .conjImplies (prev.length - 1) (prev.length + 2) (eqMidOBDD N k)
            let sProj : QOBDDProjStep (3 * N) :=
              .projImplies (prev.length + 3) ⟨2 * N + k, by omega⟩ (eqGadgetOBDD N (k + 1))
            let newSteps := [sA0, sA1, sPair, sMid, sProj]
            have hcv : ∀ (b0 b1 : Bool) (l : QLit),
                l ∈ [⟨k, b0⟩, ⟨N + k, b1⟩, ⟨2 * N + k, false⟩] → l.var < 3 * N := fun _ _ l hl => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega
            have hPair : sPair.isValid (equalityQBF N) (3 * N) π
                ((prev ++ [sA0, sA1]).map QOBDDProjStep.obdd) = true := by
              refine eq_conj_step_valid ?_ ?_ (wellOrdered_qClauseLayeredOBDD π c0)
                (wellOrdered_qClauseLayeredOBDD π c1) (wellOrdered_eqPairXorOBDD N k) fun x hx0 hx1 => ?_
              · rw [List.getElem?_map, List.getElem?_append_right (by omega)]; simp [sA0, QOBDDProjStep.obdd]
              · rw [List.getElem?_map, List.getElem?_append_right (by omega)]
                simp [show prev.length + 1 - prev.length = 1 from by omega, sA1, QOBDDProjStep.obdd]
              · rw [evalOBDD_qClauseLayeredOBDD π c0 x (hcv true true)] at hx0
                rw [evalOBDD_qClauseLayeredOBDD π c1 x (hcv false false)] at hx1
                rw [eqPairXorOBDD_eval N k hk x]
                have h0 : k < 3 * (m + 1) := by omega
                have h1 : N + k < 3 * (m + 1) := by omega
                have h2 : 2 * N + k < 3 * (m + 1) := by omega
                simp only [c0, c1, QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
                  finToQAssign, h0, h1, h2, ↓reduceDIte] at hx0 hx1
                cases b0 : x ⟨k, by omega⟩ <;> cases b1 : x ⟨N + k, by omega⟩ <;>
                  cases b2 : x ⟨2 * N + k, by omega⟩ <;> simp_all
            have hMid : sMid.isValid (equalityQBF N) (3 * N) π
                ((prev ++ [sA0, sA1, sPair]).map QOBDDProjStep.obdd) = true := by
              refine eq_conj_step_valid ?_ ?_ (wellOrdered_eqGadgetOBDD N k)
                (wellOrdered_eqPairXorOBDD N k) (wellOrdered_eqMidOBDD N k) fun x h1 h2 => ?_
              · rw [List.getElem?_map, List.getElem?_append_left (by omega),
                  List.getElem?_eq_getElem (by omega), Option.map_some, hprev_last]
              · rw [List.getElem?_map, List.getElem?_append_right (by omega)]
                simp [show prev.length + 2 - prev.length = 2 from by omega, sPair, QOBDDProjStep.obdd]
              · rw [eqMidOBDD_eval N k hk x, h1, h2]; rfl
            have hProj : sProj.isValid (equalityQBF N) (3 * N) π
                ((prev ++ [sA0, sA1, sPair, sMid]).map QOBDDProjStep.obdd) = true := by
              dsimp only [QOBDDProjStep.isValid, sProj]
              let ob4 := (prev ++ [sA0, sA1, sPair, sMid]).map QOBDDProjStep.obdd
              have hlm : ob4[prev.length + 3]? = some (eqMidOBDD N k) := by
                dsimp only [ob4]; rw [List.getElem?_map, List.getElem?_append_right (by omega)]
                simp [show prev.length + 3 - prev.length = 3 from by omega, sMid, QOBDDProjStep.obdd]
              rw [hlm]
              have hwo' : WellOrderedOBDD π (eqGadgetOBDD N (k + 1)) = true := wellOrdered_eqGadgetOBDD N (k + 1)
              rw [Bool.and_eq_true]; refine ⟨hwo', ?_⟩
              obtain ⟨hordEx, _, hevEx⟩ := obddExists_spec (wellOrdered_eqMidOBDD N k) ⟨2 * N + k, by omega⟩
              refine (obddImplies_iff hordEx (wellOrdered_eqGadgetOBDD N (k + 1))).2.mpr fun x hex => ?_
              rw [hevEx x, Bool.or_eq_true] at hex; rw [eqGadgetOBDD_eval]
              have hbranch : ∀ tv : Bool,
                  evalOBDD (eqMidOBDD N k) (Function.update x ⟨2 * N + k, by omega⟩ tv) = true →
                  (∃ j, j < k + 1 ∧ ∃ (hj : j < N), x ⟨j, by omega⟩ ≠ x ⟨N + j, by omega⟩) ∨
                  (∃ j, k + 1 ≤ j ∧ ∃ (hj : j < N), x ⟨2 * N + j, by omega⟩ = true) := by
                intro tv htv
                rw [eqMidOBDD_eval N k hk, Bool.and_eq_true, eqGadgetOBDD_eval,
                  eqPairXorOBDD_eval N k hk] at htv
                have hupX : ∀ (j : Nat) (_ : j < N),
                    Function.update x ⟨2 * N + k, by omega⟩ tv ⟨j, by omega⟩ = x ⟨j, by omega⟩ :=
                  fun j hj => Function.update_of_ne (Fin.ne_of_val_ne (show (j : Nat) ≠ 2 * N + k from by omega)) _ _
                have hupU : ∀ (j : Nat) (_ : j < N),
                    Function.update x ⟨2 * N + k, by omega⟩ tv ⟨N + j, by omega⟩ = x ⟨N + j, by omega⟩ :=
                  fun j hj =>
                    Function.update_of_ne (Fin.ne_of_val_ne (show (N + j : Nat) ≠ 2 * N + k from by omega)) _ _
                rcases htv.1 with ⟨j, hj1, hj2, hne⟩ | ⟨j, hj1, hj2, hjt⟩
                · left; refine ⟨j, by omega, hj2, ?_⟩; rwa [hupX j hj2, hupU j hj2] at hne
                · by_cases hjk : j = k
                  · subst hjk; rw [Function.update_self] at hjt; subst hjt
                    rcases Bool.or_eq_true_iff.mp htv.2 with hne | hft
                    · left; refine ⟨j, Nat.lt_succ_self j, hk, ?_⟩
                      have hne' := of_decide_eq_true hne; rwa [hupX j hk, hupU j hk] at hne'
                    · simp [Function.update_self] at hft
                  · right; refine ⟨j, by omega, hj2, ?_⟩
                    rwa [Function.update_of_ne
                      (Fin.ne_of_val_ne (show (2 * N + j : Nat) ≠ 2 * N + k from by omega))] at hjt
              rcases hex with h0 | h1; exact hbranch false h0; exact hbranch true h1
            have hnew_val : qobddProjStepsValid (equalityQBF N) (3 * N) π
                (prev.map QOBDDProjStep.obdd) newSteps = true := by
              simp only [newSteps, qobddProjStepsValid, Bool.and_eq_true, and_true]
              exact ⟨eq_ax_step_valid hm (hpair_mem k hk).1,
                by simpa [List.map_append] using eq_ax_step_valid hm (hpair_mem k hk).2,
                by simpa [List.map_append] using hPair, by simpa [List.map_append] using hMid,
                by simpa [List.map_append] using hProj⟩
            refine ⟨prev ++ newSteps, qobddProjStepsValid_append [] prev newSteps hprev_val hnew_val,
              by simp [newSteps], by
                rw [List.getElem_append_right (by simp [newSteps])]
                simp [newSteps, sProj, QOBDDProjStep.obdd],
              ?_, by simp [newSteps]; omega⟩
            intro s hs; rcases List.mem_append.mp hs with hs1 | hs2
            · exact hprev_bnd s hs1
            · simp only [newSteps, List.mem_cons, List.not_mem_nil, or_false] at hs2
              rcases hs2 with rfl | rfl | rfl | rfl | rfl
              · dsimp only [sA0, QOBDDProjStep.obdd]
                exact ⟨le_trans (width_qClauseLayeredOBDD π c0) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
              · dsimp only [sA1, QOBDDProjStep.obdd]
                exact ⟨le_trans (width_qClauseLayeredOBDD π c1) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
              · exact ⟨width_eqPairXorOBDD N k, le_of_eq (size_eqPairXorOBDD N k)⟩
              · exact ⟨width_eqMidOBDD N k, le_of_eq (size_eqMidOBDD N k)⟩
              · exact ⟨width_eqGadgetOBDD N (k + 1), le_of_eq (size_eqGadgetOBDD N (k + 1))⟩
      obtain ⟨p1, hp1_val, hp1_pos, hp1_last, hp1_bnd, hp1_len⟩ := hphase1 N (Nat.le_refl N)
      let stH : QOBDDProjStep (3 * N) :=
        .conjImplies (p1.length - 1) (p1.length - 1) (eqTailFreeOBDD N N none)
      have hstH : stH.isValid (equalityQBF N) (3 * N) π (p1.map QOBDDProjStep.obdd) = true := by
        refine eq_conj_step_valid ?_ ?_ (wellOrdered_eqGadgetOBDD N N)
          (wellOrdered_eqGadgetOBDD N N) (wellOrdered_eqTailFreeOBDD N N none) fun x hx _ => ?_
        · rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hp1_last]
        · rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hp1_last]
        · rw [eqGadgetOBDD_eval] at hx; rw [eqTailFreeOBDD_eval]
          rcases hx with h1 | ⟨j, _, _, _⟩; exact Or.inl h1; omega
      let p2init := p1 ++ [stH]
      have hp2init_val : qobddProjStepsValid (equalityQBF N) (3 * N) π [] p2init = true :=
        qobddProjStepsValid_append [] p1 [stH] hp1_val (qobddProjStepsValid_single _ stH hstH)
      have hp2init_bnd : ∀ s ∈ p2init, obddWidth π s.obdd ≤ 4 ∧ s.obdd.size ≤ 4 * (3 * N + 1) := by
        intro s hs; rcases List.mem_append.mp hs with h1 | h2
        · exact hp1_bnd s h1
        · rcases List.mem_singleton.mp h2 with rfl
          exact ⟨width_eqTailFreeOBDD N N none, le_of_eq (size_eqTailFreeOBDD N N none)⟩
      have hphase2 : ∀ d : Nat, d ≤ N →
          ∃ prev : List (QOBDDProjStep (3 * N)),
            qobddProjStepsValid (equalityQBF N) (3 * N) π [] prev = true ∧
            ∃ (hpos : 0 < prev.length),
              (prev[prev.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).obdd =
                eqTailFreeOBDD N (N - d) none ∧
              (∀ s ∈ prev, obddWidth π s.obdd ≤ 4 ∧ s.obdd.size ≤ 4 * (3 * N + 1)) ∧
              prev.length ≤ p2init.length + 3 * d := by
        intro d; induction d with
        | zero =>
            intro _; refine ⟨p2init, hp2init_val, by simp [p2init], ?_, hp2init_bnd, by simp⟩
            rw [List.getElem_append_right (by
              dsimp only [p2init]; rw [List.length_append, List.length_singleton]; omega)]
            simp [stH, QOBDDProjStep.obdd]
        | succ d ih =>
            intro hd1; obtain ⟨prev, hval, hpos, hlast, hbnd, hlen⟩ := ih (by omega)
            let k := N - (d + 1); have hk_lt : k < N := by omega
            have hlast' : (prev[prev.length - 1]'(by omega)).obdd = eqTailFreeOBDD N (k + 1) none := by
              simpa [show k + 1 = N - d from by omega] using hlast
            let s0 : QOBDDProjStep (3 * N) :=
              .univRed (prev.length - 1) (N + k) false (eqTailFreeOBDD N k (some true))
            let s1 : QOBDDProjStep (3 * N) :=
              .univRed (prev.length - 1) (N + k) true (eqTailFreeOBDD N k (some false))
            let sConj : QOBDDProjStep (3 * N) :=
              .conjImplies prev.length (prev.length + 1) (eqTailFreeOBDD N k none)
            have hs0_val := eq_univRed_valid hk_lt false hpos hlast'
            have hs1_val : s1.isValid (equalityQBF N) (3 * N) π ((prev ++ [s0]).map QOBDDProjStep.obdd) = true := by
              have hbase := eq_univRed_valid hk_lt true hpos hlast'
              dsimp only [QOBDDProjStep.isValid, s1, π] at hbase ⊢
              rwa [List.map_append, List.getElem?_append_left (by simp only [List.length_map]; omega)]
            have hConj_val : sConj.isValid (equalityQBF N) (3 * N) π
                ((prev ++ [s0, s1]).map QOBDDProjStep.obdd) = true := by
              refine eq_conj_step_valid ?_ ?_ (wellOrdered_eqTailFreeOBDD N k (some true))
                (wellOrdered_eqTailFreeOBDD N k (some false)) (wellOrdered_eqTailFreeOBDD N k none) fun x h1 h2 => ?_
              · rw [List.getElem?_map, List.getElem?_append_right (by omega)]; simp [s0, QOBDDProjStep.obdd]
              · rw [List.getElem?_map, List.getElem?_append_right (by omega)]
                simp [show prev.length + 1 - prev.length = 1 from by omega, s1, QOBDDProjStep.obdd]
              · simp only [eqTailFreeOBDD_eval] at h1 h2 ⊢
                rcases h1 with ha | ⟨_, hxt⟩
                · exact Or.inl ha
                · rcases h2 with ha | ⟨_, hxf⟩; exact Or.inl ha; rw [hxt] at hxf; cases hxf
            have hadd_val : qobddProjStepsValid (equalityQBF N) (3 * N) π
                (prev.map QOBDDProjStep.obdd) [s0, s1, sConj] = true := by
              simp only [qobddProjStepsValid, Bool.and_eq_true, and_true]
              exact ⟨hs0_val, by simpa [List.map_append] using hs1_val, by simpa [List.map_append] using hConj_val⟩
            refine ⟨prev ++ [s0, s1, sConj], qobddProjStepsValid_append [] prev [s0, s1, sConj] hval hadd_val,
              by simp, (by
                rw [List.getElem_append_right (by
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
                simp [sConj, QOBDDProjStep.obdd, k]), ?_, by simp; omega⟩
            intro s hs; rcases List.mem_append.mp hs with hs1 | hs2
            · exact hbnd s hs1
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
              rcases hs2 with rfl | rfl | rfl <;>
                exact ⟨width_eqTailFreeOBDD N _ _, le_of_eq (size_eqTailFreeOBDD N _ _)⟩
      obtain ⟨p2, hp2_val, hp2_pos, hp2_last, hp2_bnd, hp2_len⟩ := hphase2 N (Nat.le_refl N)
      rw [Nat.sub_self] at hp2_last
      let stFin : QOBDDProjStep (3 * N) := .conjImplies (p2.length - 1) (p2.length - 1) (OBDD.falseConst (3 * N))
      have hstFin : stFin.isValid (equalityQBF N) (3 * N) π (p2.map QOBDDProjStep.obdd) = true := by
        refine eq_conj_step_valid ?_ ?_ (wellOrdered_eqTailFreeOBDD N 0 none)
          (wellOrdered_eqTailFreeOBDD N 0 none) (wellOrdered_falseConst π) fun x hx _ => ?_
        · rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hp2_last]
        · rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hp2_last]
        · rw [eqTailFreeOBDD_eval] at hx; dsimp only at hx; rcases hx with ⟨j, hj, _⟩ | hf; omega; cases hf
      let stepsAll := p2 ++ [stFin]
      have hvalAll : qobddProjStepsValid (equalityQBF N) (3 * N) π [] stepsAll = true :=
        qobddProjStepsValid_append [] p2 [stFin] hp2_val (qobddProjStepsValid_single _ stFin hstFin)
      let P : QOBDDProjProof (equalityQBF N) (3 * N) hm π :=
        ⟨stepsAll, hvalAll, by simp [stepsAll], by simp [stepsAll, stFin, QOBDDProjStep.obdd]⟩
      have hlines : P.lineCount ≤ 9 * N + 5 := by
        dsimp only [P, QOBDDProjProof.lineCount, stepsAll]; dsimp only [p2init] at hp2_len
        simp only [List.length_append, List.length_cons, List.length_nil] at hp2_len ⊢; omega
      have hw0 : obddWidth π (OBDD.falseConst (3 * N)) ≤ 4 := by
        have h := obddWidth_le_size π (OBDD.falseConst (3 * N))
        simp only [OBDD.size, OBDD.falseConst, List.length_singleton] at h; dsimp only [OBDD.falseConst]; omega
      have hmaxW : P.maxWidth ≤ 4 := foldr_max_le _ fun w hw => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw; rcases List.mem_append.mp hs with hs1 | hs2
        · exact (hp2_bnd s hs1).1
        · rcases List.mem_singleton.mp hs2 with rfl; exact hw0
      have hsz_step : ∀ s ∈ stepsAll, s.obdd.size ≤ 4 * (3 * N + 1) := fun s hs => by
        rcases List.mem_append.mp hs with hs1 | hs2
        · exact (hp2_bnd s hs1).2
        · rcases List.mem_singleton.mp hs2 with rfl
          dsimp only [stFin, QOBDDProjStep.obdd, OBDD.falseConst, OBDD.size]; rw [List.length_singleton]; omega
      have htot : P.totalSize ≤ 108 * (N + 1) ^ 2 + 1 := by
        dsimp only [P, QOBDDProjProof.totalSize]
        have hf := list_foldl_size_le (fun s : QOBDDProjStep (3 * N) => s.obdd.size)
          (4 * (3 * N + 1)) stepsAll 0 hsz_step
        rw [Nat.zero_add] at hf; change stepsAll.length ≤ 9 * N + 5 at hlines
        calc stepsAll.foldl (fun acc s => acc + s.obdd.size) 0 ≤ stepsAll.length * (4 * (3 * N + 1)) := hf
          _ ≤ (9 * N + 5) * (4 * (3 * N + 1)) := Nat.mul_le_mul_right _ hlines
          _ ≤ 108 * (N + 1) ^ 2 + 1 := by nlinarith
      exact ⟨hm, P, hmaxW, hlines, htot⟩

/-! ## Section 2: `EQ'_n` (`eqPrimeQBF n`), `Lemma 5`, `Proposition 4`, & `O(n^2)` `QOBDDProjProof` -/

/-- Closed `Σ_3` `PCNF` for the Mengel–Slivovsky (*SAT 2021*, §4.3) bounded-width equality variant
`EQ'_n`: prefix `∃ x_0..x_{n-1} ∀ u_0..u_{n-1} ∃ t_0..t_{n-1} ∃ e_0..e_{n-1}`, splitting
`t_0 ∨ ⋯ ∨ t_{n-1}` into `3`-clauses via auxiliary chain variables `e_0..e_{n-2}`. -/
def eqPrimeQBF (n : Nat) : PCNF where
  qprefix :=
    (List.range n).map (Quant.exist, ·) ++
    (List.range n).map (fun i => (Quant.univ, n + i)) ++
    (List.range n).map (fun i => (Quant.exist, 2 * n + i)) ++
    (List.range n).map (fun i => (Quant.exist, 3 * n + i))
  matrix :=
    match n with
    | 0 => [[]]
    | 1 =>
        [[⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩],
         [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩],
         [⟨2, true⟩]]
    | k + 2 =>
        ((List.range (k + 2)).flatMap fun i =>
          [[⟨i, true⟩, ⟨(k + 2) + i, true⟩, ⟨2 * (k + 2) + i, false⟩],
           [⟨i, false⟩, ⟨(k + 2) + i, false⟩, ⟨2 * (k + 2) + i, false⟩]]) ++
        [[⟨2 * (k + 2), true⟩, ⟨3 * (k + 2), true⟩]] ++
        ((List.range k).map fun j =>
          [⟨3 * (k + 2) + j, false⟩, ⟨2 * (k + 2) + (j + 1), true⟩,
           ⟨3 * (k + 2) + (j + 1), true⟩]) ++
        [[⟨3 * (k + 2) + k, false⟩, ⟨2 * (k + 2) + (k + 1), true⟩]]
  wf_prefix := by
    simp only [List.map_append, List.map_map]
    change ((List.range n).map id ++ (List.range n).map (n + ·) ++
      (List.range n).map (2 * n + ·) ++ (List.range n).map (3 * n + ·)).Nodup
    rw [List.map_id, range_add_map n n, show n + n = 2 * n from by omega,
      range_add_map (2 * n) n, show 2 * n + n = 3 * n from by omega,
      range_add_map (3 * n) n, show 3 * n + n = 4 * n from by omega]
    exact List.nodup_range
  wf_matrix := by
    intro c hc l hl
    have hmem : l.var < 4 * n := by
      rcases n with _ | _ | k
      · rcases List.mem_singleton.mp hc with rfl; cases hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;>
          { simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega }
      · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map] at hc
        rcases hc with ((⟨i, hi, hi_c⟩ | rfl) | ⟨j, hj, rfl⟩) | rfl
        · rcases hi_c with rfl | rfl <;>
            { simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega }
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> dsimp only <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> dsimp only <;> omega
    have hp : (List.map (fun x => (Quant.exist, x)) (List.range n) ++
        List.map (fun i => (Quant.univ, n + i)) (List.range n) ++
        List.map (fun i => (Quant.exist, 2 * n + i)) (List.range n) ++
        List.map (fun i => (Quant.exist, 3 * n + i)) (List.range n)).map Prod.snd = List.range (4 * n) := by
      simp only [List.map_append, List.map_map, Function.comp_def]
      rw [show List.map (fun x : Nat => x) (List.range n) = List.range n from by simp,
        range_add_map n n, show n + n = 2 * n from by omega,
        range_add_map (2 * n) n, show 2 * n + n = 3 * n from by omega,
        range_add_map (3 * n) n, show 3 * n + n = 4 * n from by omega]
    change l.var ∈ List.map Prod.snd _; rw [hp, List.mem_range]; exact hmem

private theorem eqPrimePrefix_vars (n : Nat) :
    prefixVars (eqPrimeQBF n).qprefix = List.range (4 * n) := by
  dsimp only [eqPrimeQBF, prefixVars]
  simp only [List.map_append, List.map_map]
  change (List.range n).map id ++ (List.range n).map (n + ·) ++
    (List.range n).map (2 * n + ·) ++ (List.range n).map (3 * n + ·) = List.range (4 * n)
  rw [List.map_id, range_add_map n n, show n + n = 2 * n from by omega,
    range_add_map (2 * n) n, show 2 * n + n = 3 * n from by omega,
    range_add_map (3 * n) n, show 3 * n + n = 4 * n from by omega]

private theorem eqPrime_levelOf (n : Nat) {v : Nat} (hv : v < 4 * n) :
    levelOf (eqPrimeQBF n).qprefix v = v :=
  levelOf_of_prefixVars_range (eqPrimePrefix_vars n) hv

/-- Canonical `Sigma3Split` of `eqPrimeQBF n`. -/
def eqPrimeSplit (n : Nat) : Sigma3Split (eqPrimeQBF n) where
  varsX := List.range n
  varsU := (List.range n).map (n + ·)
  varsT := (List.range n).map (2 * n + ·) ++ (List.range n).map (3 * n + ·)
  qprefix_eq := by
    simp [eqPrimeQBF, Function.comp_def]

private theorem eqPrime_eval_witness_matrix (n : Nat) (e u A : QAssign)
    (hX : ∀ i < n, A i = e i)
    (hU : ∀ i < n, A (n + i) = u i)
    (hT : ∀ i < n, A (2 * n + i) = !(u i == e i))
    (hE : ∀ j < n, A (3 * n + j) = (List.range n).any fun i => decide (j < i) && (u i != e i))
    {i₀ : Nat} (hi₀ : i₀ < n) (hne : u i₀ ≠ e i₀) :
    evalMatrix (eqPrimeQBF n).matrix A = true := by
  have hany_iff : ∀ j : Nat,
      ((List.range n).any fun i => decide (j < i) && (u i != e i)) = true ↔
      (∃ i, j < i ∧ i < n ∧ u i ≠ e i) := by
    intro j
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨fun ⟨i, hi, hlt, hf⟩ => ⟨i, hlt, hi, hf⟩, fun ⟨i, hlt, hi, hf⟩ => ⟨i, hi, hlt, hf⟩⟩
  rcases n with _ | _ | k
  · omega
  · have hi0 : i₀ = 0 := by omega
    subst hi0
    have hu1 : A 1 = u 0 := by simpa using hU 0 (by omega)
    have ht2 : A 2 = !(u 0 == e 0) := by simpa using hT 0 (by omega)
    dsimp only [eqPrimeQBF]
    simp only [evalMatrix, List.all_cons, List.all_nil, Bool.and_true, QClause.eval, QLit.eval,
      List.any_cons, List.any_nil, Bool.or_false, hX 0 (by omega), hu1, ht2]
    cases hu : u 0 <;> cases he : e 0 <;> simp_all
  · let N := k + 2
    have hp_eval : ∀ i < N,
        QClause.eval [⟨i, true⟩, ⟨N + i, true⟩, ⟨2 * N + i, false⟩] A = true ∧
        QClause.eval [⟨i, false⟩, ⟨N + i, false⟩, ⟨2 * N + i, false⟩] A = true := by
      intro i hi
      simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false]
      rw [hX i hi, hU i hi, hT i hi]
      refine ⟨?_, ?_⟩ <;> cases u i <;> cases e i <;> rfl
    dsimp only [eqPrimeQBF]
    rw [evalMatrix_append, Bool.and_eq_true, evalMatrix_append, Bool.and_eq_true,
      evalMatrix_append, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [evalMatrix_flatMap_eq_true, List.mem_range]
      intro i hi
      simpa [evalMatrix, List.all_cons, List.all_nil, Bool.and_true] using hp_eval i hi
    · simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil, List.any_cons,
        List.any_nil, Bool.or_false, Bool.and_true, Bool.or_eq_true, beq_true]
      rw [show A (2 * N) = !(u 0 == e 0) from hT 0 (by omega),
        show A (3 * N) = (List.range N).any (fun i => decide (0 < i) && (u i != e i)) from hE 0 (by omega)]
      by_cases h0 : i₀ = 0
      · subst h0; left; simp [hne]
      · right; rw [hany_iff 0]; exact ⟨i₀, by omega, hi₀, hne⟩
    · simp only [evalMatrix, List.all_eq_true, List.mem_map, List.mem_range]
      rintro c ⟨j, hj, rfl⟩
      simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq]
      rw [hE j (by omega), hT (j + 1) (by omega), hE (j + 1) (by omega)]
      by_cases h1 : ∃ i, j < i ∧ i < N ∧ u i ≠ e i
      · obtain ⟨i, hi1, hi2, hnei⟩ := h1
        by_cases heq : i = j + 1
        · subst heq; right; left; simp [hnei]
        · right; right; rw [hany_iff (j + 1)]; exact ⟨i, by omega, hi2, hnei⟩
      · left
        cases hb : (List.range N).any (fun i => decide (j < i) && (u i != e i))
        · rfl
        · obtain ⟨i, hlt, hi2, hnei⟩ := (hany_iff j).mp hb
          exact False.elim (h1 ⟨i, hlt, hi2, hnei⟩)
    · simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil, List.any_cons,
        List.any_nil, Bool.or_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq]
      rw [hE k (by omega), hT (k + 1) (by omega)]
      by_cases h1 : ∃ i, k < i ∧ i < N ∧ u i ≠ e i
      · obtain ⟨i, hi1, hi2, hnei⟩ := h1
        have hik : i = k + 1 := by omega
        subst hik; right; simp [hnei]
      · left
        cases hb : (List.range N).any (fun i => decide (k < i) && (u i != e i))
        · rfl
        · obtain ⟨i, hlt, hi2, hnei⟩ := (hany_iff k).mp hb
          exact False.elim (h1 ⟨i, hlt, hi2, hnei⟩)

private theorem eqPrime_sigma3_witness (n : Nat) :
    let sp := eqPrimeSplit n
    let inputs := (wordsOfLen n).map wordToQAssign
    let winU : QAssign → QAssign := fun e u => e (u - n)
    let witT : QAssign → QAssign → QAssign := fun e α v =>
      if v < 3 * n then !(α (v - n) == e (v - 2 * n))
      else
        let j := v - 3 * n
        (List.range n).any fun i => decide (j < i) && (α (n + i) != e i)
    (∀ e ∈ inputs, ∀ α : QAssign, (∃ u ∈ sp.varsU, α u ≠ winU e u) →
      evalMatrix (eqPrimeQBF n).matrix (combineSigma3 sp.varsU sp.varsT e α (witT e α)) = true) ∧
    (∀ i j : Fin inputs.length, i ≠ j →
      ∃ u ∈ sp.varsU, winU (inputs[i.val]'i.isLt) u ≠ winU (inputs[j.val]'j.isLt) u) := by
  intro sp inputs winU witT
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint sp
  refine ⟨fun e _ α ⟨u₀, hu₀_in, hne_u₀⟩ => ?_, fun i j hij_ne => ?_⟩
  · obtain ⟨i₀, hi₀_r, rfl⟩ := List.mem_map.mp hu₀_in
    have hi₀_lt : i₀ < n := List.mem_range.mp hi₀_r
    dsimp only [winU] at hne_u₀
    rw [show n + i₀ - n = i₀ from by omega] at hne_u₀
    refine eqPrime_eval_witness_matrix n e (fun i => α (n + i))
      (combineSigma3 sp.varsU sp.varsT e α (witT e α)) ?_ ?_ ?_ ?_ hi₀_lt hne_u₀
    · intro i hi
      have hx : i ∈ sp.varsX := List.mem_range.mpr hi
      dsimp only [combineSigma3]
      simp [decide_eq_false (hdis_xu i hx), decide_eq_false (hdis_xt i hx)]
    · intro i hi
      have hu : n + i ∈ sp.varsU := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      dsimp only [combineSigma3]; simp [decide_eq_true hu]
    · intro i hi
      have ht : 2 * n + i ∈ sp.varsT :=
        List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      dsimp only [combineSigma3]
      simp [decide_eq_false (fun hu => hdis_ut _ hu ht), decide_eq_true ht, witT,
        show 2 * n + i < 3 * n from by omega, show 2 * n + i - n = n + i from by omega,
        show 2 * n + i - 2 * n = i from by omega]
    · intro j hj
      have ht : 3 * n + j ∈ sp.varsT :=
        List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      dsimp only [combineSigma3]
      simp [decide_eq_false (fun hu => hdis_ut _ hu ht), decide_eq_true ht, witT,
        show ¬(3 * n + j < 3 * n) from by omega, show 3 * n + j - 3 * n = j from by omega]
  · let ws := wordsOfLen n
    have hi_w : i.val < ws.length := by simpa [ws, inputs] using i.isLt
    have hj_w : j.val < ws.length := by simpa [ws, inputs] using j.isLt
    let wi := ws[i.val]'hi_w
    let wj := ws[j.val]'hj_w
    have hwi_mem : wi ∈ wordsOfLen n := List.getElem_mem hi_w
    have hwj_mem : wj ∈ wordsOfLen n := List.getElem_mem hj_w
    have hwi_ne : wi ≠ wj := fun heq => hij_ne (Fin.ext
      ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp heq))
    by_cases hdiff : (List.range n).any (fun k =>
        wordToQAssign wi k != wordToQAssign wj k) = true
    · obtain ⟨k, hk_r, hk_neq⟩ := List.any_eq_true.mp hdiff
      refine ⟨n + k, List.mem_map.mpr ⟨k, hk_r, rfl⟩, ?_⟩
      simp only [inputs, List.getElem_map, winU, show n + k - n = k from by omega]
      intro heq; dsimp only [wi, wj] at hk_neq
      rw [heq, bne_self_eq_false] at hk_neq; cases hk_neq
    · exfalso; apply hwi_ne
      rw [← map_wordToQAssign_full hwi_mem, ← map_wordToQAssign_full hwj_mem]
      refine List.map_congr_left fun k hk => ?_
      cases hb : (wordToQAssign wi k != wordToQAssign wj k)
      · cases h1 : wordToQAssign wi k <;> cases h2 : wordToQAssign wj k <;>
          rw [h1, h2] at hb <;> first | rfl | cases hb
      · exact False.elim (hdiff (List.any_eq_true.mpr ⟨k, hk, hb⟩))

/-- **`eqPrimeQBF n` is false** for every `n : Nat` (witnessed by `u_i = x_i`). -/
theorem eqPrimeQBF_false (n : Nat) : evalPCNF (eqPrimeQBF n) = false := by
  obtain ⟨_, hqX, hqU, _, huniv_in_U⟩ := sigma3_var_props (eqPrimeSplit n)
  let S : UnivStrategy (eqPrimeQBF n) := {
    resp := fun u e => e (u - n)
    respects_prefix := by
      intro u hu a₁ a₂ hag
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp (huniv_in_U u hu)
      have hi_lt := List.mem_range.mp hi_r
      rw [show n + i - n = i from by omega]
      apply hag i (hqX i hi_r)
      rw [eqPrime_levelOf n (by omega), eqPrime_levelOf n (by omega)]
      omega
  }
  refine (evalPCNF_eq_false_iff_exists_strategy (eqPrimeQBF n)).mpr ⟨S, fun e => ?_⟩
  have hA_X : ∀ i < n, S.playAssign e i = e i := fun i hi => by
    have hq := hqX i (List.mem_range.mpr hi)
    dsimp only [UnivStrategy.playAssign]
    rw [hq]; rfl
  have hA_U : ∀ i < n, S.playAssign e (n + i) = e i := fun i hi => by
    have hq := (hqU (n + i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).1
    dsimp only [UnivStrategy.playAssign, S]
    rw [hq]; simp [show n + i - n = i from by omega]
  rcases n with _ | _ | k
  · simp [eqPrimeQBF, evalMatrix, QClause.eval]
  · have hqt0 : quantOf (eqPrimeQBF 1).qprefix 2 = some .exist := by decide
    have hA_t0 : S.playAssign e 2 = e 2 := by
      dsimp only [UnivStrategy.playAssign]; rw [hqt0]; rfl
    have hx := hA_X 0 (by omega); have hu : S.playAssign e 1 = e 0 := hA_U 0 (by omega)
    have hmat1 : (eqPrimeQBF 1).matrix =
        [[⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩],
         [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩], [⟨2, true⟩]] := rfl
    rw [hmat1]
    simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_true, hx, hu, hA_t0]
    cases e 0 <;> cases e 2 <;> decide
  · let N := k + 2
    have hpair_f : ∀ i < N, S.playAssign e (2 * N + i) = true →
        evalMatrix (eqPrimeQBF N).matrix (S.playAssign e) = false := by
      intro i hi hAt
      rw [evalMatrix_eq_false_iff]
      have hm1 : [⟨i, true⟩, ⟨N + i, true⟩, ⟨2 * N + i, false⟩] ∈ (eqPrimeQBF N).matrix := by
        dsimp only [eqPrimeQBF]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩)))
      have hm2 : [⟨i, false⟩, ⟨N + i, false⟩, ⟨2 * N + i, false⟩] ∈ (eqPrimeQBF N).matrix := by
        dsimp only [eqPrimeQBF]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
            List.mem_cons_of_mem _ List.mem_cons_self⟩)))
      have hx_eq := hA_X i hi; have hu_eq : S.playAssign e (N + i) = e i := hA_U i hi
      cases hx : e i
      · refine ⟨_, hm1, ?_⟩; simp [QClause.eval, QLit.eval, hx_eq, hu_eq, hx, hAt]
      · refine ⟨_, hm2, ?_⟩; simp [QClause.eval, QLit.eval, hx_eq, hu_eq, hx, hAt]
    cases hm_ev : evalMatrix (eqPrimeQBF N).matrix (S.playAssign e)
    · rfl
    · exfalso
      have hnt : ∀ i < N, S.playAssign e (2 * N + i) = false := by
        intro i hi
        cases hti : S.playAssign e (2 * N + i)
        · rfl
        · have hf := hpair_f i hi hti; rw [hm_ev] at hf; cases hf
      have hev := (evalMatrix_eq_true_iff (eqPrimeQBF N).matrix (S.playAssign e)).mp hm_ev
      have hhead : QClause.eval [⟨2 * N, true⟩, ⟨3 * N, true⟩] (S.playAssign e) = true := by
        apply hev; dsimp only [eqPrimeQBF]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_singleton.mpr rfl)))
      have he0 : S.playAssign e (3 * N) = true := by
        simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq] at hhead
        rcases hhead with ht0 | he0
        · rw [show S.playAssign e (2 * N) = false from hnt 0 (by omega)] at ht0; cases ht0
        · exact he0
      have hchain : ∀ j ≤ k, S.playAssign e (3 * N + j) = true := by
        intro j
        induction j with
        | zero => intro _; simpa using he0
        | succ j ih =>
            intro hj
            have hjp : S.playAssign e (3 * N + j) = true := ih (by omega)
            have hmem_link : [⟨3 * N + j, false⟩, ⟨2 * N + (j + 1), true⟩,
                ⟨3 * N + (j + 1), true⟩] ∈ (eqPrimeQBF N).matrix := by
              dsimp only [eqPrimeQBF]
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))
            have hlink := hev _ hmem_link
            simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
              Bool.or_eq_true, beq_iff_eq] at hlink
            rcases hlink with hbad | hbad | hok
            · rw [hjp] at hbad; cases hbad
            · rw [hnt (j + 1) (by omega)] at hbad; cases hbad
            · exact hok
      have hek : S.playAssign e (3 * N + k) = true := hchain k (Nat.le_refl k)
      have htail_mem : [⟨3 * N + k, false⟩, ⟨2 * N + (k + 1), true⟩] ∈ (eqPrimeQBF N).matrix := by
        dsimp only [eqPrimeQBF]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have htail := hev _ htail_mem
      simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq] at htail
      rcases htail with h1 | h2
      · rw [hek] at h1; cases h1
      · rw [hnt (k + 1) (by omega)] at h2; cases h2

/-- **Lemma 5 (`eqPrimeQBF_unique_winning_strategy`, Mengel–Slivovsky *SAT* 2021):**
Every winning universal countermodel strategy `S` for `eqPrimeQBF n` is uniquely forced to copy
every outer existential input bit: `S.resp (n + i) e = e i` for all `i < n` and `e : QAssign`. -/
theorem eqPrimeQBF_unique_winning_strategy (n : Nat) (S : UnivStrategy (eqPrimeQBF n))
    (hS : S.falsifies) (e : QAssign) {i : Nat} (hi : i < n) :
    S.resp (n + i) e = e i := by
  by_contra hne
  obtain ⟨_, hqX, hqU, hqT, _⟩ := sigma3_var_props (eqPrimeSplit n)
  let witT : QAssign := fun v =>
    if v < 3 * n then !(S.resp (v - n) e == e (v - 2 * n))
    else
      let j := v - 3 * n
      (List.range n).any fun k => decide (j < k) && (S.resp (n + k) e != e k)
  let e' : QAssign := fun v =>
    if v < n then e v else if 2 * n ≤ v then witT v else false
  have hag_u : ∀ k < n, S.resp (n + k) e' = S.resp (n + k) e := by
    intro k hk
    have hu_in : n + k ∈ (eqPrimeSplit n).varsU :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    refine S.respects_prefix (n + k) (hqU (n + k) hu_in).1 e' e fun x hqx hlt => ?_
    have hx_lt : x < 4 * n :=
      List.mem_range.mp ((eqPrimePrefix_vars n) ▸ mem_vars_of_quantOf_eq_some hqx)
    rw [eqPrime_levelOf n (v := n + k) (by omega), eqPrime_levelOf n (v := x) hx_lt] at hlt
    have hx_n : x < n := by
      by_contra hge
      have hqu := (hqU x (List.mem_map.mpr ⟨x - n, List.mem_range.mpr (by omega), by omega⟩)).1
      rw [hqu] at hqx; cases hqx
    dsimp only [e']; simp only [hx_n, ↓reduceIte]
  have hmat : evalMatrix (eqPrimeQBF n).matrix (S.playAssign e') = true := by
    refine eqPrime_eval_witness_matrix n e (fun k => S.resp (n + k) e) (S.playAssign e')
      ?_ ?_ ?_ ?_ hi hne
    · intro k hk
      have hqk := hqX k (List.mem_range.mpr hk)
      dsimp only [UnivStrategy.playAssign]; rw [hqk]; simp [e', hk]
    · intro k hk
      have hu_in : n + k ∈ (eqPrimeSplit n).varsU :=
        List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
      dsimp only [UnivStrategy.playAssign]; rw [(hqU (n + k) hu_in).1]; exact hag_u k hk
    · intro k hk
      have ht_in : 2 * n + k ∈ (eqPrimeSplit n).varsT :=
        List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      dsimp only [UnivStrategy.playAssign]; rw [hqT (2 * n + k) ht_in]
      simp [e', witT, show ¬(2 * n + k < n) from by omega, show 2 * n ≤ 2 * n + k from by omega,
        show 2 * n + k < 3 * n from by omega, show 2 * n + k - n = n + k from by omega,
        show 2 * n + k - 2 * n = k from by omega]
    · intro j hj
      have ht_in : 3 * n + j ∈ (eqPrimeSplit n).varsT :=
        List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      dsimp only [UnivStrategy.playAssign]; rw [hqT (3 * n + j) ht_in]
      simp [e', witT, show ¬(3 * n + j < n) from by omega, show 2 * n ≤ 3 * n + j from by omega,
        show ¬(3 * n + j < 3 * n) from by omega]
  have hf := hS e'
  change evalMatrix (eqPrimeQBF n).matrix (S.playAssign e') = false at hf
  rw [hmat] at hf; cases hf

/-- **Exact Semantic Cost & Total Semantic Cost of `eqPrimeQBF n` (`2 ^ n`):**
For every `n : Nat` (`1 ≤ n` for `qbfCost`), `qbfCost (eqPrimeQBF n) = 2 ^ n` and
`qbfTotalCost (eqPrimeQBF n) = 2 ^ n`. -/
theorem eqPrimeQBF_qbfCost_eq_two_pow {n : Nat} (hn : 1 ≤ n) :
    qbfCost (eqPrimeQBF n) = 2 ^ n ∧ qbfTotalCost (eqPrimeQBF n) = 2 ^ n := by
  have hU_ne : (eqPrimeSplit n).varsU ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [eqPrimeSplit] at hlen; omega
  have hub : univBlocks (eqPrimeQBF n).qprefix = [(eqPrimeSplit n).varsU] :=
    univBlocks_sigma3 (eqPrimeSplit n) hU_ne
  have huv : univVars (eqPrimeQBF n).qprefix = (eqPrimeSplit n).varsU := by
    dsimp only [univVars, eqPrimeQBF, eqPrimeSplit]
    simp only [List.filter_append, List.map_append]
    have hfx : ((List.range n).map (Quant.exist, ·)).filter (fun p => p.1 == Quant.univ) = [] := by
      simp [List.filter_eq_nil_iff]
    have hfu : ((List.range n).map (fun i => (Quant.univ, n + i))).filter
        (fun p => p.1 == Quant.univ) = (List.range n).map (fun i => (Quant.univ, n + i)) := by
      simp [List.filter_eq_self]
    have hft1 : ((List.range n).map (fun i => (Quant.exist, 2 * n + i))).filter
        (fun p => p.1 == Quant.univ) = [] := by
      simp [List.filter_eq_nil_iff]
    have hft2 : ((List.range n).map (fun i => (Quant.exist, 3 * n + i))).filter
        (fun p => p.1 == Quant.univ) = [] := by
      simp [List.filter_eq_nil_iff]
    rw [hfx, hfu, hft1, hft2]
    simp [Function.comp_def]
  have hle_c : qbfCost (eqPrimeQBF n) ≤ 2 ^ n := by
    simpa [eqPrimeSplit] using qbfCost_le_two_pow_of_single_block hub
  have hle_t : qbfTotalCost (eqPrimeQBF n) ≤ 2 ^ n := by
    have h := qbfTotalCost_le_two_pow_univVars (eqPrimeQBF n)
    simpa only [huv, eqPrimeSplit, List.length_map, List.length_range] using h
  let inputs := (wordsOfLen n).map wordToQAssign
  have hge_c : 2 ^ n ≤ qbfCost (eqPrimeQBF n) := by
    have h := (qbfCost_mono_of_unique_response (eqPrimeQBF_false n) (hub ▸ List.mem_cons_self)
      inputs (fun e => (List.range n).map e)
      (fun S hS e _ => by
        simp only [strategyBlockResponse, eqPrimeSplit, List.map_map, Function.comp_def]
        exact List.map_congr_left fun i hi =>
          eqPrimeQBF_unique_winning_strategy n S hS e (List.mem_range.mp hi))
      (fun i j hij heq => by
        obtain ⟨u, hu, hdiff⟩ := (eqPrime_sigma3_witness n).2 i j hij
        obtain ⟨k, hk_r, rfl⟩ := List.mem_map.mp hu
        have hk := List.mem_range.mp hk_r
        have heq_k : inputs[i.val] k = inputs[j.val] k := by
          have := congrArg (fun xs => xs[k]?) heq
          simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some] at this
          exact Option.some.inj this
        exact hdiff (by simpa only [inputs, show n + k - n = k from by omega] using heq_k))).2
    simpa [inputs, wordsOfLen_length] using h
  have hge_t : 2 ^ n ≤ qbfTotalCost (eqPrimeQBF n) :=
    Nat.le_trans hge_c (qbfCost_le_qbfTotalCost (eqPrimeQBF n))
  exact ⟨Nat.le_antisymm hle_c hge_c, Nat.le_antisymm hle_t hge_t⟩

/-- **Exponential Lower Bounds for `Q-Res`, `QU-Res`, `∀Exp+Res`, and `Tree-∀Exp+Res` on `EQ'_n`:**
Every refutation of `eqPrimeQBF n` in any of these four calculi requires size at least `2 ^ n`. -/
theorem eqPrimeQBF_exp_lb_all_qres_and_exp (n : Nat) :
    (∀ P : QResProof (eqPrimeQBF n), 2 ^ n ≤ P.size) ∧
    (∀ P : QUResProof (eqPrimeQBF n), 2 ^ n ≤ P.size) ∧
    (∀ P : ForallExpResProof (eqPrimeQBF n), 2 ^ n ≤ P.size) ∧
    (∀ P : TreeForallExpResProof (eqPrimeQBF n), 2 ^ n ≤ P.size) := by
  rcases n with _ | k
  · refine ⟨fun P => P.one_le_size, fun P => P.one_le_size, fun P => P.one_le_size,
      fun P => by rw [← treeForallExpRes_embeds_in_forallExpRes P]; exact P.toForallExpRes.one_le_size⟩
  · have hn : 1 ≤ k + 1 := by omega
    obtain ⟨hc, ht⟩ := eqPrimeQBF_qbfCost_eq_two_pow hn
    refine ⟨fun P => ?_, fun P => ?_, fun P => ?_, fun P => ?_⟩
    · have h := qRes_size_ge_qbfCost P; omega
    · have h := quRes_size_ge_qbfCost P; omega
    · have h := forallExpRes_size_ge_qbfTotalCost P; omega
    · have h := treeForallExpRes_size_ge_qbfCost P; omega


/-! ### `Proposition 4` (`irCalc_eqPrimeQBF_exp_lower_bound`) -/

private theorem eqPrime_qprops (n : Nat) :
    (∀ i < n, quantOf (eqPrimeQBF n).qprefix i = some .exist) ∧
    (∀ i < n, quantOf (eqPrimeQBF n).qprefix (n + i) = some .univ) ∧
    (∀ v, 2 * n ≤ v → v < 4 * n → quantOf (eqPrimeQBF n).qprefix v = some .exist) := by
  obtain ⟨_, hqX, hqU, hqT, _⟩ := sigma3_var_props (eqPrimeSplit n)
  refine ⟨fun i hi => hqX i (List.mem_range.mpr hi),
    fun i hi => (hqU (n + i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).1,
    fun v hv1 hv2 => hqT v ?_⟩
  by_cases hv3 : v < 3 * n
  · exact List.mem_append_left _
      (List.mem_map.mpr ⟨v - 2 * n, List.mem_range.mpr (by omega), by omega⟩)
  · exact List.mem_append_right _
      (List.mem_map.mpr ⟨v - 3 * n, List.mem_range.mpr (by omega), by omega⟩)

private theorem filterMap_congr_mem {α β : Type} :
    ∀ (l : List α) {f g : α → Option β}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _, _, _ => rfl
  | a :: as, f, g, h => by
      simp only [List.filterMap_cons, h a List.mem_cons_self]
      rw [filterMap_congr_mem as (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem filterMap_eq_nil_of {α β : Type} :
    ∀ (l : List α) {f : α → Option β}, (∀ a ∈ l, f a = none) → l.filterMap f = []
  | [], _, _ => rfl
  | a :: as, f, h => by
      simp only [List.filterMap_cons, h a List.mem_cons_self]
      exact filterMap_eq_nil_of as (fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem eqPrime_canonAnnot_eq (n v : Nat) (hv : v < 4 * n) (τ : List (Nat × Bool)) :
    canonAnnot (eqPrimeQBF n).qprefix v τ =
      (List.range n).filterMap (fun i =>
        if n + i < v then (irLookup τ (n + i)).map (n + i, ·) else none) := by
  dsimp only [canonAnnot, eqPrimeQBF, embedExistentialPrefix]
  simp only [List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hex_nil : ∀ (P : Prefix) (f : Nat → Nat),
      (List.range n).filterMap (fun i =>
        if Quant.exist == Quant.univ && decide (levelOf P (f i) < levelOf P v)
        then (irLookup τ (f i)).map (f i, ·) else none) = [] := fun _ f =>
    filterMap_eq_nil_of (List.range n) fun _ _ => by
      rw [show (Quant.exist == Quant.univ) = false from rfl, Bool.false_and]; rfl
  simp only [hex_nil, List.nil_append, List.append_nil]
  refine filterMap_congr_mem (List.range n) fun i hi => ?_
  have hi_lt := List.mem_range.mp hi
  change (if Quant.univ == Quant.univ && decide (levelOf (eqPrimeQBF n).qprefix (n + i) <
      levelOf (eqPrimeQBF n).qprefix v) then (irLookup τ (n + i)).map (n + i, ·) else none) = _
  rw [eqPrime_levelOf n (by omega), eqPrime_levelOf n hv]
  by_cases hlt : n + i < v <;> simp [hlt]

private theorem eqPrime_canonAnnot_eq_of_high {n v₁ v₂ : Nat}
    (hv1_lo : 2 * n ≤ v₁) (hv1_hi : v₁ < 4 * n)
    (hv2_lo : 2 * n ≤ v₂) (hv2_hi : v₂ < 4 * n) (τ : List (Nat × Bool)) :
    canonAnnot (eqPrimeQBF n).qprefix v₁ τ = canonAnnot (eqPrimeQBF n).qprefix v₂ τ := by
  rw [eqPrime_canonAnnot_eq n v₁ hv1_hi τ, eqPrime_canonAnnot_eq n v₂ hv2_hi τ]
  refine filterMap_congr_mem (List.range n) fun i hi => ?_
  have hi_lt := List.mem_range.mp hi
  simp [show n + i < v₁ from by omega, show n + i < v₂ from by omega]

private theorem eqPrime_canonAnnot_nil (P : Prefix) (v : Nat) : canonAnnot P v [] = [] := by
  dsimp only [canonAnnot]; induction P <;> simp [irLookup, *]

private theorem eqPrime_irLookup_append (τ₁ τ₂ : List (Nat × Bool)) (u : Nat) :
    irLookup (τ₁ ++ τ₂) u =
      match irLookup τ₁ u with
      | some b => some b
      | none => irLookup τ₂ u := by
  induction τ₁ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨v, b⟩
      dsimp only [irLookup]; rw [List.cons_append, List.find?_cons, List.find?_cons]
      by_cases hvu : v = u
      · subst hvu; simp
      · simp only [beq_false_of_ne hvu]; exact ih

private theorem irLookup_range_filterMap {n r : Nat} (p : Nat → Bool) (f : Nat → Option Bool) :
    ∀ xs : List Nat, xs.Nodup →
      irLookup (xs.filterMap fun i => if p i then (f i).map (n + i, ·) else none) (n + r) =
        if r ∈ xs ∧ p r = true then f r else none
  | [], _ => by simp [irLookup]
  | a :: as, hnd => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      have ih := irLookup_range_filterMap (n := n) (r := r) p f as has
      dsimp only [List.filterMap_cons]
      by_cases har : a = r
      · subst har; simp only [List.mem_cons, true_or, true_and]
        cases p a
        · simp [ih, ha]
        · cases f a with | none => simp [ih, ha] | some b => simp [irLookup]
      · have hne_mem : r ∈ a :: as ↔ r ∈ as := by simp [Ne.symm har]
        cases p a
        · simp [ih, hne_mem]
        · cases f a with
          | none => simp [ih, hne_mem]
          | some b =>
              have hne_u : (n + a == n + r) = false := beq_false_of_ne (by omega)
              change irLookup ((n + a, b) :: as.filterMap _) (n + r) = _
              dsimp only [irLookup]; rw [List.find?_cons, hne_u]; dsimp only
              exact ih.trans (if_congr (by simp [hne_mem]) rfl rfl)

private theorem eqPrime_irLookup_canonAnnot {n v r : Nat} (hv : v < 4 * n) (hr : r < n)
    (τ : List (Nat × Bool)) :
    irLookup (canonAnnot (eqPrimeQBF n).qprefix v τ) (n + r) =
      if n + r < v then irLookup τ (n + r) else none := by
  rw [eqPrime_canonAnnot_eq n v hv τ]
  have h := irLookup_range_filterMap (n := n) (r := r) (fun i => decide (n + i < v))
    (fun i => irLookup τ (n + i)) (List.range n) List.nodup_range
  simpa [List.mem_range.mpr hr] using h

private theorem eqPrime_irStepsValid_indexed {Φ : PCNF} {steps : List IRStep} :
    ∀ {prev : List IRClause},
      (∀ c ∈ prev, irClauseWF Φ.qprefix c = true) →
      irStepsValid Φ prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        let allPrev := prev ++ (steps.take k).map IRStep.clause
        (steps[k]'hk).isValid Φ allPrev = true ∧
        irClauseWF Φ.qprefix (steps[k]'hk).clause = true := by
  induction steps with
  | nil => intro _ _ _ _ hk; exact False.elim (Nat.not_lt_zero _ hk)
  | cons s ss ih =>
      intro prev hwf hv k hk
      simp only [irStepsValid, Bool.and_eq_true] at hv
      have hs_wf : irClauseWF Φ.qprefix s.clause = true := by
        cases s with
        | axiomClause raw c =>
            dsimp only [IRStep.isValid, IRStep.clause] at hv ⊢
            rcases huf : univLitsFalsifying Φ.qprefix raw with _ | ξ
            · simp [huf] at hv
            · simp only [huf] at hv
              exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv.1).1).2
        | inst idx ξ c =>
            dsimp only [IRStep.isValid, IRStep.clause] at hv ⊢
            rcases hget : prev[idx]? with _ | c₀
            · simp [hget] at hv
            · simp only [hget] at hv
              exact (Bool.and_eq_true_iff.mp hv.1).1
        | resolve v τ iL iR c =>
            dsimp only [IRStep.isValid, IRStep.clause] at hv ⊢
            exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv.1).1).2
      cases k with
      | zero =>
          simp only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero]
          exact ⟨hv.1, hs_wf⟩
      | succ k' =>
          have hwf' : ∀ c ∈ prev ++ [s.clause], irClauseWF Φ.qprefix c = true := by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hwf c h1
            · obtain rfl := List.mem_singleton.mp h2; exact hs_wf
          have hrec := ih hwf' hv.2 k' (Nat.lt_of_succ_lt_succ hk)
          simpa only [List.take_succ_cons, List.map_cons, List.append_assoc,
            List.singleton_append, List.getElem_cons_succ] using hrec

private theorem eqPrime_irClauseEq_mem_iff {c₁ c₂ : IRClause}
    (heq : irClauseEq c₁ c₂ = true) (l : IRLit) : l ∈ c₁ ↔ l ∈ c₂ := by
  dsimp only [irClauseEq] at heq
  obtain ⟨h12, h21⟩ := Bool.and_eq_true_iff.mp heq
  exact ⟨fun hm => of_decide_eq_true ((List.all_eq_true.mp h12) l hm),
    fun hm => of_decide_eq_true ((List.all_eq_true.mp h21) l hm)⟩

private theorem eqPrime_irLit_var_lt {n : Nat} {c : IRClause}
    (hwf : irClauseWF (eqPrimeQBF n).qprefix c = true) {l : IRLit} (hl : l ∈ c) :
    l.var < 4 * n ∧ isExistVar (eqPrimeQBF n).qprefix l.var = true := by
  have hwl := (List.all_eq_true.mp hwf) l hl
  obtain ⟨hex, _⟩ := Bool.and_eq_true_iff.mp hwl
  have hqx : quantOf (eqPrimeQBF n).qprefix l.var = some .exist := by
    simp only [isExistVar, beq_iff_eq] at hex; exact hex
  have hm := mem_vars_of_quantOf_eq_some hqx
  rw [eqPrimePrefix_vars n, List.mem_range] at hm
  exact ⟨hm, hex⟩

private def eqPrimeIRAgrees (n : Nat) (α : QAssign) (τ : List (Nat × Bool)) : Prop :=
  ∀ r < n, ∀ b, irLookup τ (n + r) = some b → α r = b

private def eqPrimeIRFullAnnot (n : Nat) (x : QAssign) (τ : List (Nat × Bool)) : Prop :=
  ∀ r < n, irLookup τ (n + r) = some (x r)

private def eqPrimeEvalWx (n : Nat) (x α : QAssign) (l : IRLit) : Bool :=
  if l.var < n then l.sign == x l.var
  else if l.var < 2 * n then false
  else if l.var < 3 * n then l.sign == decide (α (l.var - 2 * n) ≠ x (l.var - 2 * n))
  else l.sign == (List.range n).any fun r => decide (l.var - 3 * n < r) && (α r != x r)

private theorem eqPrimeEvalWx_neg_ne {n : Nat} {x α : QAssign} {v : Nat} {τ : List (Nat × Bool)} :
    ¬(eqPrimeEvalWx n x α ⟨v, true, τ⟩ = true ∧ eqPrimeEvalWx n x α ⟨v, false, τ⟩ = true) := by
  dsimp only [eqPrimeEvalWx]; split_ifs <;> simp_all

private theorem eqPrimeEvalWx_opp_not_both {n : Nat} {x α : QAssign} {v : Nat} {b : Bool}
    {τ : List (Nat × Bool)}
    (h1 : eqPrimeEvalWx n x α ⟨v, b, τ⟩ = true)
    (h2 : eqPrimeEvalWx n x α ⟨v, !b, τ⟩ = true) : False := by
  cases b
  · exact eqPrimeEvalWx_neg_ne ⟨h2, h1⟩
  · exact eqPrimeEvalWx_neg_ne ⟨h1, h2⟩

private theorem eqPrimeEvalWx_j_eq {n j : Nat} {x α : QAssign} (hj : j < n) (s : Bool) :
    eqPrimeEvalWx n x α ⟨2 * n + j, s, []⟩ = (s == decide (α j ≠ x j)) := by
  dsimp only [eqPrimeEvalWx]
  simp [show ¬(2 * n + j < n) from by omega, show ¬(2 * n + j < 2 * n) from by omega,
    show 2 * n + j < 3 * n from by omega, show 2 * n + j - 2 * n = j from by omega]

open Classical in
private theorem eqPrimeEvalWx_e_iff {n j : Nat} {x α : QAssign} (s : Bool) :
    eqPrimeEvalWx n x α ⟨3 * n + j, s, []⟩ = true ↔
      s = decide (∃ r, j < r ∧ r < n ∧ α r ≠ x r) := by
  dsimp only [eqPrimeEvalWx]
  have hiff : ((List.range n).any fun r => decide (3 * n + j - 3 * n < r) && (α r != x r)) =
      decide (∃ r, j < r ∧ r < n ∧ α r ≠ x r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      show 3 * n + j - 3 * n = j from by omega]
    exact ⟨fun ⟨r, h1, h2, h3⟩ => ⟨r, h2, h1, h3⟩, fun ⟨r, h1, h2, h3⟩ => ⟨r, h2, h1, h3⟩⟩
  simp only [show ¬(3 * n + j < n) from by omega, show ¬(3 * n + j < 2 * n) from by omega,
    show ¬(3 * n + j < 3 * n) from by omega, ↓reduceIte, hiff, beq_iff_eq]

private def eqPrimeAllExtTrue (n : Nat) (x : QAssign) (l : IRLit) : Prop :=
  (l.var < n ∨ (2 * n ≤ l.var ∧ l.var < 4 * n)) ∧
  ∀ α : QAssign, (∃ r < n, α r ≠ x r) → eqPrimeIRAgrees n α l.annot →
    eqPrimeEvalWx n x α l = true

private def eqPrimeInv (n : Nat) (x : QAssign) (C : IRClause) : Prop :=
  (∃ l ∈ C, eqPrimeAllExtTrue n x l) ∨
  (∃ l ∈ C, 2 * n ≤ l.var ∧ eqPrimeIRFullAnnot n x l.annot) ∨
  (∃ τStar, ¬eqPrimeIRFullAnnot n x τStar ∧
    ∀ α : QAssign, (∃ r < n, α r ≠ x r) → eqPrimeIRAgrees n α τStar →
      ∃ l ∈ C, 2 * n ≤ l.var ∧ l.annot = τStar ∧ eqPrimeEvalWx n x α l = true)

private theorem eqPrime_exists_diff_agree {n : Nat} {x : QAssign} {τ : List (Nat × Bool)}
    (_hn : 1 ≤ n) (hnf : ¬eqPrimeIRFullAnnot n x τ) :
    ∃ α : QAssign, (∃ r < n, α r ≠ x r) ∧ eqPrimeIRAgrees n α τ := by
  let α : QAssign := fun r => (irLookup τ (n + r)).getD (!(x r))
  refine ⟨α, ?_, fun r _ b hb => by simp [α, hb]⟩
  by_cases hex : ∃ r < n, irLookup τ (n + r) = some (!(x r))
  · obtain ⟨r, hr, hbr⟩ := hex
    exact ⟨r, hr, by simp [α, hbr]⟩
  · have hno : ∃ r < n, irLookup τ (n + r) = none := by
      by_contra hnone
      apply hnf; intro r hr
      cases hlkp : irLookup τ (n + r) with
      | none => exact False.elim (hnone ⟨r, hr, hlkp⟩)
      | some b =>
          cases hb : (b == x r)
          · have hneq : b = !(x r) := by revert hb; cases b <;> cases x r <;> decide
            subst hneq; exact False.elim (hex ⟨r, hr, hlkp⟩)
          · rw [beq_iff_eq.mp hb]
    obtain ⟨r, hr, hnr⟩ := hno
    exact ⟨r, hr, by simp [α, hnr]⟩

private theorem eqPrime_axLit_mem {N : Nat} {c : IRClause} {raw : QClause} {ξ : List (Nat × Bool)}
    (heq : irClauseEq c (irAxiomClause (eqPrimeQBF N).qprefix raw ξ) = true)
    {l : QLit} (hl : l ∈ raw) (hex : l.var < N ∨ (2 * N ≤ l.var ∧ l.var < 4 * N)) :
    (⟨l.var, l.sign, canonAnnot (eqPrimeQBF N).qprefix l.var ξ⟩ : IRLit) ∈ c := by
  refine (eqPrime_irClauseEq_mem_iff heq _).mpr
    (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, rfl⟩)
  rcases hex with h1 | ⟨h2, h3⟩
  · simp [isExistVar, (eqPrime_qprops N).1 l.var h1]
  · simp [isExistVar, (eqPrime_qprops N).2.2 l.var h2 h3]

private theorem eqPrime_univFalsifying_exist_only {P : Prefix} :
    ∀ raw : QClause, (∀ l ∈ raw, isUnivVar P l.var = false) →
      univLitsFalsifying P raw = some []
  | [], _ => rfl
  | l :: ls, h => by
      have ih := eqPrime_univFalsifying_exist_only ls (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp [univLitsFalsifying, h l List.mem_cons_self, ih]

private theorem eqPrimeInv_pair_axiom {N i : Nat} (hi : i < N) (pos : Bool) (x : QAssign)
    (ξ : List (Nat × Bool)) {c : IRClause}
    (huf : univLitsFalsifying (eqPrimeQBF N).qprefix
      [⟨i, pos⟩, ⟨N + i, pos⟩, ⟨2 * N + i, false⟩] = some ξ)
    (heq : irClauseEq c (irAxiomClause (eqPrimeQBF N).qprefix
      [⟨i, pos⟩, ⟨N + i, pos⟩, ⟨2 * N + i, false⟩] ξ) = true) :
    eqPrimeInv N x c := by
  obtain ⟨hqX, hqU, hqT⟩ := eqPrime_qprops N
  have h1 := hqX i hi; have h2 := hqU i hi; have h3 := hqT (2 * N + i) (by omega) (by omega)
  have hξ : ξ = [(N + i, !pos)] := by
    simp only [univLitsFalsifying, isUnivVar, h1, h2, h3] at huf
    simpa [irLookup] using huf.symm
  subst hξ
  have hcan0 : canonAnnot (eqPrimeQBF N).qprefix i [(N + i, !pos)] = [] := by
    rw [eqPrime_canonAnnot_eq N i (by omega)]
    exact filterMap_eq_nil_of _ (fun j _ => by simp [show ¬(N + j < i) from by omega])
  have hin0 : (⟨i, pos, []⟩ : IRLit) ∈ c := by
    simpa [hcan0] using eqPrime_axLit_mem heq List.mem_cons_self (Or.inl hi)
  have hin2 : ⟨2 * N + i, false,
      canonAnnot (eqPrimeQBF N).qprefix (2 * N + i) [(N + i, !pos)]⟩ ∈ c :=
    eqPrime_axLit_mem heq (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)
  by_cases hxi : x i = pos
  · exact Or.inl ⟨_, hin0, Or.inl hi, fun α _ _ => by simp [eqPrimeEvalWx, hi, hxi]⟩
  · refine Or.inl ⟨_, hin2, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩, fun α _ hag => ?_⟩
    have hαi : α i = !pos := by
      apply hag i hi (!pos)
      rw [eqPrime_irLookup_canonAnnot (n := N) (by omega) hi]
      simp [show N + i < 2 * N + i from by omega, irLookup]
    have hx_eq : x i = !pos := by cases hx : x i <;> cases pos <;> simp_all
    dsimp only [eqPrimeEvalWx]
    simp [show ¬(2 * N + i < N) from by omega, show ¬(2 * N + i < 2 * N) from by omega,
      show 2 * N + i < 3 * N from by omega, show 2 * N + i - 2 * N = i from by omega,
      hαi, hx_eq]

private theorem eqPrime_nil_ax_witness {N : Nat} (hn : 1 ≤ N) {raw : QClause}
    {ξ : List (Nat × Bool)} {c : IRClause} (x : QAssign)
    (hvars : ∀ l ∈ raw, 2 * N ≤ l.var ∧ l.var < 4 * N)
    (huf : univLitsFalsifying (eqPrimeQBF N).qprefix raw = some ξ)
    (heq : irClauseEq c (irAxiomClause (eqPrimeQBF N).qprefix raw ξ) = true)
    (hwit : ∀ α : QAssign, (∃ r < N, α r ≠ x r) →
      ∃ l ∈ raw, eqPrimeEvalWx N x α ⟨l.var, l.sign, []⟩ = true) :
    eqPrimeInv N x c := by
  have hξ : ξ = [] := by
    have h0 := eqPrime_univFalsifying_exist_only (P := (eqPrimeQBF N).qprefix) raw fun l hl => by
      obtain ⟨h1, h2⟩ := hvars l hl
      simp [isUnivVar, (eqPrime_qprops N).2.2 l.var h1 h2]
    rw [h0] at huf; exact Option.some.inj huf.symm
  subst hξ
  refine Or.inr (Or.inr ⟨[], fun hf => by have := hf 0 hn; simp [irLookup] at this, fun α hex _ => ?_⟩)
  obtain ⟨l, hl, hev⟩ := hwit α hex
  have hmem : (⟨l.var, l.sign, []⟩ : IRLit) ∈ c := by
    simpa [eqPrime_canonAnnot_nil] using eqPrime_axLit_mem heq hl (Or.inr (hvars l hl))
  exact ⟨_, hmem, (hvars l hl).1, rfl, hev⟩

open Classical in
private theorem eqPrimeInv_axiom {k : Nat} (x : QAssign) (raw : QClause)
    (hraw : raw ∈ (eqPrimeQBF (k + 1)).matrix) (ξ : List (Nat × Bool))
    (huf : univLitsFalsifying (eqPrimeQBF (k + 1)).qprefix raw = some ξ)
    {c : IRClause} (heq : irClauseEq c (irAxiomClause (eqPrimeQBF (k + 1)).qprefix raw ξ) = true) :
    eqPrimeInv (k + 1) x c := by
  let N := k + 1
  cases k with
  | zero =>
      dsimp only [eqPrimeQBF] at hraw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
      rcases hraw with rfl | rfl | rfl
      · exact eqPrimeInv_pair_axiom (N := 1) (by omega) true x ξ huf heq
      · exact eqPrimeInv_pair_axiom (N := 1) (by omega) false x ξ huf heq
      · refine eqPrime_nil_ax_witness (by omega) x (fun l hl => by
            rcases List.mem_singleton.mp hl with rfl; dsimp only; omega)
          huf heq fun α ⟨r, hr, hner⟩ => ⟨⟨2, true⟩, List.mem_cons_self, by
            have hr0 : r = 0 := by omega
            subst hr0; rw [eqPrimeEvalWx_j_eq (n := 1) (j := 0) (by omega) true]; simp [hner]⟩
  | succ m =>
      change raw ∈ (eqPrimeQBF (m + 2)).matrix at hraw; dsimp only [eqPrimeQBF] at hraw
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at hraw
      rcases hraw with ((⟨i, hi, hic⟩ | rfl) | ⟨j, hj, rfl⟩) | rfl
      · rcases hic with rfl | rfl
        · exact eqPrimeInv_pair_axiom hi true x ξ huf heq
        · exact eqPrimeInv_pair_axiom hi false x ξ huf heq
      · refine eqPrime_nil_ax_witness (by omega) x (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> dsimp only <;> omega) huf heq fun α ⟨r, hr, hner⟩ => ?_
        by_cases h0 : α 0 = x 0
        · refine ⟨⟨3 * N + 0, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [eqPrimeEvalWx_e_iff (n := N) (j := 0) true, eq_comm, decide_eq_true_iff]
          exact ⟨r, by cases r with | zero => contradiction | succ _ => omega, hr, hner⟩
        · refine ⟨⟨2 * N + 0, true⟩, List.mem_cons_self, ?_⟩
          rw [eqPrimeEvalWx_j_eq (n := N) (j := 0) (by omega) true]; simp [h0]
      · refine eqPrime_nil_ax_witness (by omega) x (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega) huf heq fun α _ => ?_
        by_cases hexr : ∃ r, j < r ∧ r < N ∧ α r ≠ x r
        · obtain ⟨r, hr1, hr2, hner⟩ := hexr
          by_cases hrj : r = j + 1
          · subst hrj
            refine ⟨⟨2 * N + (j + 1), true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            rw [eqPrimeEvalWx_j_eq (n := N) (j := j + 1) (by omega) true]; simp [hner]
          · refine ⟨⟨3 * N + (j + 1), true⟩,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            rw [eqPrimeEvalWx_e_iff (n := N) (j := j + 1) true, eq_comm, decide_eq_true_iff]
            exact ⟨r, by omega, hr2, hner⟩
        · refine ⟨⟨3 * N + j, false⟩, List.mem_cons_self, ?_⟩
          rw [eqPrimeEvalWx_e_iff (n := N) (j := j) false, eq_comm, decide_eq_false_iff_not]
          exact hexr
      · refine eqPrime_nil_ax_witness (by omega) x (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> dsimp only <;> omega) huf heq fun α _ => ?_
        by_cases hner : α (m + 1) ≠ x (m + 1)
        · refine ⟨⟨2 * N + (m + 1), true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [eqPrimeEvalWx_j_eq (n := N) (j := m + 1) (by omega) true]; simp [hner]
        · refine ⟨⟨3 * N + m, false⟩, List.mem_cons_self, ?_⟩
          rw [eqPrimeEvalWx_e_iff (n := N) (j := m) false, eq_comm, decide_eq_false_iff_not]
          rintro ⟨r, hr1, hr2, hbad⟩; have hrm : r = m + 1 := (by omega); subst hrm; exact hner hbad

private theorem eqPrimeInv_inst {k : Nat} (x : QAssign) {c₀ c : IRClause}
    (hwf₀ : irClauseWF (eqPrimeQBF (k + 1)).qprefix c₀ = true)
    (ξ : List (Nat × Bool)) (heq : irClauseEq c (irInstClause (eqPrimeQBF (k + 1)).qprefix ξ c₀) = true)
    (ih₀ : eqPrimeInv (k + 1) x c₀) : eqPrimeInv (k + 1) x c := by
  let N := k + 1
  have hmem := fun l hl => (eqPrime_irClauseEq_mem_iff heq _).mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
  rcases ih₀ with ⟨l₀, hl₀, hall⟩ | ⟨l₀, hl₀, hge₀, hfm₀⟩ | ⟨τStar, hnf₀, hα₀⟩
  · refine Or.inl ⟨irInstLit (eqPrimeQBF N).qprefix ξ l₀, hmem l₀ hl₀, hall.1, fun α hex hag => ?_⟩
    obtain ⟨hl_lt, _⟩ := eqPrime_irLit_var_lt hwf₀ hl₀
    have hag₀ : eqPrimeIRAgrees N α l₀.annot := by
      intro r hr b hb
      rcases hall.1 with h1 | h2
      · exfalso
        have hwf_l := (List.all_eq_true.mp hwf₀) l₀ hl₀
        have hcan := of_decide_eq_true (Bool.and_eq_true_iff.mp hwf_l).2
        rw [hcan, eqPrime_irLookup_canonAnnot (n := N) hl_lt hr] at hb
        simp [show ¬(N + r < l₀.var) from by omega] at hb
      · apply hag r hr b
        dsimp only [irInstLit, irInstAnnot]
        rw [eqPrime_irLookup_canonAnnot (n := N) hl_lt hr]
        simp [show N + r < l₀.var from by omega, eqPrime_irLookup_append, hb]
    exact hall.2 α hex hag₀
  · refine Or.inr (Or.inl ⟨irInstLit (eqPrimeQBF N).qprefix ξ l₀, hmem l₀ hl₀, hge₀, fun r hr => ?_⟩)
    obtain ⟨hl_lt, _⟩ := eqPrime_irLit_var_lt hwf₀ hl₀
    dsimp only [irInstLit, irInstAnnot]
    rw [eqPrime_irLookup_canonAnnot (n := N) hl_lt hr]
    simp only [show N + r < l₀.var from by omega, ↓reduceIte, eqPrime_irLookup_append]
    dsimp only [N] at *; rw [hfm₀ r hr]
  · let τNext := canonAnnot (eqPrimeQBF N).qprefix (2 * N) (τStar ++ ξ)
    have hcanon_eq : ∀ {v : Nat}, 2 * N ≤ v → v < 4 * N →
        canonAnnot (eqPrimeQBF N).qprefix v (τStar ++ ξ) = τNext := fun hv1 hv2 =>
      eqPrime_canonAnnot_eq_of_high hv1 hv2 (le_refl (2 * N)) (by omega) (τStar ++ ξ)
    by_cases hfmN : eqPrimeIRFullAnnot N x τNext
    · obtain ⟨α₀, hex₀, hag₀⟩ := eqPrime_exists_diff_agree (n := N) (by omega) hnf₀
      obtain ⟨l₀, hl₀, hge₀, hτ₀, _⟩ := hα₀ α₀ hex₀ hag₀
      obtain ⟨hl_lt, _⟩ := eqPrime_irLit_var_lt hwf₀ hl₀
      have hl_can : irInstLit (eqPrimeQBF N).qprefix ξ l₀ = ⟨l₀.var, l₀.sign, τNext⟩ := by
        dsimp only [irInstLit, irInstAnnot]; rw [hτ₀, hcanon_eq hge₀ hl_lt]
      refine Or.inr (Or.inl ⟨⟨l₀.var, l₀.sign, τNext⟩, hl_can ▸ hmem l₀ hl₀, hge₀, hfmN⟩)
    · refine Or.inr (Or.inr ⟨τNext, hfmN, fun α hex hag => ?_⟩)
      have hagStar : eqPrimeIRAgrees N α τStar := by
        intro r hr b hb
        apply hag r hr b
        dsimp only [τNext]
        rw [eqPrime_irLookup_canonAnnot (n := N) (by omega) hr]
        simp [show N + r < 2 * N from by omega, eqPrime_irLookup_append, hb]
      obtain ⟨l₀, hl₀, hge₀, hτ₀, hev₀⟩ := hα₀ α hex hagStar
      obtain ⟨hl_lt, _⟩ := eqPrime_irLit_var_lt hwf₀ hl₀
      have hl_can : irInstLit (eqPrimeQBF N).qprefix ξ l₀ = ⟨l₀.var, l₀.sign, τNext⟩ := by
        dsimp only [irInstLit, irInstAnnot]; rw [hτ₀, hcanon_eq hge₀ hl_lt]
      exact ⟨⟨l₀.var, l₀.sign, τNext⟩, hl_can ▸ hmem l₀ hl₀, hge₀, rfl, hev₀⟩

private theorem eqPrimeInv_resolve {k : Nat} (x : QAssign) {v : Nat} {τ : List (Nat × Bool)}
    {cL cR c : IRClause}
    (hwfL : irClauseWF (eqPrimeQBF (k + 1)).qprefix cL = true)
    (_hwfR : irClauseWF (eqPrimeQBF (k + 1)).qprefix cR = true)
    (hex : isExistVar (eqPrimeQBF (k + 1)).qprefix v = true)
    (hcanτ : canonAnnot (eqPrimeQBF (k + 1)).qprefix v τ = τ)
    (hpL : ⟨v, true, τ⟩ ∈ cL) (_hpR : ⟨v, false, τ⟩ ∈ cR)
    (heq : irClauseEq c (cL.filter (· != ⟨v, true, τ⟩) ++ cR.filter (· != ⟨v, false, τ⟩)) = true)
    (hno : 2 * (k + 1) ≤ v → ¬eqPrimeIRFullAnnot (k + 1) x τ)
    (ihL : eqPrimeInv (k + 1) x cL) (ihR : eqPrimeInv (k + 1) x cR) :
    eqPrimeInv (k + 1) x c := by
  let N := k + 1
  have hv_lt : v < 4 * N := (eqPrime_irLit_var_lt hwfL hpL).1
  have hv_nu : v < N ∨ 2 * N ≤ v := by
    by_contra hbad
    have h1 : N ≤ v ∧ v < 2 * N := by omega
    have hqu := (eqPrime_qprops N).2.1 (v - N) (by omega)
    dsimp only [N] at hqu
    rw [show k + 1 + (v - (k + 1)) = v from by omega] at hqu
    simp [isExistVar, hqu] at hex
  have hfwdL : ∀ l ∈ cL, l ≠ ⟨v, true, τ⟩ → l ∈ c := fun l hl hne =>
    (eqPrime_irClauseEq_mem_iff heq l).mpr
      (List.mem_append_left _ (List.mem_filter.mpr ⟨hl, by simp [hne]⟩))
  have hfwdR : ∀ l ∈ cR, l ≠ ⟨v, false, τ⟩ → l ∈ c := fun l hl hne =>
    (eqPrime_irClauseEq_mem_iff heq l).mpr
      (List.mem_append_right _ (List.mem_filter.mpr ⟨hl, by simp [hne]⟩))
  have hnot_fm : ¬eqPrimeIRFullAnnot N x τ := by
    rcases hv_nu with hv_small | hv_big
    · intro hfm
      have h0 := hfm 0 (by omega)
      rw [← hcanτ, eqPrime_irLookup_canonAnnot (n := N) hv_lt (by omega)] at h0
      have hnot : ¬(N < v) := by omega
      simp [hnot] at h0
    · exact hno hv_big
  have hdisj1_not_both :
      ¬(eqPrimeAllExtTrue N x ⟨v, true, τ⟩ ∧ eqPrimeAllExtTrue N x ⟨v, false, τ⟩) := by
    rintro ⟨hT, hF⟩
    obtain ⟨α, hexα, hagα⟩ := eqPrime_exists_diff_agree (n := N) (by omega) hnot_fm
    exact eqPrimeEvalWx_neg_ne ⟨hT.2 α hexα hagα, hF.2 α hexα hagα⟩
  by_cases hsurvL : ∃ l ∈ cL, eqPrimeAllExtTrue N x l ∧ l ≠ ⟨v, true, τ⟩
  · obtain ⟨l, hl, hae, hne⟩ := hsurvL; exact Or.inl ⟨l, hfwdL l hl hne, hae⟩
  by_cases hsurvR : ∃ l ∈ cR, eqPrimeAllExtTrue N x l ∧ l ≠ ⟨v, false, τ⟩
  · obtain ⟨l, hl, hae, hne⟩ := hsurvR; exact Or.inl ⟨l, hfwdR l hl hne, hae⟩
  have propagate_fullL : (∃ l ∈ cL, 2 * N ≤ l.var ∧ eqPrimeIRFullAnnot N x l.annot) →
      eqPrimeInv N x c := fun ⟨l, hl, hge, hfm⟩ =>
    Or.inr (Or.inl ⟨l, hfwdL l hl (fun heq => by subst heq; exact hnot_fm hfm), hge, hfm⟩)
  have propagate_fullR : (∃ l ∈ cR, 2 * N ≤ l.var ∧ eqPrimeIRFullAnnot N x l.annot) →
      eqPrimeInv N x c := fun ⟨l, hl, hge, hfm⟩ =>
    Or.inr (Or.inl ⟨l, hfwdR l hl (fun heq => by subst heq; exact hnot_fm hfm), hge, hfm⟩)
  have h1L : (∃ l ∈ cL, eqPrimeAllExtTrue N x l) → eqPrimeAllExtTrue N x ⟨v, true, τ⟩ := by
    rintro ⟨l, hl, hae⟩
    by_cases heq : l = ⟨v, true, τ⟩
    · subst heq; exact hae
    · exact False.elim (hsurvL ⟨l, hl, hae, heq⟩)
  have h1R : (∃ l ∈ cR, eqPrimeAllExtTrue N x l) → eqPrimeAllExtTrue N x ⟨v, false, τ⟩ := by
    rintro ⟨l, hl, hae⟩
    by_cases heq : l = ⟨v, false, τ⟩
    · subst heq; exact hae
    · exact False.elim (hsurvR ⟨l, hl, hae, heq⟩)
  have hdrop : ∀ (c₀ : IRClause) (b : Bool) (hwo : ∀ l ∈ c₀, l ∈ c ∨ l = ⟨v, !b, τ⟩)
      (hTrue : eqPrimeAllExtTrue N x ⟨v, b, τ⟩) (τ' : List (Nat × Bool))
      (hnf' : ¬eqPrimeIRFullAnnot N x τ')
      (hα' : ∀ α : QAssign, (∃ r < N, α r ≠ x r) → eqPrimeIRAgrees N α τ' →
        ∃ l ∈ c₀, 2 * N ≤ l.var ∧ l.annot = τ' ∧ eqPrimeEvalWx N x α l = true),
      eqPrimeInv N x c := fun c₀ b hwo hTrue τ' hnf' hα' =>
    Or.inr (Or.inr ⟨τ', hnf', fun α hexα hagα => by
      obtain ⟨l, hl, hge, hτ_eq, hev⟩ := hα' α hexα hagα
      rcases hwo l hl with hl_c | rfl
      · exact ⟨l, hl_c, hge, hτ_eq, hev⟩
      · dsimp only at hτ_eq; subst hτ_eq
        exact False.elim (eqPrimeEvalWx_opp_not_both (hTrue.2 α hexα hagα) hev)⟩)
  have hkeep : ∀ (c₀ : IRClause) (b : Bool) (hwo : ∀ l ∈ c₀, l ∈ c ∨ l = ⟨v, !b, τ⟩)
      (τ' : List (Nat × Bool)) (hnf' : ¬eqPrimeIRFullAnnot N x τ') (hne' : τ' ≠ τ ∨ ¬(2 * N ≤ v))
      (hα' : ∀ α : QAssign, (∃ r < N, α r ≠ x r) → eqPrimeIRAgrees N α τ' →
        ∃ l ∈ c₀, 2 * N ≤ l.var ∧ l.annot = τ' ∧ eqPrimeEvalWx N x α l = true), eqPrimeInv N x c :=
    fun c₀ b hwo τ' hnf' hne' hα' => Or.inr (Or.inr ⟨τ', hnf', fun α hexα hagα => by
      obtain ⟨l, hl, hge, hτ_eq, hev⟩ := hα' α hexα hagα
      rcases hwo l hl with hl_c | rfl
      · exact ⟨l, hl_c, hge, hτ_eq, hev⟩
      · exact False.elim (hne'.elim (· hτ_eq.symm) (· hge))⟩)
  have hL_drop : ∀ l ∈ cL, l ∈ c ∨ l = ⟨v, !false, τ⟩ :=
    fun l hl => if h : l = ⟨v, true, τ⟩ then Or.inr h else Or.inl (hfwdL l hl h)
  have hR_drop : ∀ l ∈ cR, l ∈ c ∨ l = ⟨v, !true, τ⟩ :=
    fun l hl => if h : l = ⟨v, false, τ⟩ then Or.inr h else Or.inl (hfwdR l hl h)
  rcases ihL with ih1L | ih2L | ⟨τL, hnfL, hαL⟩
  · have hT := h1L ih1L
    rcases ihR with ih1R | ih2R | ⟨τR, hnfR, hαR⟩
    · exact False.elim (hdisj1_not_both ⟨hT, h1R ih1R⟩)
    · exact propagate_fullR ih2R
    · exact hdrop cR true hR_drop hT τR hnfR hαR
  · exact propagate_fullL ih2L
  · rcases ihR with ih1R | ih2R | ⟨τR, hnfR, hαR⟩
    · exact hdrop cL false hL_drop (h1R ih1R) τL hnfL hαL
    · exact propagate_fullR ih2R
    · by_cases hτL : τL = τ ∧ 2 * N ≤ v
      · by_cases hτR : τR = τ ∧ 2 * N ≤ v
        · obtain ⟨hτL_eq, _⟩ := hτL; obtain ⟨hτR_eq, _⟩ := hτR
          rw [hτL_eq] at hαL; rw [hτR_eq] at hαR
          refine Or.inr (Or.inr ⟨τ, hnot_fm, fun α hexα hagα => ?_⟩)
          cases hbt : eqPrimeEvalWx N x α ⟨v, true, τ⟩
          · obtain ⟨l, hl, hge, hτ_eq, hev⟩ := hαL α hexα hagα
            exact ⟨l, hfwdL l hl (fun heq => by subst heq; rw [hbt] at hev; cases hev),
              hge, hτ_eq, hev⟩
          · obtain ⟨l, hl, hge, hτ_eq, hev⟩ := hαR α hexα hagα
            exact ⟨l, hfwdR l hl (fun heq =>
                eqPrimeEvalWx_neg_ne ⟨hbt, by subst heq; exact hev⟩), hge, hτ_eq, hev⟩
        · exact hkeep cR true hR_drop τR hnfR (if he : τR = τ then Or.inr (not_and.mp hτR he) else Or.inl he) hαR
      · exact hkeep cL false hL_drop τL hnfL (if he : τL = τ then Or.inr (not_and.mp hτL he) else Or.inl he) hαL

/-- **Proposition 4 (`irCalc_eqPrimeQBF_exp_lower_bound`, Mengel–Slivovsky *SAT* 2021):**
Every `IR-calc` refutation of `eqPrimeQBF n` requires at least `2 ^ n` steps. -/
theorem irCalc_eqPrimeQBF_exp_lower_bound (n : Nat) (π : IRCalcProof (eqPrimeQBF n)) :
    2 ^ n ≤ π.size := by
  rcases n with _ | k
  · exact π.one_le_size
  · let N := k + 1
    have hsteps := eqPrime_irStepsValid_indexed (Φ := eqPrimeQBF N) (fun _ h => by cases h) π.valid
    have hfind : ∀ w ∈ wordsOfLen N, ∃ k', ∃ (hk : k' < π.steps.length),
        ∃ v τ iL iR c, π.steps[k']'hk = .resolve v τ iL iR c ∧
          2 * N ≤ v ∧ eqPrimeIRFullAnnot N (wordToQAssign w) τ := by
      intro w _
      let x := wordToQAssign w
      by_contra hno
      have hinv : ∀ k' (hk : k' < π.steps.length), eqPrimeInv N x (π.steps[k']'hk).clause := by
        intro k'
        induction k' using Nat.strongRecOn with
        | ind k' ih =>
            intro hk
            obtain ⟨hv, _⟩ := hsteps k' hk
            let prevK := (π.steps.take k').map IRStep.clause
            change (π.steps[k']'hk).isValid (eqPrimeQBF N) prevK = true at hv
            cases hs : π.steps[k']'hk with
            | axiomClause raw c =>
                rw [hs] at hv; dsimp only [IRStep.isValid, IRStep.clause] at hv
                rcases huf : univLitsFalsifying (eqPrimeQBF N).qprefix raw with _ | ξ <;>
                  rw [huf] at hv
                · simp at hv
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                  exact eqPrimeInv_axiom x raw hv.1.1 ξ huf hv.2
            | inst idx ξ c =>
                rw [hs] at hv; dsimp only [IRStep.isValid, IRStep.clause] at hv
                rcases hget : prevK[idx]? with _ | c₀ <;> rw [hget] at hv
                · simp at hv
                · have hidx : idx < k' := by
                    have hlen := (List.getElem?_eq_some_iff.mp hget).1
                    simp only [prevK, List.length_map, List.length_take] at hlen; omega
                  have hc₀ : (π.steps[idx]'(by omega)).clause = c₀ := by
                    have h := (List.getElem?_eq_some_iff.mp hget).2
                    simpa [prevK, List.getElem_map, List.getElem_take] using h
                  have hwf₀ := (hsteps idx (by omega)).2
                  exact eqPrimeInv_inst x (hc₀ ▸ hwf₀) ξ (Bool.and_eq_true_iff.mp hv).2
                    (hc₀ ▸ ih idx hidx (by omega))
            | resolve v τ iL iR c =>
                rw [hs] at hv; dsimp only [IRStep.isValid, IRStep.clause] at hv
                rcases hL : prevK[iL]? with _ | cL <;> rw [hL] at hv
                · simp at hv
                · rcases hR : prevK[iR]? with _ | cR <;> rw [hR] at hv
                  · simp at hv
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                    have hiL : iL < k' := by
                      have hlen := (List.getElem?_eq_some_iff.mp hL).1
                      simp only [prevK, List.length_map, List.length_take] at hlen; omega
                    have hiR : iR < k' := by
                      have hlen := (List.getElem?_eq_some_iff.mp hR).1
                      simp only [prevK, List.length_map, List.length_take] at hlen; omega
                    have hcL : (π.steps[iL]'(by omega)).clause = cL := by
                      have h := (List.getElem?_eq_some_iff.mp hL).2
                      simpa [prevK, List.getElem_map, List.getElem_take] using h
                    have hcR : (π.steps[iR]'(by omega)).clause = cR := by
                      have h := (List.getElem?_eq_some_iff.mp hR).2
                      simpa [prevK, List.getElem_map, List.getElem_take] using h
                    have hwfL := hcL ▸ (hsteps iL (by omega)).2
                    have hwfR := hcR ▸ (hsteps iR (by omega)).2
                    exact eqPrimeInv_resolve x hwfL hwfR hv.1.1.1 hv.1.1.2.symm hv.2.1.1 hv.2.1.2
                      hv.2.2 (fun hge hfm => hno ⟨k', hk, v, τ, iL, iR, c, hs, hge, hfm⟩)
                      (hcL ▸ ih iL hiL (by omega)) (hcR ▸ ih iR hiR (by omega))
      have hpos := List.length_pos_of_ne_nil π.nonempty
      have hlast := hinv (π.steps.length - 1) (by omega)
      have hnil : (π.steps[π.steps.length - 1]'(by omega)).clause = [] := by
        rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
      rw [hnil] at hlast
      rcases hlast with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨τStar, hnf, hα⟩
      · cases h
      · cases h
      · obtain ⟨α, hexα, hagα⟩ := eqPrime_exists_diff_agree (n := N) (by omega) hnf
        obtain ⟨_, h, _⟩ := hα α hexα hagα; cases h
    let stepMatches (w : List Bool) (s : IRStep) : Bool :=
      match s with
      | .resolve v τ _ _ _ =>
          decide (2 * N ≤ v) &&
          (List.range N).all fun r => irLookup τ (N + r) == some (wordToQAssign w r)
      | _ => false
    have hstepMatches_iff : ∀ (w : List Bool) (s : IRStep),
        stepMatches w s = true ↔ ∃ v τ iL iR c,
          s = .resolve v τ iL iR c ∧ 2 * N ≤ v ∧ eqPrimeIRFullAnnot N (wordToQAssign w) τ := by
      intro w s
      cases s with
      | axiomClause _ _ | inst _ _ _ => simp [stepMatches]
      | resolve v τ iL iR c =>
          simp only [stepMatches, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.mem_range, beq_iff_eq]
          exact ⟨fun ⟨hv, hall⟩ => ⟨v, τ, iL, iR, c, rfl, hv, hall⟩,
            fun ⟨_, _, _, _, _, heq, hv, hall⟩ => by cases heq; exact ⟨hv, hall⟩⟩
    let stepIdx (w : List Bool) : Nat :=
      (List.range π.steps.length).find? (fun k' =>
        match π.steps[k']? with | some s => stepMatches w s | none => false) |>.getD 0
    have hstepIdx_spec : ∀ w ∈ wordsOfLen N, stepIdx w < π.steps.length ∧
        π.steps[stepIdx w]?.map (stepMatches w) = some true := by
      intro w hw
      obtain ⟨k', hk, v, τ, iL, iR, c, hs, hge, hfm⟩ := hfind w hw
      have hex : ∃ idx ∈ List.range π.steps.length,
          (match π.steps[idx]? with | some s => stepMatches w s | none => false) = true :=
        ⟨k', List.mem_range.mpr hk, by simp [hk, (hstepMatches_iff w _).mpr ⟨v, τ, iL, iR, c, hs, hge, hfm⟩]⟩
      obtain ⟨idx, hfind_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind_eq)
      dsimp only [stepIdx]; rw [hfind_eq, Option.getD_some]
      exact ⟨hmem, by
        have hfs := List.find?_some hfind_eq
        simp only [List.getElem?_eq_getElem hmem] at hfs ⊢
        simpa using hfs⟩
    have hinj : ∀ w₁ ∈ wordsOfLen N, ∀ w₂ ∈ wordsOfLen N, stepIdx w₁ = stepIdx w₂ → w₁ = w₂ := by
      intro w₁ hw1 w₂ hw2 heq
      obtain ⟨_, hm1⟩ := hstepIdx_spec w₁ hw1
      obtain ⟨_, hm2⟩ := hstepIdx_spec w₂ hw2
      rw [heq] at hm1
      obtain ⟨s, hs_eq, hm_s1⟩ := Option.map_eq_some_iff.mp hm1
      rw [hs_eq] at hm2
      obtain ⟨_, _, _, _, _, hs1, _, hfm1⟩ := (hstepMatches_iff w₁ s).mp hm_s1
      obtain ⟨_, _, _, _, _, hs2, _, hfm2⟩ := (hstepMatches_iff w₂ s).mp (Option.some.inj hm2)
      rw [hs1] at hs2; cases hs2
      rw [← map_wordToQAssign_full hw1, ← map_wordToQAssign_full hw2]
      exact List.map_congr_left fun r hr => Option.some.inj
        ((hfm1 r (List.mem_range.mp hr)).symm.trans (hfm2 r (List.mem_range.mp hr)))
    have hcount : ∀ (ws : List (List Bool)) (ys : List Nat),
        ws.Nodup → (∀ w ∈ ws, stepIdx w ∈ ys) →
        (∀ a ∈ ws, ∀ b ∈ ws, stepIdx a = stepIdx b → a = b) → ws.length ≤ ys.length := by
      intro ws; induction ws with
      | nil => intro _ _ _ _; exact Nat.zero_le _
      | cons a as ih =>
          intro ys hnd hmem hinj'
          obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
          have ha_ys := hmem a List.mem_cons_self
          have ih' := ih (ys.erase (stepIdx a)) has_nd (fun b hb =>
            (List.mem_erase_of_ne (fun heq => ha_nin (hinj' b (List.mem_cons_of_mem _ hb)
              a List.mem_cons_self heq ▸ hb))).mpr (hmem b (List.mem_cons_of_mem _ hb)))
            (fun x hx y hy => hinj' x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
          have hlen_e : (ys.erase (stepIdx a)).length + 1 = ys.length := by
            rw [List.length_erase_of_mem ha_ys]; have := List.length_pos_of_mem ha_ys; omega
          dsimp only [List.length_cons]; omega
    have hle := hcount (wordsOfLen N) (List.range π.steps.length) (wordsOfLen_nodup N)
      (fun w hw => List.mem_range.mpr (hstepIdx_spec w hw).1) hinj
    rw [wordsOfLen_length, List.length_range] at hle; exact hle

/-! ### Explicit `O(n ^ 2)` Width-`≤ 4` `OBDD(∧, ∃, ∀)` Refutation of `eqPrimeQBF n` -/

/-- Four-way interleaved variable ordering `(x_j, u_j, t_j, e_j)` for `4 * n` variables
(`eqPrimeQBF n`). -/
def eqPrimeInterleaveOrder (n : Nat) : Equiv.Perm (Fin (4 * n)) where
  toFun k :=
    let j := k.val / 4
    let r := k.val % 4
    if r = 0 then ⟨j, by omega⟩
    else if r = 1 then ⟨n + j, by omega⟩
    else if r = 2 then ⟨2 * n + j, by omega⟩
    else ⟨3 * n + j, by omega⟩
  invFun v :=
    have hv : v.val < 4 * n := v.isLt
    if h1 : v.val < n then ⟨4 * v.val, by omega⟩
    else if h2 : v.val < 2 * n then ⟨4 * (v.val - n) + 1, by omega⟩
    else if h3 : v.val < 3 * n then ⟨4 * (v.val - 2 * n) + 2, by omega⟩
    else ⟨4 * (v.val - 3 * n) + 3, by omega⟩
  left_inv k := by
    apply Fin.ext; dsimp only; have hk := k.isLt; have hdiv := Nat.div_add_mod k.val 4
    by_cases h0 : k.val % 4 = 0
    · simp [h0, show (⟨k.val / 4, by omega⟩ : Fin (4 * n)).val < n from by dsimp only; omega]; omega
    · by_cases h1 : k.val % 4 = 1
      · simp [h1, show ¬(n + k.val / 4 < n) from by omega, show n + k.val / 4 < 2 * n from by omega]; omega
      · by_cases h2 : k.val % 4 = 2
        · simp [h2, show ¬(2 * n + k.val / 4 < n) from by omega,
            show ¬(2 * n + k.val / 4 < 2 * n) from by omega, show 2 * n + k.val / 4 < 3 * n from by omega]; omega
        · have h3 : k.val % 4 = 3 := by omega
          simp [h3, show ¬(3 * n + k.val / 4 < n) from by omega,
            show ¬(3 * n + k.val / 4 < 2 * n) from by omega, show ¬(3 * n + k.val / 4 < 3 * n) from by omega]; omega
  right_inv v := by
    apply Fin.ext; dsimp only
    by_cases h1 : v.val < n
    · simp [h1]
    · by_cases h2 : v.val < 2 * n
      · simp [h1, h2, show (4 * (v.val - n) + 1) % 4 = 1 from by omega]; omega
      · by_cases h3 : v.val < 3 * n
        · simp [h1, h2, h3, show (4 * (v.val - 2 * n) + 2) % 4 = 2 from by omega]; omega
        · simp [h1, h2, h3, show (4 * (v.val - 3 * n) + 3) % 4 = 3 from by omega]; omega

private theorem eqPrimeInterleaveOrder_quad (n j : Nat) (hj : j < n) :
    eqPrimeInterleaveOrder n ⟨4 * j, by omega⟩ = ⟨j, by omega⟩ ∧
    eqPrimeInterleaveOrder n ⟨4 * j + 1, by omega⟩ = ⟨n + j, by omega⟩ ∧
    eqPrimeInterleaveOrder n ⟨4 * j + 2, by omega⟩ = ⟨2 * n + j, by omega⟩ ∧
    eqPrimeInterleaveOrder n ⟨4 * j + 3, by omega⟩ = ⟨3 * n + j, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eqPrimeInterleaveOrder,
    show (4 * j) / 4 = j from by omega, show (4 * j) % 4 = 0 from by omega,
    show (4 * j + 1) / 4 = j from by omega, show (4 * j + 1) % 4 = 1 from by omega,
    show (4 * j + 2) / 4 = j from by omega, show (4 * j + 2) % 4 = 2 from by omega,
    show (4 * j + 3) / 4 = j from by omega, show (4 * j + 3) % 4 = 3 from by omega]

private def eqPrimePairXorStep (n k : Nat) (lvl : Fin (4 * n)) (st : Fin 4) (b : Bool) : Fin 4 :=
  let j := lvl.val / 4
  let r := lvl.val % 4
  if j = k then
    if r = 0 then if b then 2 else 1
    else if r = 1 then
      if st.val = 1 then (if b then 0 else 3)
      else if st.val = 2 then (if b then 3 else 0)
      else st
    else if r = 2 then
      if st.val = 0 then 0
      else if b then 3 else 0
    else st
  else st

/-- Width-`≤ 4` `eqPrimeInterleaveOrder`-OBDD representing `(x_k ≠ u_k) ∨ ¬t_k`. -/
def eqPrimePairXorOBDD (n k : Nat) : OBDD (4 * n) :=
  layeredOBDD (eqPrimeInterleaveOrder n) 4 (by omega) 0 (fun s => decide (s.val = 0))
    (eqPrimePairXorStep n k)

private theorem wellOrdered_eqPrimePairXorOBDD (n k : Nat) :
    WellOrderedOBDD (eqPrimeInterleaveOrder n) (eqPrimePairXorOBDD n k) = true :=
  wellOrdered_layeredOBDD _ 4 (by omega) _ _ _

private theorem width_eqPrimePairXorOBDD (n k : Nat) :
    obddWidth (eqPrimeInterleaveOrder n) (eqPrimePairXorOBDD n k) ≤ 4 :=
  layeredOBDD_obddWidth_le _ 4 (by omega) _ _ _

private theorem size_eqPrimePairXorOBDD (n k : Nat) :
    (eqPrimePairXorOBDD n k).size = 4 * (4 * n + 1) := by
  dsimp only [eqPrimePairXorOBDD]; rw [layeredOBDD_size]; omega

private theorem eqPrimePairXorStep_hit {n k : Nat} (hk : k < n) (b0 b1 b2 b3 : Bool) :
    eqPrimePairXorStep n k ⟨4 * k + 3, by omega⟩
      (eqPrimePairXorStep n k ⟨4 * k + 2, by omega⟩
        (eqPrimePairXorStep n k ⟨4 * k + 1, by omega⟩
          (eqPrimePairXorStep n k ⟨4 * k, by omega⟩ 0 b0) b1) b2) b3 =
    if decide (b0 ≠ b1) || !b2 then 0 else 3 := by
  have hr0 : (4 * k) / 4 = k ∧ (4 * k) % 4 = 0 := ⟨by omega, by omega⟩
  have hr1 : (4 * k + 1) / 4 = k ∧ (4 * k + 1) % 4 = 1 := ⟨by omega, by omega⟩
  have hr2 : (4 * k + 2) / 4 = k ∧ (4 * k + 2) % 4 = 2 := ⟨by omega, by omega⟩
  have hr3 : (4 * k + 3) / 4 = k ∧ (4 * k + 3) % 4 = 3 := ⟨by omega, by omega⟩
  dsimp only [eqPrimePairXorStep]; cases b0 <;> cases b1 <;> cases b2 <;> simp [hr0, hr1, hr2, hr3]

private theorem eqPrimePairXorOBDD_eval (n k : Nat) (hk : k < n) (x : Assignment (4 * n)) :
    evalOBDD (eqPrimePairXorOBDD n k) x =
      (decide (x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) || !x ⟨2 * n + k, by omega⟩) := by
  dsimp only [eqPrimePairXorOBDD]
  rw [evalOBDD_layeredOBDD, foldl_finRange_eq_take]
  have hinv : ∀ (t : Bool),
      t = (decide (x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) || !x ⟨2 * n + k, by omega⟩) →
      ∀ b : Nat, b ≤ n →
        ((List.finRange (4 * n)).take (4 * b)).foldl
          (fun acc lvl => eqPrimePairXorStep n k lvl acc (x (eqPrimeInterleaveOrder n lvl))) 0 =
        if b ≤ k then 0 else if t then 0 else 3 := by
    intro t ht b; induction b with
    | zero => intro _; simp
    | succ b ih =>
        intro hb; have ihb := ih (by omega)
        rw [show 4 * (b + 1) = (4 * b + 3) + 1 by omega,
          foldl_finRange_take_succ _ _ (by omega), foldl_finRange_take_succ _ _ (by omega),
          foldl_finRange_take_succ _ _ (by omega), foldl_finRange_take_succ _ _ (by omega), ihb]
        obtain ⟨ho0, ho1, ho2, ho3⟩ := eqPrimeInterleaveOrder_quad n b (by omega)
        change eqPrimePairXorStep n k ⟨4 * b + 3, by omega⟩
          (eqPrimePairXorStep n k ⟨4 * b + 2, by omega⟩
            (eqPrimePairXorStep n k ⟨4 * b + 1, by omega⟩
              (eqPrimePairXorStep n k ⟨4 * b, by omega⟩ _ _) _) _) _ = _
        rw [ho0, ho1, ho2, ho3]
        by_cases hbk : b = k
        · subst hbk
          simp only [Nat.le_refl, show ¬(b + 1 ≤ b) from by omega, ↓reduceIte]
          rw [eqPrimePairXorStep_hit hk, ht]
        · have hnoop : ∀ {m} (hm : m / 4 ≠ k) (hlt : m < 4 * n) st bt,
              eqPrimePairXorStep n k ⟨m, hlt⟩ st bt = st := fun hm _ _ _ => by
            dsimp only [eqPrimePairXorStep]; simp [hm]
          rw [hnoop (by omega), hnoop (by omega), hnoop (by omega), hnoop (by omega)]
          by_cases hlt : b < k <;> simp [hlt, show b ≤ k ↔ b < k from by omega,
            show b + 1 ≤ k ↔ b < k from by omega]
  rw [hinv _ rfl n (Nat.le_refl n)]; simp only [show ¬(n ≤ k) from by omega, ↓reduceIte]
  cases decide (x ⟨k, by omega⟩ ≠ x ⟨n + k, by omega⟩) || !x ⟨2 * n + k, by omega⟩ <;> rfl

private def eqPrimeScanStep (checkXU onT onE : Nat → Bool) (acceptX : Nat → Option Bool)
    {n : Nat} (lvl : Fin (4 * n)) (st : Fin 4) (b : Bool) : Fin 4 :=
  let j := lvl.val / 4
  let r := lvl.val % 4
  if st.val = 2 then 2
  else if r = 0 then
    match acceptX j with
    | some want => if b == want then 2 else 0
    | none => if checkXU j then (if b then 3 else 1) else 0
  else if r = 1 then
    if checkXU j then
      if st.val = 1 then (if b then 2 else 0)
      else if st.val = 3 then (if b then 0 else 2)
      else 0
    else 0
  else if r = 2 then if onT j && b then 2 else st
  else if onE j && b then 2 else 0

private def eqPrimeScanBlockCond (checkXU onT onE : Nat → Bool) (acceptX : Nat → Option Bool)
    {n : Nat} (x : Assignment (4 * n)) (j : Nat) (hj : j < n) : Prop :=
  (match acceptX j with
   | some want => x ⟨j, by omega⟩ = want
   | none => checkXU j = true ∧ x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
  (onT j = true ∧ x ⟨2 * n + j, by omega⟩ = true) ∨
  (onE j = true ∧ x ⟨3 * n + j, by omega⟩ = true)

open Classical in
private theorem eqPrimeScan_two_steps (checkXU onT onE : Nat → Bool) (acceptX : Nat → Option Bool)
    {n b : Nat} (h0 : 4 * b < 4 * n) (h1 : 4 * b + 1 < 4 * n) (b0 b1 : Bool) :
    eqPrimeScanStep checkXU onT onE acceptX (n := n) ⟨4 * b + 1, h1⟩
      (eqPrimeScanStep checkXU onT onE acceptX (n := n) ⟨4 * b, h0⟩ 0 b0) b1 =
    if (match acceptX b with | some want => b0 = want | none => checkXU b = true ∧ b0 ≠ b1)
    then 2 else 0 := by
  have hr0 : (4 * b) / 4 = b ∧ (4 * b) % 4 = 0 := ⟨by omega, by omega⟩
  have hr1 : (4 * b + 1) / 4 = b ∧ (4 * b + 1) % 4 = 1 := ⟨by omega, by omega⟩
  simp only [eqPrimeScanStep, hr0, hr1, ↓reduceIte]
  cases acceptX b with
  | some want => cases b0 <;> cases want <;> simp
  | none => cases checkXU b <;> cases b0 <;> cases b1 <;> simp

private theorem eqPrimeScan_tail_steps (checkXU onT onE : Nat → Bool) (acceptX : Nat → Option Bool)
    {n b : Nat} (h2 : 4 * b + 2 < 4 * n) (h3 : 4 * b + 3 < 4 * n) (P : Prop) [Decidable P]
    (b2 b3 : Bool) :
    eqPrimeScanStep checkXU onT onE acceptX (n := n) ⟨4 * b + 3, h3⟩
      (eqPrimeScanStep checkXU onT onE acceptX (n := n) ⟨4 * b + 2, h2⟩ (if P then 2 else 0) b2) b3 =
    if P ∨ (onT b = true ∧ b2 = true) ∨ (onE b = true ∧ b3 = true) then 2 else 0 := by
  have hr2 : (4 * b + 2) / 4 = b ∧ (4 * b + 2) % 4 = 2 := ⟨by omega, by omega⟩
  have hr3 : (4 * b + 3) / 4 = b ∧ (4 * b + 3) % 4 = 3 := ⟨by omega, by omega⟩
  by_cases hP : P
  · simp [eqPrimeScanStep, hP]
  · simp only [eqPrimeScanStep, hr2, hr3, hP, ↓reduceIte]
    cases onT b <;> cases b2 <;> cases onE b <;> cases b3 <;> simp

private theorem eqPrimeScan_keep_two (checkXU onT onE : Nat → Bool) (acceptX : Nat → Option Bool)
    {n : Nat} (lvl : Fin (4 * n)) (b : Bool) : eqPrimeScanStep checkXU onT onE acceptX lvl 2 b = 2 := by
  simp [eqPrimeScanStep]

/-- Unified width-`≤ 4` `eqPrimeInterleaveOrder`-OBDD scanning `(x_j, u_j, t_j, e_j)` blocks. -/
def eqPrimeScanOBDD (n : Nat) (checkXU onT onE : Nat → Bool) (acceptX : Nat → Option Bool) : OBDD (4 * n) :=
  layeredOBDD (eqPrimeInterleaveOrder n) 4 (by omega) 0 (fun s => decide (s.val = 2))
    (eqPrimeScanStep checkXU onT onE acceptX)

private theorem wellOrdered_eqPrimeScanOBDD (n : Nat) (checkXU onT onE : Nat → Bool)
    (acceptX : Nat → Option Bool) :
    WellOrderedOBDD (eqPrimeInterleaveOrder n) (eqPrimeScanOBDD n checkXU onT onE acceptX) = true :=
  wellOrdered_layeredOBDD _ 4 (by omega) _ _ _

private theorem width_eqPrimeScanOBDD (n : Nat) (checkXU onT onE : Nat → Bool)
    (acceptX : Nat → Option Bool) :
    obddWidth (eqPrimeInterleaveOrder n) (eqPrimeScanOBDD n checkXU onT onE acceptX) ≤ 4 :=
  layeredOBDD_obddWidth_le _ 4 (by omega) _ _ _

private theorem size_eqPrimeScanOBDD (n : Nat) (checkXU onT onE : Nat → Bool)
    (acceptX : Nat → Option Bool) :
    (eqPrimeScanOBDD n checkXU onT onE acceptX).size = 4 * (4 * n + 1) := by
  dsimp only [eqPrimeScanOBDD]; rw [layeredOBDD_size]; omega

private theorem eqPrimeScanOBDD_eval (n : Nat) (checkXU onT onE : Nat → Bool)
    (acceptX : Nat → Option Bool) (x : Assignment (4 * n)) :
    evalOBDD (eqPrimeScanOBDD n checkXU onT onE acceptX) x = true ↔
      ∃ j, ∃ (hj : j < n), eqPrimeScanBlockCond checkXU onT onE acceptX x j hj := by
  classical
  dsimp only [eqPrimeScanOBDD]
  rw [evalOBDD_layeredOBDD, foldl_finRange_eq_take]
  let P (b : Nat) : Prop :=
    ∃ j, j < b ∧ ∃ (hj : j < n), eqPrimeScanBlockCond checkXU onT onE acceptX x j hj
  have hinv : ∀ b : Nat, b ≤ n →
      ((List.finRange (4 * n)).take (4 * b)).foldl
        (fun acc lvl => eqPrimeScanStep checkXU onT onE acceptX lvl acc
          (x (eqPrimeInterleaveOrder n lvl))) 0 =
      if P b then 2 else 0 := by
    intro b; induction b with
    | zero =>
        intro _
        have hnp : ¬P 0 := by rintro ⟨j, hj, _⟩; omega
        rw [Nat.mul_zero, List.take_zero, List.foldl_nil]; simp only [hnp, ↓reduceIte]
    | succ b ih =>
        intro hb; have ihb := ih (by omega)
        rw [show 4 * (b + 1) = (4 * b + 3) + 1 by omega,
          foldl_finRange_take_succ _ _ (by omega), foldl_finRange_take_succ _ _ (by omega),
          foldl_finRange_take_succ _ _ (by omega), foldl_finRange_take_succ _ _ (by omega), ihb]
        obtain ⟨ho0, ho1, ho2, ho3⟩ := eqPrimeInterleaveOrder_quad n b (by omega)
        change eqPrimeScanStep checkXU onT onE acceptX ⟨4 * b + 3, by omega⟩
          (eqPrimeScanStep checkXU onT onE acceptX ⟨4 * b + 2, by omega⟩
            (eqPrimeScanStep checkXU onT onE acceptX ⟨4 * b + 1, by omega⟩
              (eqPrimeScanStep checkXU onT onE acceptX ⟨4 * b, by omega⟩ _ _) _) _) _ = _
        rw [ho0, ho1, ho2, ho3]
        by_cases hPb : P b
        · have hPb1 : P (b + 1) := by
            obtain ⟨j, hj1, hj2, hbc⟩ := hPb; exact ⟨j, by omega, hj2, hbc⟩
          simp only [hPb, hPb1, ↓reduceIte, eqPrimeScan_keep_two]
        · simp only [hPb, ↓reduceIte]
          rw [eqPrimeScan_two_steps, eqPrimeScan_tail_steps]
          have hPeq : P (b + 1) ↔
              ((match acceptX b with
                | some want => x ⟨b, by omega⟩ = want
                | none => checkXU b = true ∧ x ⟨b, by omega⟩ ≠ x ⟨n + b, by omega⟩) ∨
                (onT b = true ∧ x ⟨2 * n + b, by omega⟩ = true) ∨
                (onE b = true ∧ x ⟨3 * n + b, by omega⟩ = true)) := by
            constructor
            · rintro ⟨j, hj1, _, hbc⟩
              by_cases hjb : j = b
              · subst hjb; exact hbc
              · exact False.elim (hPb ⟨j, by omega, by omega, hbc⟩)
            · intro hbc; exact ⟨b, Nat.lt_succ_self b, by omega, hbc⟩
          simp [hPeq]
  rw [hinv n (Nat.le_refl n)]
  have hP_iff : P n ↔ ∃ j, ∃ (hj : j < n),
      eqPrimeScanBlockCond checkXU onT onE acceptX x j hj :=
    ⟨fun ⟨j, _, hj, hbc⟩ => ⟨j, hj, hbc⟩, fun ⟨j, hj, hbc⟩ => ⟨j, hj, hj, hbc⟩⟩
  by_cases h : P n
  · simp only [h, ↓reduceIte]; exact ⟨fun _ => hP_iff.mp h, fun _ => rfl⟩
  · simp only [h, ↓reduceIte]; exact ⟨fun h0 => (by cases h0), fun hex => absurd (hP_iff.mpr hex) h⟩

/-- Width-`≤ 4` `eqPrimeInterleaveOrder`-OBDD representing `(∃ j ≤ m, x_j ≠ u_j) ∨ e_m`. -/
def eqPrimeChainMidOBDD (n m : Nat) : OBDD (4 * n) :=
  eqPrimeScanOBDD n (fun j => decide (j ≤ m)) (fun _ => false) (fun j => decide (j == m))
    (fun _ => none)

private theorem eqPrimeChainMidOBDD_eval (n m : Nat) (hm : m < n) (x : Assignment (4 * n)) :
    evalOBDD (eqPrimeChainMidOBDD n m) x = true ↔
      (∃ j ≤ m, ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
        x ⟨3 * n + m, by omega⟩ = true := by
  dsimp only [eqPrimeChainMidOBDD]; rw [eqPrimeScanOBDD_eval]
  simp only [eqPrimeScanBlockCond, decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true, false_and,
    false_or]
  constructor
  · rintro ⟨j, hj, ⟨hjm, hne⟩ | ⟨rfl, hxe⟩⟩
    · exact Or.inl ⟨j, hjm, hj, hne⟩
    · exact Or.inr hxe
  · rintro (⟨j, hjm, hj, hne⟩ | hxe)
    · exact ⟨j, hj, Or.inl ⟨hjm, hne⟩⟩
    · exact ⟨m, hm, Or.inr ⟨rfl, hxe⟩⟩

/-- Width-`≤ 4` `eqPrimeInterleaveOrder`-OBDD representing
`(∃ j ≤ m, x_j ≠ u_j) ∨ t_{m+1} ∨ (if lastOnly then false else e_{m+1})`. -/
def eqPrimePostLinkOBDD (n m : Nat) (lastOnly : Bool) : OBDD (4 * n) :=
  eqPrimeScanOBDD n (fun j => decide (j ≤ m)) (fun j => decide (j == m + 1))
    (fun j => !lastOnly && decide (j == m + 1)) (fun _ => none)

private theorem eqPrimePostLinkOBDD_eval (n m : Nat) (hm : m + 1 < n) (lastOnly : Bool)
    (x : Assignment (4 * n)) :
    evalOBDD (eqPrimePostLinkOBDD n m lastOnly) x = true ↔
      (∃ j ≤ m, ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
        x ⟨2 * n + (m + 1), by omega⟩ = true ∨
        (!lastOnly && x ⟨3 * n + (m + 1), by omega⟩) = true := by
  dsimp only [eqPrimePostLinkOBDD]; rw [eqPrimeScanOBDD_eval]
  simp only [eqPrimeScanBlockCond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨j, hj, ⟨hjm, hne⟩ | ⟨rfl, hxt⟩ | ⟨⟨hnL, rfl⟩, hxe⟩⟩
    · exact Or.inl ⟨j, hjm, hj, hne⟩
    · exact Or.inr (Or.inl hxt)
    · exact Or.inr (Or.inr (by simp [hnL, hxe]))
  · rintro (⟨j, hjm, hj, hne⟩ | hxt | ⟨hnL, hxe⟩)
    · exact ⟨j, hj, Or.inl ⟨hjm, hne⟩⟩
    · exact ⟨m + 1, hm, Or.inr (Or.inl ⟨rfl, hxt⟩)⟩
    · exact ⟨m + 1, hm, Or.inr (Or.inr ⟨⟨hnL, rfl⟩, hxe⟩)⟩

/-- Width-`≤ 4` `eqPrimeInterleaveOrder`-OBDD representing
`(∃ j < k, x_j ≠ u_j) ∨ (match extra with | none => False | some want => x_k = want)`. -/
def eqPrimeTailFreeOBDD (n k : Nat) (extra : Option Bool) : OBDD (4 * n) :=
  eqPrimeScanOBDD n (fun j => decide (j < k)) (fun _ => false) (fun _ => false)
    (fun j => if j = k then extra else none)

private theorem eqPrimeTailFreeOBDD_eval (n k : Nat) (extra : Option Bool) (x : Assignment (4 * n)) :
    evalOBDD (eqPrimeTailFreeOBDD n k extra) x = true ↔
      (∃ j, j < k ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) ∨
      match extra with
      | none => False
      | some want => ∃ (hk : k < n), x ⟨k, by omega⟩ = want := by
  dsimp only [eqPrimeTailFreeOBDD]; rw [eqPrimeScanOBDD_eval]
  simp only [eqPrimeScanBlockCond, Bool.false_eq_true, false_and, or_false]
  constructor
  · rintro ⟨j, hj, hbc⟩
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte] at hbc
      cases extra with
      | none => exact Or.inl ⟨j, decide_eq_true_eq.mp hbc.1, hj, hbc.2⟩
      | some want => exact Or.inr ⟨hj, hbc⟩
    · simp only [hjk, ↓reduceIte] at hbc
      exact Or.inl ⟨j, decide_eq_true_eq.mp hbc.1, hj, hbc.2⟩
  · rintro (⟨j, hjk, hj, hne⟩ | hex)
    · refine ⟨j, hj, ?_⟩
      simp [show j ≠ k from by omega, hjk, hne]
    · cases extra with
      | none => cases hex
      | some want => obtain ⟨hk, hxw⟩ := hex; exact ⟨k, hk, by simp [hxw]⟩

private theorem eqPrimeTailFree_onlyDepsIn (n k : Nat) (hk : k < n) :
    obddOnlyDepsIn (eqPrimeInterleaveOrder n)
      (fun w : Fin (4 * n) => isAllowedVarBefore (eqPrimeQBF n) (n + k) true w.val)
      (eqPrimeTailFreeOBDD n (k + 1) none) = true := by
  rw [obddOnlyDepsIn, List.all_eq_true]
  intro w _
  by_cases hw : isAllowedVarBefore (eqPrimeQBF n) (n + k) true w.val = true
  · simp [hw]
  · simp only [hw, Bool.false_or]
    dsimp only [eqPrimeTailFreeOBDD]
    rw [obddSemIndepVar_iff (wellOrdered_eqPrimeScanOBDD n _ _ _ _)]
    intro x b
    apply Bool.eq_iff_iff.mpr
    change evalOBDD (eqPrimeTailFreeOBDD n (k + 1) none) (Function.update x w b) = true ↔
      evalOBDD (eqPrimeTailFreeOBDD n (k + 1) none) x = true
    rw [eqPrimeTailFreeOBDD_eval, eqPrimeTailFreeOBDD_eval]
    have hmem_var : ∀ j < k + 1, j < n → (j = w.val ∨ n + j = w.val) → False := by
      intro j hj hn hvw
      have hallow : isAllowedVarBefore (eqPrimeQBF n) (n + k) true w.val = true := by
        simp only [isAllowedVarBefore, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          eqPrime_levelOf n w.isLt, eqPrime_levelOf n (show n + k < 4 * n from by omega)]
        exact ⟨(eqPrimePrefix_vars n) ▸ List.mem_range.mpr w.isLt,
          by rcases hvw with hvw | hvw <;> omega⟩
      exact hw hallow
    have hcongr : ∀ j (hj1 : j < k + 1) (hj2 : j < n),
        (Function.update x w b ⟨j, by omega⟩ ≠ Function.update x w b ⟨n + j, by omega⟩) ↔
        (x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) := fun j hj1 hj2 => by
      have h1 : (⟨j, by omega⟩ : Fin (4 * n)) ≠ w :=
        fun heq => hmem_var j hj1 hj2 (Or.inl (congrArg Fin.val heq))
      have h2 : (⟨n + j, by omega⟩ : Fin (4 * n)) ≠ w :=
        fun heq => hmem_var j hj1 hj2 (Or.inr (congrArg Fin.val heq))
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
    have hcon : (∃ j, j < k + 1 ∧ ∃ (hj : j < n),
        Function.update x w b ⟨j, by omega⟩ ≠ Function.update x w b ⟨n + j, by omega⟩) ↔
        (∃ j, j < k + 1 ∧ ∃ (hj : j < n), x ⟨j, by omega⟩ ≠ x ⟨n + j, by omega⟩) :=
      ⟨fun ⟨j, h1, h2, hne⟩ => ⟨j, h1, h2, (hcongr j h1 h2).mp hne⟩,
       fun ⟨j, h1, h2, hne⟩ => ⟨j, h1, h2, (hcongr j h1 h2).mpr hne⟩⟩
    dsimp only; simp only [or_false]; exact hcon

private theorem eqPrime_univRed_valid {N uIdx : Nat} (hu : uIdx < N) (cVal : Bool)
    {prev : List (QOBDDProjStep (4 * N))} (hpos : 0 < prev.length)
    (hlast : (prev[prev.length - 1]'(by omega)).obdd = eqPrimeTailFreeOBDD N (uIdx + 1) none) :
    (QOBDDProjStep.univRed (prev.length - 1) (N + uIdx) cVal
      (eqPrimeTailFreeOBDD N uIdx (some !cVal))).isValid (eqPrimeQBF N) (4 * N)
        (eqPrimeInterleaveOrder N) (prev.map QOBDDProjStep.obdd) = true := by
  dsimp only [QOBDDProjStep.isValid]
  let ob := prev.map QOBDDProjStep.obdd
  have hlp : ob[prev.length - 1]? = some (eqPrimeTailFreeOBDD N (uIdx + 1) none) := by
    dsimp only [ob]
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hlast]
  have hqu := (eqPrime_qprops N).2.1 uIdx hu
  have hdep := eqPrimeTailFree_onlyDepsIn N uIdx hu
  have hwo1 : WellOrderedOBDD (eqPrimeInterleaveOrder N)
      (eqPrimeTailFreeOBDD N uIdx (some !cVal)) = true := wellOrdered_eqPrimeScanOBDD N _ _ _ _
  have hwo2 : WellOrderedOBDD (eqPrimeInterleaveOrder N)
      (eqPrimeTailFreeOBDD N (uIdx + 1) none) = true := wellOrdered_eqPrimeScanOBDD N _ _ _ _
  rw [hlp]
  simp only [show N + uIdx < 4 * N from by omega, ↓reduceDIte, hqu, beq_self_eq_true,
    Bool.true_and, hwo1, hdep]
  refine (obddEquivSameOrder_iff hwo1 (wellOrdered_obddRestrict hwo2 _ _).1).mpr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  rw [evalOBDD_obddRestrict hwo2, eqPrimeTailFreeOBDD_eval, eqPrimeTailFreeOBDD_eval]
  let uk : Fin (4 * N) := ⟨N + uIdx, by omega⟩
  have hune : ∀ {a : Nat} (ha : a < 4 * N), a ≠ N + uIdx → (⟨a, ha⟩ : Fin (4 * N)) ≠ uk :=
    fun _ hne => Fin.ne_of_val_ne hne
  have hcon : (∃ j, j < uIdx ∧ ∃ (hj : j < N), x ⟨j, by omega⟩ ≠ x ⟨N + j, by omega⟩) ∨
      (∃ (_ : uIdx < N), x ⟨uIdx, by omega⟩ = !cVal) ↔
      (∃ j, j < uIdx + 1 ∧ ∃ (hj : j < N),
        Function.update x uk cVal ⟨j, by omega⟩ ≠ Function.update x uk cVal ⟨N + j, by omega⟩) :=
    ⟨Or.rec (fun ⟨j, hj1, hj2, hne⟩ => ⟨j, by omega, hj2, by
       rwa [Function.update_of_ne (hune _ (by omega)), Function.update_of_ne (hune _ (by omega))]⟩)
      (fun ⟨_, hxu⟩ => ⟨uIdx, Nat.lt_succ_self uIdx, hu, by
       rw [Function.update_of_ne (hune _ (by omega)), Function.update_self, hxu]; cases cVal <;> decide⟩),
     fun ⟨j, hj1, hj2, hne⟩ => if hju : j = uIdx then Or.inr ⟨hju ▸ hj2, by
       subst hju; rw [Function.update_of_ne (hune _ (by omega)), Function.update_self] at hne
       cases hx : x ⟨j, by omega⟩ <;> cases cVal <;> simp_all⟩
     else Or.inl ⟨j, by omega, hj2, by
       rwa [Function.update_of_ne (hune _ (by omega)), Function.update_of_ne (hune _ (by omega))] at hne⟩⟩
  dsimp only [uk] at hcon; dsimp only; simp only [hcon, or_false]

private abbrev obddAt {m : Nat} (xs : List (OBDD m)) (i : Nat) : Option (OBDD m) := xs[i]?

/-- **Explicit `O(n^2)` Width-`≤ 4` `OBDD(∧, ∃, ∀)` Refutation of `eqPrimeQBF n`:**
Every `n : Nat` admits a `QOBDDProjProof (eqPrimeQBF n) (4 * n) _ (eqPrimeInterleaveOrder n)`
with `maxWidth ≤ 4`, `lineCount ≤ 12 * n + 6`, and `totalSize ≤ 300 * (n + 1) ^ 2 + 1`. -/
theorem obddProj_eqPrimeQBF_poly_refutation (n : Nat) :
    ∃ (hm : pcnfVarBound (eqPrimeQBF n) ≤ 4 * n)
      (P : QOBDDProjProof (eqPrimeQBF n) (4 * n) hm (eqPrimeInterleaveOrder n)),
      P.maxWidth ≤ 4 ∧ P.lineCount ≤ 12 * n + 6 ∧ P.totalSize ≤ 300 * (n + 1) ^ 2 + 1 := by
  have hm : pcnfVarBound (eqPrimeQBF n) ≤ 4 * n :=
    pcnfVarBound_le_of_prefix_lt fun v hv => by rwa [eqPrimePrefix_vars n, List.mem_range] at hv
  let π := eqPrimeInterleaveOrder n
  rcases n with _ | _ | k
  · let st : QOBDDProjStep 0 := .axiomClause [] (OBDD.falseConst 0)
    have hst : st.isValid (eqPrimeQBF 0) 0 π [] = true := by
      dsimp only [QOBDDProjStep.isValid, st]
      have hmem : [] ∈ (eqPrimeQBF 0).matrix := by simp [eqPrimeQBF]
      have himp : obddImplies π (clauseOBDD π (qClauseToClause 0 [])) (OBDD.falseConst 0) = true :=
        (obddImplies_iff (wellOrdered_clauseOBDD π _) (wellOrdered_falseConst π)).2.mpr fun x hx => by
          rw [evalOBDD_clauseOBDD, eval_qClauseToClause_fin x [] (fun _ h => by cases h)] at hx; cases hx
      simp [hmem, wellOrdered_falseConst, himp]
    let P : QOBDDProjProof (eqPrimeQBF 0) 0 hm π := ⟨[st], qobddProjStepsValid_single [] st hst, by simp, rfl⟩
    have hw : P.maxWidth ≤ 4 := foldr_max_le _ fun w hm' => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm'; rcases List.mem_singleton.mp hs with rfl
      have hw0 := obddWidth_le_size π (OBDD.falseConst 0)
      simp only [OBDD.size, OBDD.falseConst, List.length_singleton] at hw0
      dsimp only [st, QOBDDProjStep.obdd, OBDD.falseConst]; omega
    have hsz : P.totalSize ≤ 300 * (0 + 1) ^ 2 + 1 := by
      dsimp only [QOBDDProjProof.totalSize, P, st, QOBDDProjStep.obdd, OBDD.falseConst, OBDD.size]; simp
    exact ⟨hm, P, hw, by simp [QOBDDProjProof.lineCount, P], hsz⟩
  · let c0 : QClause := [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩]
    let c1 : QClause := [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩]
    let c2 : QClause := [⟨2, true⟩]
    let s0 : QOBDDProjStep 4 := .axiomClause c0 (qClauseLayeredOBDD π c0)
    let s1 : QOBDDProjStep 4 := .axiomClause c1 (qClauseLayeredOBDD π c1)
    let sP : QOBDDProjStep 4 := .conjImplies 0 1 (eqPrimePairXorOBDD 1 0)
    let s2 : QOBDDProjStep 4 := .axiomClause c2 (qClauseLayeredOBDD π c2)
    let sTF : QOBDDProjStep 4 := .conjImplies 2 3 (eqPrimeTailFreeOBDD 1 1 none)
    let sU0 : QOBDDProjStep 4 := .univRed 4 1 false (eqPrimeTailFreeOBDD 1 0 (some true))
    let sU1 : QOBDDProjStep 4 := .univRed 4 1 true (eqPrimeTailFreeOBDD 1 0 (some false))
    let sC : QOBDDProjStep 4 := .conjImplies 5 6 (eqPrimeTailFreeOBDD 1 0 none)
    let sFin : QOBDDProjStep 4 := .conjImplies 7 7 (OBDD.falseConst 4)
    let steps := [s0, s1, sP, s2, sTF, sU0, sU1, sC, sFin]
    have hsP : sP.isValid (eqPrimeQBF 1) 4 π ([s0, s1].map QOBDDProjStep.obdd) = true := by
      refine eq_conj_step_valid (by rfl) (by rfl) (wellOrdered_qClauseLayeredOBDD π c0)
        (wellOrdered_qClauseLayeredOBDD π c1) (wellOrdered_eqPrimePairXorOBDD 1 0) fun x h1 h2 => ?_
      rw [evalOBDD_qClauseLayeredOBDD π c0 x (by decide)] at h1
      rw [evalOBDD_qClauseLayeredOBDD π c1 x (by decide)] at h2
      rw [eqPrimePairXorOBDD_eval 1 0 (by omega)]
      simp only [c0, c1, QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
        finToQAssign, show (0 : Nat) < 4 from by omega, show (1 : Nat) < 4 from by omega,
        show (2 : Nat) < 4 from by omega, ↓reduceDIte] at h1 h2
      simp only [show ∀ h, (⟨0, h⟩ : Fin 4) = 0 from fun _ => rfl,
        show ∀ h, (⟨1, h⟩ : Fin 4) = 1 from fun _ => rfl,
        show ∀ h, (⟨2, h⟩ : Fin 4) = 2 from fun _ => rfl] at *
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp_all
    have hsTF : sTF.isValid (eqPrimeQBF 1) 4 π ([s0, s1, sP, s2].map QOBDDProjStep.obdd) = true := by
      refine eq_conj_step_valid (by rfl) (by rfl) (wellOrdered_eqPrimePairXorOBDD 1 0)
        (wellOrdered_qClauseLayeredOBDD π c2) (wellOrdered_eqPrimeScanOBDD 1 _ _ _ _) fun x h1 h2 => ?_
      rw [eqPrimePairXorOBDD_eval 1 0 (by omega)] at h1
      rw [evalOBDD_qClauseLayeredOBDD π c2 x (by decide)] at h2; rw [eqPrimeTailFreeOBDD_eval]
      simp only [c2, QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
        finToQAssign, show (2 : Nat) < 4 from by omega, ↓reduceDIte] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      left; refine ⟨0, by omega, by omega, ?_⟩
      rcases h1 with hne | hbad; exact hne; rw [hbad] at h2; cases h2
    have hsU0 := eqPrime_univRed_valid (N := 1) (uIdx := 0) (by omega) false
      (prev := [s0, s1, sP, s2, sTF]) (by decide) rfl
    have hsU1 : sU1.isValid (eqPrimeQBF 1) 4 π ([s0, s1, sP, s2, sTF, sU0].map QOBDDProjStep.obdd) = true := by
      have h0 := eqPrime_univRed_valid (N := 1) (uIdx := 0) (by omega) true
        (prev := [s0, s1, sP, s2, sTF]) (by decide) rfl
      simpa [QOBDDProjStep.isValid, sU1] using h0
    have hsC : sC.isValid (eqPrimeQBF 1) 4 π ([s0, s1, sP, s2, sTF, sU0, sU1].map QOBDDProjStep.obdd) = true := by
      refine eq_conj_step_valid (by rfl) (by rfl) (wellOrdered_eqPrimeScanOBDD 1 _ _ _ _)
        (wellOrdered_eqPrimeScanOBDD 1 _ _ _ _) (wellOrdered_eqPrimeScanOBDD 1 _ _ _ _) fun x h1 h2 => ?_
      change evalOBDD (eqPrimeTailFreeOBDD 1 0 (some true)) x = true at h1
      change evalOBDD (eqPrimeTailFreeOBDD 1 0 (some false)) x = true at h2
      rw [eqPrimeTailFreeOBDD_eval] at h1 h2 ⊢
      rcases h1 with h1' | ⟨_, hx1⟩
      · exact Or.inl h1'
      · rcases h2 with h2' | ⟨_, hx2⟩; exact Or.inl h2'; rw [hx1] at hx2; cases hx2
    have hsFin : sFin.isValid (eqPrimeQBF 1) 4 π
        ([s0, s1, sP, s2, sTF, sU0, sU1, sC].map QOBDDProjStep.obdd) = true := by
      refine eq_conj_step_valid (by rfl) (by rfl) (wellOrdered_eqPrimeScanOBDD 1 _ _ _ _)
        (wellOrdered_eqPrimeScanOBDD 1 _ _ _ _) (wellOrdered_falseConst π) fun x h1 _ => ?_
      change evalOBDD (eqPrimeTailFreeOBDD 1 0 none) x = true at h1
      rw [eqPrimeTailFreeOBDD_eval] at h1; dsimp only at h1; rcases h1 with ⟨_, _, _⟩ | hf; omega; cases hf
    have hvalid : qobddProjStepsValid (eqPrimeQBF 1) 4 π [] steps = true := by
      simp only [steps, qobddProjStepsValid, Bool.and_eq_true, and_true]
      exact ⟨eq_ax_step_valid hm (by decide), eq_ax_step_valid hm (by decide), hsP,
        eq_ax_step_valid hm (by decide), hsTF, hsU0, hsU1, hsC, hsFin⟩
    let P : QOBDDProjProof (eqPrimeQBF 1) 4 hm π := ⟨steps, hvalid, by simp [steps], rfl⟩
    have hbnd : ∀ s ∈ steps, obddWidth π s.obdd ≤ 4 ∧ s.obdd.size ≤ 20 := fun s hs => by
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [s0, QOBDDProjStep.obdd]
        exact ⟨le_trans (width_qClauseLayeredOBDD π c0) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
      · dsimp only [s1, QOBDDProjStep.obdd]
        exact ⟨le_trans (width_qClauseLayeredOBDD π c1) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
      · dsimp only [sP, QOBDDProjStep.obdd]
        exact ⟨width_eqPrimePairXorOBDD 1 0, by rw [size_eqPrimePairXorOBDD]⟩
      · dsimp only [s2, QOBDDProjStep.obdd]
        exact ⟨le_trans (width_qClauseLayeredOBDD π c2) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
      · dsimp only [sTF, QOBDDProjStep.obdd, eqPrimeTailFreeOBDD]
        exact ⟨width_eqPrimeScanOBDD 1 _ _ _ _, by rw [size_eqPrimeScanOBDD]⟩
      · dsimp only [sU0, QOBDDProjStep.obdd, eqPrimeTailFreeOBDD]
        exact ⟨width_eqPrimeScanOBDD 1 _ _ _ _, by rw [size_eqPrimeScanOBDD]⟩
      · dsimp only [sU1, QOBDDProjStep.obdd, eqPrimeTailFreeOBDD]
        exact ⟨width_eqPrimeScanOBDD 1 _ _ _ _, by rw [size_eqPrimeScanOBDD]⟩
      · dsimp only [sC, QOBDDProjStep.obdd, eqPrimeTailFreeOBDD]
        exact ⟨width_eqPrimeScanOBDD 1 _ _ _ _, by rw [size_eqPrimeScanOBDD]⟩
      · have h := obddWidth_le_size π (OBDD.falseConst 4)
        simp only [OBDD.size, OBDD.falseConst, List.length_singleton] at h
        dsimp only [sFin, QOBDDProjStep.obdd, OBDD.falseConst] at *; exact ⟨by omega, by simp [OBDD.size]⟩
    have hw : P.maxWidth ≤ 4 := foldr_max_le _ fun w hw' => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw'; exact (hbnd s hs).1
    have htot : P.totalSize ≤ 300 * (1 + 1) ^ 2 + 1 := by
      have hle := list_foldl_size_le (fun s : QOBDDProjStep 4 => s.obdd.size) 20 steps 0 fun s hs => (hbnd s hs).2
      dsimp only [QOBDDProjProof.totalSize, P]
      calc steps.foldl (fun acc s => acc + s.obdd.size) 0 ≤ 0 + steps.length * 20 := hle
        _ ≤ 300 * (1 + 1) ^ 2 + 1 := by simp [steps]
    exact ⟨hm, P, hw, by simp [QOBDDProjProof.lineCount, P, steps], htot⟩
  · let N := k + 2
    have hget_lt : ∀ {ob : List (OBDD (4 * N))} {idx : Nat} {A : OBDD (4 * N)},
        ob[idx]? = some A → idx < ob.length := fun h => by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
    have hphase1 : ∀ m ≤ N, ∃ steps : List (QOBDDProjStep (4 * N)),
        qobddProjStepsValid (eqPrimeQBF N) (4 * N) π [] steps = true ∧
        (∀ i < m, ∃ idx, obddAt (steps.map QOBDDProjStep.obdd) idx = some (eqPrimePairXorOBDD N i)) ∧
        (∀ s ∈ steps, obddWidth π s.obdd ≤ 4 ∧ s.obdd.size ≤ 4 * (4 * N + 1)) ∧ steps.length ≤ 3 * m := by
      intro m; induction m with
      | zero =>
          intro _; exact ⟨[], rfl, fun i hi => False.elim (Nat.not_lt_zero _ hi), (fun _ hs => by cases hs), by simp⟩
      | succ m ih =>
          intro hm_le; obtain ⟨prev, hp_val, hp_pairs, hp_bnd, hp_len⟩ := ih (by omega)
          let cPos : QClause := [⟨m, true⟩, ⟨N + m, true⟩, ⟨2 * N + m, false⟩]
          let cNeg : QClause := [⟨m, false⟩, ⟨N + m, false⟩, ⟨2 * N + m, false⟩]
          have hcv : ∀ (b0 b1 : Bool) (l : QLit),
              l ∈ [⟨m, b0⟩, ⟨N + m, b1⟩, ⟨2 * N + m, false⟩] → l.var < 4 * N := fun _ _ l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega
          have hmemP : cPos ∈ (eqPrimeQBF N).matrix := by
            dsimp only [eqPrimeQBF, cPos]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), List.mem_cons_self⟩)))
          have hmemN : cNeg ∈ (eqPrimeQBF N).matrix := by
            dsimp only [eqPrimeQBF, cNeg]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), List.mem_cons_of_mem _ List.mem_cons_self⟩)))
          let sPos : QOBDDProjStep (4 * N) := .axiomClause cPos (qClauseLayeredOBDD π cPos)
          let sNeg : QOBDDProjStep (4 * N) := .axiomClause cNeg (qClauseLayeredOBDD π cNeg)
          let sPair : QOBDDProjStep (4 * N) := .conjImplies prev.length (prev.length + 1) (eqPrimePairXorOBDD N m)
          have hPair : sPair.isValid (eqPrimeQBF N) (4 * N) π
              ((prev ++ [sPos, sNeg]).map QOBDDProjStep.obdd) = true := by
            refine eq_conj_step_valid ?_ ?_ (wellOrdered_qClauseLayeredOBDD π cPos)
              (wellOrdered_qClauseLayeredOBDD π cNeg) (wellOrdered_eqPrimePairXorOBDD N m) fun x hA hB => ?_
            · rw [List.getElem?_map, List.getElem?_append_right (by omega)]; simp [sPos, QOBDDProjStep.obdd]
            · rw [List.getElem?_map, List.getElem?_append_right (by omega)]
              simp [show prev.length + 1 - prev.length = 1 from by omega, sNeg, QOBDDProjStep.obdd]
            · rw [evalOBDD_qClauseLayeredOBDD π cPos x (hcv true true)] at hA
              rw [evalOBDD_qClauseLayeredOBDD π cNeg x (hcv false false)] at hB
              rw [eqPrimePairXorOBDD_eval N m (by omega)]
              have hm0 : m < 4 * (k + 1 + 1) := by omega
              have hm1 : N + m < 4 * (k + 1 + 1) := by omega
              have hm2 : 2 * N + m < 4 * (k + 1 + 1) := by omega
              simp only [cPos, cNeg, QClause.eval, QLit.eval, List.any_cons, List.any_nil,
                Bool.or_false, finToQAssign, hm0, hm1, hm2, ↓reduceDIte] at hA hB
              cases b0 : x ⟨m, by omega⟩ <;> cases b1 : x ⟨N + m, by omega⟩ <;>
                cases b2 : x ⟨2 * N + m, by omega⟩ <;> simp_all
          let newSteps := [sPos, sNeg, sPair]
          have hnew_val : qobddProjStepsValid (eqPrimeQBF N) (4 * N) π
              (prev.map QOBDDProjStep.obdd) newSteps = true := by
            simp only [newSteps, qobddProjStepsValid, Bool.and_eq_true, and_true]
            exact ⟨eq_ax_step_valid hm hmemP, by simpa [List.map_append] using eq_ax_step_valid hm hmemN,
              by simpa [List.map_append] using hPair⟩
          refine ⟨prev ++ newSteps, qobddProjStepsValid_append [] prev newSteps hp_val hnew_val, ?_, ?_,
            by simp [newSteps]; omega⟩
          · intro i hi; by_cases him : i < m
            · obtain ⟨idx, hidx⟩ := hp_pairs i him; dsimp only [obddAt] at hidx ⊢
              exact ⟨idx, by rw [List.map_append, List.getElem?_append_left (hget_lt hidx)]; exact hidx⟩
            · have him' : i = m := (by omega); subst him'; refine ⟨prev.length + 2, ?_⟩
              dsimp only [obddAt]; rw [List.map_append, List.getElem?_append_right (by simp)]
              simp [newSteps, sPair, QOBDDProjStep.obdd]
          · intro s hs; rcases List.mem_append.mp hs with hs1 | hs2
            · exact hp_bnd s hs1
            · simp only [newSteps, List.mem_cons, List.not_mem_nil, or_false] at hs2
              rcases hs2 with rfl | rfl | rfl
              · dsimp only [sPos, QOBDDProjStep.obdd]
                exact ⟨le_trans (width_qClauseLayeredOBDD π cPos) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
              · dsimp only [sNeg, QOBDDProjStep.obdd]
                exact ⟨le_trans (width_qClauseLayeredOBDD π cNeg) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
              · exact ⟨width_eqPrimePairXorOBDD N m, le_of_eq (size_eqPrimePairXorOBDD N m)⟩
    obtain ⟨p1, hp1_val, hp1_pairs, hp1_bnd, hp1_len⟩ := hphase1 N (Nat.le_refl N)
    obtain ⟨idx0, hidx0⟩ := hp1_pairs 0 (by omega)
    let cHead : QClause := [⟨2 * N, true⟩, ⟨3 * N, true⟩]
    have hcHead_vars : ∀ l ∈ cHead, l.var < 4 * N := fun l hl => by
      simp only [cHead, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> dsimp only <;> omega
    have hmHead : cHead ∈ (eqPrimeQBF N).matrix := by
      dsimp only [eqPrimeQBF, cHead]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    let sAxHead : QOBDDProjStep (4 * N) := .axiomClause cHead (qClauseLayeredOBDD π cHead)
    let sMid0 : QOBDDProjStep (4 * N) := .conjImplies idx0 p1.length (eqPrimeChainMidOBDD N 0)
    have hMid0 : sMid0.isValid (eqPrimeQBF N) (4 * N) π ((p1 ++ [sAxHead]).map QOBDDProjStep.obdd) = true := by
      refine eq_conj_step_valid ?_ ?_ (wellOrdered_eqPrimePairXorOBDD N 0)
        (wellOrdered_qClauseLayeredOBDD π cHead) (wellOrdered_eqPrimeScanOBDD N _ _ _ _) fun x hP hH => ?_
      · dsimp only [obddAt] at hidx0; rw [List.map_append, List.getElem?_append_left (hget_lt hidx0), hidx0]
      · rw [List.getElem?_map, List.getElem?_append_right (by omega)]; simp [sAxHead, QOBDDProjStep.obdd]
      · rw [eqPrimePairXorOBDD_eval N 0 (by omega)] at hP
        rw [evalOBDD_qClauseLayeredOBDD π cHead x hcHead_vars] at hH; rw [eqPrimeChainMidOBDD_eval N 0 (by omega)]
        have ht0 : 2 * N < 4 * (k + 1 + 1) := by omega
        have ht1 : 3 * N < 4 * (k + 1 + 1) := by omega
        simp only [cHead, QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
          finToQAssign, ht0, ht1, ↓reduceDIte] at hH
        simp only [Nat.add_zero, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_true] at hP hH
        rcases hP with hne | hft; left; exact ⟨0, Nat.le_refl 0, by omega, hne⟩
        · rcases hH with h2n | he0; rw [hft] at h2n; cases h2n; exact Or.inr (by simpa using he0)
    let p2init := p1 ++ [sAxHead, sMid0]
    have hp2init_val : qobddProjStepsValid (eqPrimeQBF N) (4 * N) π [] p2init = true := by
      refine qobddProjStepsValid_append [] p1 [sAxHead, sMid0] hp1_val ?_
      simp only [qobddProjStepsValid, Bool.and_eq_true, and_true]
      exact ⟨eq_ax_step_valid hm hmHead, by simpa [List.map_append] using hMid0⟩
    have hphase2 : ∀ m ≤ k, ∃ steps : List (QOBDDProjStep (4 * N)),
        qobddProjStepsValid (eqPrimeQBF N) (4 * N) π [] steps = true ∧
        ∃ (hne : steps ≠ []), (steps.getLast hne).obdd = eqPrimeChainMidOBDD N m ∧
        (∀ i < N, ∃ idx, obddAt (steps.map QOBDDProjStep.obdd) idx = some (eqPrimePairXorOBDD N i)) ∧
        (∀ s ∈ steps, obddWidth π s.obdd ≤ 4 ∧ s.obdd.size ≤ 4 * (4 * N + 1)) ∧
        steps.length ≤ p1.length + 2 + 3 * m := by
      intro m; induction m with
      | zero =>
          intro _; refine ⟨p2init, hp2init_val, by simp [p2init],
            by simp [p2init, sMid0, QOBDDProjStep.obdd], ?_, ?_, by simp [p2init]⟩
          · intro i hi; obtain ⟨idx, hidx⟩ := hp1_pairs i hi; dsimp only [obddAt] at hidx ⊢
            exact ⟨idx, by
              dsimp only [p2init]; rw [List.map_append, List.getElem?_append_left (hget_lt hidx)]; exact hidx⟩
          · intro s hs; rcases List.mem_append.mp hs with hs1 | hs2
            · exact hp1_bnd s hs1
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
              rcases hs2 with rfl | rfl
              · dsimp only [sAxHead, QOBDDProjStep.obdd]
                exact ⟨le_trans (width_qClauseLayeredOBDD π cHead) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
              · exact ⟨width_eqPrimeScanOBDD N _ _ _ _, le_of_eq (size_eqPrimeScanOBDD N _ _ _ _)⟩
      | succ m ih =>
          intro hm_le; obtain ⟨prev, hp_val, hp_ne, hp_last, hp_pairs, hp_bnd, hp_len⟩ := ih (by omega)
          have hpos : 0 < prev.length := List.length_pos_of_ne_nil hp_ne
          have hlast_eq : (prev[prev.length - 1]'(by omega)).obdd = eqPrimeChainMidOBDD N m := by
            rw [← List.getLast_eq_getElem hp_ne]; exact hp_last
          obtain ⟨idx_m1, hidx_m1⟩ := hp_pairs (m + 1) (by omega)
          let cLink : QClause := [⟨3 * N + m, false⟩, ⟨2 * N + (m + 1), true⟩, ⟨3 * N + (m + 1), true⟩]
          have hcLink_vars : ∀ l ∈ cLink, l.var < 4 * N := fun l hl => by
            simp only [cLink, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega
          have hmLink : cLink ∈ (eqPrimeQBF N).matrix := by
            dsimp only [eqPrimeQBF, cLink]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩))
          let sLink : QOBDDProjStep (4 * N) := .axiomClause cLink (qClauseLayeredOBDD π cLink)
          let sPost : QOBDDProjStep (4 * N) :=
            .conjImplies (prev.length - 1) prev.length (eqPrimePostLinkOBDD N m false)
          let sMid : QOBDDProjStep (4 * N) :=
            .conjImplies idx_m1 (prev.length + 1) (eqPrimeChainMidOBDD N (m + 1))
          have hPost : sPost.isValid (eqPrimeQBF N) (4 * N) π
              ((prev ++ [sLink]).map QOBDDProjStep.obdd) = true := by
            have hwoM : WellOrderedOBDD π (eqPrimeChainMidOBDD N m) = true :=
              wellOrdered_eqPrimeScanOBDD N _ _ _ _
            refine eq_conj_step_valid ?_ ?_ hwoM (wellOrdered_qClauseLayeredOBDD π cLink)
              (wellOrdered_eqPrimeScanOBDD N _ _ _ _) fun x hM hL => ?_
            · rw [List.getElem?_map, List.getElem?_append_left (by omega),
                List.getElem?_eq_getElem (by omega), Option.map_some, hlast_eq]
            · rw [List.getElem?_map, List.getElem?_append_right (by omega)]; simp [sLink, QOBDDProjStep.obdd]
            · rw [eqPrimeChainMidOBDD_eval N m (by omega)] at hM
              rw [evalOBDD_qClauseLayeredOBDD π cLink x hcLink_vars] at hL
              rw [eqPrimePostLinkOBDD_eval N m (by omega) false]
              have hl0 : 3 * N + m < 4 * (k + 1 + 1) := by omega
              have hl1 : 2 * N + (m + 1) < 4 * (k + 1 + 1) := by omega
              have hl2 : 3 * N + (m + 1) < 4 * (k + 1 + 1) := by omega
              simp only [cLink, QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
                finToQAssign, hl0, hl1, hl2, ↓reduceDIte] at hL
              rcases hM with hpre | he
              · exact Or.inl hpre
              · simp only [Bool.or_eq_true, beq_true] at hL
                rcases hL with hne | ht1 | he1
                · rw [he] at hne; cases hne
                · exact Or.inr (Or.inl ht1)
                · exact Or.inr (Or.inr he1)
          have hMid : sMid.isValid (eqPrimeQBF N) (4 * N) π
              ((prev ++ [sLink, sPost]).map QOBDDProjStep.obdd) = true := by
            have hwoPo : WellOrderedOBDD π (eqPrimePostLinkOBDD N m false) = true :=
              wellOrdered_eqPrimeScanOBDD N _ _ _ _
            refine eq_conj_step_valid ?_ ?_ (wellOrdered_eqPrimePairXorOBDD N (m + 1)) hwoPo
              (wellOrdered_eqPrimeScanOBDD N _ _ _ _) fun x hP hPo => ?_
            · dsimp only [obddAt] at hidx_m1
              rw [List.map_append, List.getElem?_append_left (hget_lt hidx_m1), hidx_m1]
            · rw [List.getElem?_map, List.getElem?_append_right (by omega)]
              simp [show prev.length + 1 - prev.length = 1 from by omega, sPost, QOBDDProjStep.obdd]
            · rw [eqPrimePairXorOBDD_eval N (m + 1) (by omega)] at hP
              rw [eqPrimePostLinkOBDD_eval N m (by omega) false] at hPo
              rw [eqPrimeChainMidOBDD_eval N (m + 1) (by omega)]
              simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_false, Bool.true_and] at hP hPo
              rcases hPo with (⟨j, hjm, hjN, hne⟩ | ht1 | he1)
              · exact Or.inl ⟨j, by omega, hjN, hne⟩
              · rcases hP with hne | hft
                · exact Or.inl ⟨m + 1, Nat.le_refl _, by omega, hne⟩
                · rw [hft] at ht1; cases ht1
              · exact Or.inr he1
          let newSteps := [sLink, sPost, sMid]
          have hnew_val : qobddProjStepsValid (eqPrimeQBF N) (4 * N) π
              (prev.map QOBDDProjStep.obdd) newSteps = true := by
            simp only [newSteps, qobddProjStepsValid, Bool.and_eq_true, and_true]
            exact ⟨eq_ax_step_valid hm hmLink, by simpa [List.map_append] using hPost,
              by simpa [List.map_append] using hMid⟩
          refine ⟨prev ++ newSteps,
            qobddProjStepsValid_append [] prev newSteps hp_val hnew_val, by simp [newSteps], ?_, ?_, ?_,
            by simp only [newSteps, List.length_append, List.length_cons, List.length_nil]; omega⟩
          · simp [newSteps, sMid, QOBDDProjStep.obdd]
          · intro i hi; obtain ⟨idx, hidx⟩ := hp_pairs i hi; dsimp only [obddAt] at hidx ⊢
            exact ⟨idx, by rw [List.map_append, List.getElem?_append_left (hget_lt hidx)]; exact hidx⟩
          · intro s hs; rcases List.mem_append.mp hs with hs1 | hs2
            · exact hp_bnd s hs1
            · simp only [newSteps, List.mem_cons, List.not_mem_nil, or_false] at hs2
              rcases hs2 with rfl | rfl | rfl
              · dsimp only [sLink, QOBDDProjStep.obdd]
                exact ⟨le_trans (width_qClauseLayeredOBDD π cLink) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
              · exact ⟨width_eqPrimeScanOBDD N _ _ _ _, le_of_eq (size_eqPrimeScanOBDD N _ _ _ _)⟩
              · exact ⟨width_eqPrimeScanOBDD N _ _ _ _, le_of_eq (size_eqPrimeScanOBDD N _ _ _ _)⟩
    obtain ⟨p2, hp2_val, hp2_ne, hp2_last, hp2_pairs, hp2_bnd, hp2_len⟩ := hphase2 k (Nat.le_refl k)
    have hp2_pos : 0 < p2.length := List.length_pos_of_ne_nil hp2_ne
    have hp2_last_eq : (p2[p2.length - 1]'(by omega)).obdd = eqPrimeChainMidOBDD N k := by
      rw [← List.getLast_eq_getElem hp2_ne]; exact hp2_last
    obtain ⟨idx_last, hidx_last⟩ := hp2_pairs (k + 1) (by omega)
    let cTail : QClause := [⟨3 * N + k, false⟩, ⟨2 * N + (k + 1), true⟩]
    have hcTail_vars : ∀ l ∈ cTail, l.var < 4 * N := fun l hl => by
      simp only [cTail, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> dsimp only <;> omega
    have hmTail : cTail ∈ (eqPrimeQBF N).matrix := by
      dsimp only [eqPrimeQBF, cTail]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    let sTail : QOBDDProjStep (4 * N) := .axiomClause cTail (qClauseLayeredOBDD π cTail)
    let sPreTF : QOBDDProjStep (4 * N) :=
      .conjImplies (p2.length - 1) p2.length (eqPrimePostLinkOBDD N k true)
    let sTF0 : QOBDDProjStep (4 * N) :=
      .conjImplies idx_last (p2.length + 1) (eqPrimeTailFreeOBDD N N none)
    have hPreTF : sPreTF.isValid (eqPrimeQBF N) (4 * N) π
        ((p2 ++ [sTail]).map QOBDDProjStep.obdd) = true := by
      have hwoM : WellOrderedOBDD π (eqPrimeChainMidOBDD N k) = true :=
        wellOrdered_eqPrimeScanOBDD N _ _ _ _
      refine eq_conj_step_valid ?_ ?_ hwoM (wellOrdered_qClauseLayeredOBDD π cTail)
        (wellOrdered_eqPrimeScanOBDD N _ _ _ _) fun x hM hT => ?_
      · rw [List.getElem?_map, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), Option.map_some, hp2_last_eq]
      · rw [List.getElem?_map, List.getElem?_append_right (by omega)]; simp [sTail, QOBDDProjStep.obdd]
      · rw [eqPrimeChainMidOBDD_eval N k (by omega)] at hM
        rw [evalOBDD_qClauseLayeredOBDD π cTail x hcTail_vars] at hT
        rw [eqPrimePostLinkOBDD_eval N k (by omega) true]
        have hl0 : 3 * N + k < 4 * (k + 1 + 1) := by omega
        have hl1 : 2 * N + (k + 1) < 4 * (k + 1 + 1) := by omega
        simp only [cTail, QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
          finToQAssign, hl0, hl1, ↓reduceDIte, Bool.or_eq_true, beq_true] at hT
        rcases hM with hpre | he
        · exact Or.inl hpre
        · rcases hT with hne | ht1; rw [he] at hne; cases hne; exact Or.inr (Or.inl ht1)
    have hTF0 : sTF0.isValid (eqPrimeQBF N) (4 * N) π
        ((p2 ++ [sTail, sPreTF]).map QOBDDProjStep.obdd) = true := by
      have hwoPo : WellOrderedOBDD π (eqPrimePostLinkOBDD N k true) = true :=
        wellOrdered_eqPrimeScanOBDD N _ _ _ _
      refine eq_conj_step_valid ?_ ?_ (wellOrdered_eqPrimePairXorOBDD N (k + 1)) hwoPo
        (wellOrdered_eqPrimeScanOBDD N _ _ _ _) fun x hP hPo => ?_
      · dsimp only [obddAt] at hidx_last
        rw [List.map_append, List.getElem?_append_left (hget_lt hidx_last), hidx_last]
      · rw [List.getElem?_map, List.getElem?_append_right (by omega)]
        simp [show p2.length + 1 - p2.length = 1 from by omega, sPreTF, QOBDDProjStep.obdd]
      · rw [eqPrimePairXorOBDD_eval N (k + 1) (by omega)] at hP
        rw [eqPrimePostLinkOBDD_eval N k (by omega) true] at hPo; rw [eqPrimeTailFreeOBDD_eval]
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Bool.not_true, Bool.false_and, Bool.false_eq_true, or_false] at hP hPo
        left; rcases hPo with ⟨j, hjk, hjN, hne⟩ | ht1
        · exact ⟨j, by omega, hjN, hne⟩
        · rcases hP with hne | hft; exact ⟨k + 1, by omega, by omega, hne⟩; rw [hft] at ht1; cases ht1
    let p3init := p2 ++ [sTail, sPreTF, sTF0]
    have hp3init_val : qobddProjStepsValid (eqPrimeQBF N) (4 * N) π [] p3init = true := by
      refine qobddProjStepsValid_append [] p2 [sTail, sPreTF, sTF0] hp2_val ?_
      simp only [qobddProjStepsValid, Bool.and_eq_true, and_true]
      exact ⟨eq_ax_step_valid hm hmTail, by simpa [List.map_append] using hPreTF,
        by simpa [List.map_append] using hTF0⟩
    have hphase3 : ∀ rem ≤ N, ∃ steps : List (QOBDDProjStep (4 * N)),
        qobddProjStepsValid (eqPrimeQBF N) (4 * N) π [] steps = true ∧
        ∃ (hne : steps ≠ []), (steps.getLast hne).obdd = eqPrimeTailFreeOBDD N rem none ∧
        (∀ s ∈ steps, obddWidth π s.obdd ≤ 4 ∧ s.obdd.size ≤ 4 * (4 * N + 1)) ∧
        steps.length ≤ p3init.length + 3 * (N - rem) := by
      intro rem hrem_le
      suffices hdown : ∀ t ≤ N, ∃ steps : List (QOBDDProjStep (4 * N)),
          qobddProjStepsValid (eqPrimeQBF N) (4 * N) π [] steps = true ∧
          ∃ (hne : steps ≠ []), (steps.getLast hne).obdd = eqPrimeTailFreeOBDD N (N - t) none ∧
          (∀ s ∈ steps, obddWidth π s.obdd ≤ 4 ∧ s.obdd.size ≤ 4 * (4 * N + 1)) ∧
          steps.length ≤ p3init.length + 3 * t by
        obtain ⟨steps, h1, h2, h3, h4, h5⟩ := hdown (N - rem) (by omega)
        rw [show N - (N - rem) = rem from by omega] at h3; exact ⟨steps, h1, h2, h3, h4, h5⟩
      intro t; induction t with
      | zero =>
          intro _; refine ⟨p3init, hp3init_val, by simp [p3init], ?_, ?_, by omega⟩
          · simp [p3init, sTF0, QOBDDProjStep.obdd]
          · intro s hs; rcases List.mem_append.mp hs with hs1 | hs2
            · exact hp2_bnd s hs1
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
              rcases hs2 with rfl | rfl | rfl
              · dsimp only [sTail, QOBDDProjStep.obdd]
                exact ⟨le_trans (width_qClauseLayeredOBDD π cTail) (by omega), by rw [size_qClauseLayeredOBDD]; omega⟩
              · exact ⟨width_eqPrimeScanOBDD N _ _ _ _, le_of_eq (size_eqPrimeScanOBDD N _ _ _ _)⟩
              · exact ⟨width_eqPrimeScanOBDD N _ _ _ _, le_of_eq (size_eqPrimeScanOBDD N _ _ _ _)⟩
      | succ t ih =>
          intro ht_le; obtain ⟨prev, hp_val, hp_ne, hp_last, hp_bnd, hp_len⟩ := ih (by omega)
          have hpos : 0 < prev.length := List.length_pos_of_ne_nil hp_ne
          let uIdx := N - (t + 1); have hu_lt : uIdx < N := by omega
          have hlast_eq : (prev[prev.length - 1]'(by omega)).obdd =
              eqPrimeTailFreeOBDD N (uIdx + 1) none := by
            rw [← List.getLast_eq_getElem hp_ne, hp_last, show N - t = uIdx + 1 from by omega]
          let s0 : QOBDDProjStep (4 * N) :=
            .univRed (prev.length - 1) (N + uIdx) false (eqPrimeTailFreeOBDD N uIdx (some true))
          let s1 : QOBDDProjStep (4 * N) :=
            .univRed (prev.length - 1) (N + uIdx) true (eqPrimeTailFreeOBDD N uIdx (some false))
          let sC : QOBDDProjStep (4 * N) :=
            .conjImplies prev.length (prev.length + 1) (eqPrimeTailFreeOBDD N uIdx none)
          have hs0_val := eqPrime_univRed_valid hu_lt false hpos hlast_eq
          have hs1_val : s1.isValid (eqPrimeQBF N) (4 * N) π ((prev ++ [s0]).map QOBDDProjStep.obdd) = true := by
            have hbase := eqPrime_univRed_valid hu_lt true hpos hlast_eq
            dsimp only [QOBDDProjStep.isValid, s1, π] at hbase ⊢
            rwa [List.map_append, List.getElem?_append_left (by simp only [List.length_map]; omega)]
          have hC_val : sC.isValid (eqPrimeQBF N) (4 * N) π
              ((prev ++ [s0, s1]).map QOBDDProjStep.obdd) = true := by
            have hwoA : WellOrderedOBDD π (eqPrimeTailFreeOBDD N uIdx (some true)) = true :=
              wellOrdered_eqPrimeScanOBDD N _ _ _ _
            have hwoB : WellOrderedOBDD π (eqPrimeTailFreeOBDD N uIdx (some false)) = true :=
              wellOrdered_eqPrimeScanOBDD N _ _ _ _
            refine eq_conj_step_valid ?_ ?_ hwoA hwoB
              (wellOrdered_eqPrimeScanOBDD N _ _ _ _) fun x hA hB => ?_
            · rw [List.getElem?_map, List.getElem?_append_right (by omega)]; simp [s0, QOBDDProjStep.obdd]
            · rw [List.getElem?_map, List.getElem?_append_right (by omega)]
              simp [show prev.length + 1 - prev.length = 1 from by omega, s1, QOBDDProjStep.obdd]
            · simp only [eqPrimeTailFreeOBDD_eval] at hA hB ⊢
              rcases hA with hA1 | ⟨_, hxT⟩
              · exact Or.inl hA1
              · rcases hB with hB1 | ⟨_, hxF⟩; exact Or.inl hB1; rw [hxT] at hxF; cases hxF
          let newSteps := [s0, s1, sC]
          have hnew_val : qobddProjStepsValid (eqPrimeQBF N) (4 * N) π
              (prev.map QOBDDProjStep.obdd) newSteps = true := by
            simp only [newSteps, qobddProjStepsValid, Bool.and_eq_true, and_true]
            exact ⟨hs0_val, by simpa [List.map_append] using hs1_val, by simpa [List.map_append] using hC_val⟩
          refine ⟨prev ++ newSteps, qobddProjStepsValid_append [] prev newSteps hp_val hnew_val,
            by simp [newSteps], by simp [newSteps, sC, QOBDDProjStep.obdd, uIdx], ?_, by simp [newSteps]; omega⟩
          · intro s hs; rcases List.mem_append.mp hs with hs1 | hs2
            · exact hp_bnd s hs1
            · simp only [newSteps, List.mem_cons, List.not_mem_nil, or_false] at hs2
              rcases hs2 with rfl | rfl | rfl <;>
                exact ⟨width_eqPrimeScanOBDD N _ _ _ _, le_of_eq (size_eqPrimeScanOBDD N _ _ _ _)⟩
    obtain ⟨p3, hp3_val, hp3_ne, hp3_last, hp3_bnd, hp3_len⟩ := hphase3 0 (Nat.zero_le N)
    have hp3_pos : 0 < p3.length := List.length_pos_of_ne_nil hp3_ne
    have hp3_last_eq : (p3[p3.length - 1]'(by omega)).obdd = eqPrimeTailFreeOBDD N 0 none := by
      rw [← List.getLast_eq_getElem hp3_ne]; exact hp3_last
    let stFin : QOBDDProjStep (4 * N) := .conjImplies (p3.length - 1) (p3.length - 1) (OBDD.falseConst (4 * N))
    have hstFin : stFin.isValid (eqPrimeQBF N) (4 * N) π (p3.map QOBDDProjStep.obdd) = true := by
      have hwo0 : WellOrderedOBDD π (eqPrimeTailFreeOBDD N 0 none) = true :=
        wellOrdered_eqPrimeScanOBDD N _ _ _ _
      refine eq_conj_step_valid ?_ ?_ hwo0 hwo0 (wellOrdered_falseConst π) fun x hA _ => ?_
      · rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hp3_last_eq]
      · rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hp3_last_eq]
      · rw [eqPrimeTailFreeOBDD_eval] at hA; dsimp only at hA; rcases hA with ⟨_, _, _⟩ | hf; omega; cases hf
    let stepsAll := p3 ++ [stFin]
    have hvalidAll : qobddProjStepsValid (eqPrimeQBF N) (4 * N) π [] stepsAll = true :=
      qobddProjStepsValid_append [] p3 [stFin] hp3_val (qobddProjStepsValid_single _ stFin hstFin)
    let P : QOBDDProjProof (eqPrimeQBF N) (4 * N) hm π :=
      ⟨stepsAll, hvalidAll, by simp [stepsAll], by simp [stepsAll, stFin, QOBDDProjStep.obdd]⟩
    have hlines : P.lineCount ≤ 12 * N + 6 := by
      dsimp only [QOBDDProjProof.lineCount, P, stepsAll]; dsimp only [p3init] at hp3_len
      simp only [List.length_append, List.length_cons, List.length_nil] at hp2_len hp3_len ⊢; omega
    have hw0 : obddWidth π (OBDD.falseConst (4 * N)) ≤ 4 := by
      have h := obddWidth_le_size π (OBDD.falseConst (4 * N))
      simp only [OBDD.size, OBDD.falseConst, List.length_singleton] at h; dsimp only [OBDD.falseConst]; omega
    have hmaxW : P.maxWidth ≤ 4 := foldr_max_le _ fun w hw => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw; rcases List.mem_append.mp hs with hs1 | hs2
      · exact (hp3_bnd s hs1).1
      · rcases List.mem_singleton.mp hs2 with rfl; exact hw0
    have hsz_step : ∀ s ∈ stepsAll, s.obdd.size ≤ 4 * (4 * N + 1) := fun s hs => by
      rcases List.mem_append.mp hs with hs1 | hs2
      · exact (hp3_bnd s hs1).2
      · rcases List.mem_singleton.mp hs2 with rfl
        dsimp only [stFin, QOBDDProjStep.obdd, OBDD.falseConst, OBDD.size]; rw [List.length_singleton]; omega
    have htot : P.totalSize ≤ 300 * (N + 1) ^ 2 + 1 := by
      dsimp only [QOBDDProjProof.totalSize]
      have hf := list_foldl_size_le (fun s : QOBDDProjStep (4 * N) => s.obdd.size)
        (4 * (4 * N + 1)) stepsAll 0 hsz_step
      rw [Nat.zero_add] at hf; change stepsAll.length ≤ 12 * N + 6 at hlines
      calc stepsAll.foldl (fun acc s => acc + s.obdd.size) 0 ≤ stepsAll.length * (4 * (4 * N + 1)) := hf
        _ ≤ (12 * N + 6) * (4 * (4 * N + 1)) := Nat.mul_le_mul_right _ hlines
        _ ≤ 300 * (N + 1) ^ 2 + 1 := by nlinarith
    exact ⟨hm, P, hmaxW, hlines, htot⟩

/-! ## Section 3: Weak Parity-Gadget Family `QUParity_n` (`quParityQBF n`, §4.2) -/

/-- Prefix `∃ x_0..x_{n-1} ∀ z_0 z_1 ∃ t_0..t_{n-1}` of Mengel–Slivovsky's `QUParity_n` (§4.2). -/
def quParityPrefix (n : Nat) : Prefix :=
  embedExistentialPrefix n ++ [(.univ, n), (.univ, n + 1)] ++
    (List.range n).map fun i => (.exist, n + 2 + i)

/-- Matrix of `quParityQBF n`: running XOR Tseitin chain `t_i = x_0 ⊕ ⋯ ⊕ x_i` (`t_0..t_{n-1}`)
plus the paired universal clauses `t_{n-1} ∨ z_0 ∨ z_1` and `¬t_{n-1} ∨ ¬z_0 ∨ ¬z_1`. -/
def quParityMatrix (n : Nat) : List QClause :=
  if n == 0 then [[]]
  else xorChainClauses (n + 2) n ++
    [[⟨n + 2 + (n - 1), true⟩, ⟨n, true⟩, ⟨n + 1, true⟩],
     [⟨n + 2 + (n - 1), false⟩, ⟨n, false⟩, ⟨n + 1, false⟩]]

private theorem quParityPrefix_vars (n : Nat) :
    (quParityPrefix n).map Prod.snd = List.range (2 * n + 2) := by
  dsimp only [quParityPrefix]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
    prefixVars_embedExistentialPrefix]
  have h1 : List.range n ++ [n, n + 1] = List.range (n + 2) := by
    rw [show [n, n + 1] = [n] ++ [n + 1] from rfl, ← List.append_assoc, ← List.range_succ, ← List.range_succ]
  simp only [Function.comp_def]
  rw [h1, show (fun i => n + 2 + i) = ((n + 2) + ·) from rfl, range_add_map (n + 2) n,
    show n + 2 + n = 2 * n + 2 from by omega]

/-- Closed `Σ_3` `PCNF` for Mengel–Slivovsky's (*SAT* 2021, §4.2) `QUParity_n` family. -/
def quParityQBF (n : Nat) : PCNF where
  qprefix := quParityPrefix n
  matrix := quParityMatrix n
  wf_prefix := by rw [quParityPrefix_vars n]; exact List.nodup_range
  wf_matrix := by
    intro c hc l hl; rw [quParityPrefix_vars n, List.mem_range]
    by_cases hn0 : n = 0
    · subst hn0; simp only [quParityMatrix, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hc
      subst hc; cases hl
    · have hnb : (n == 0) = false := beq_false_of_ne hn0
      simp only [quParityMatrix, hnb, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with hxor | rfl | rfl
      · simp only [xorChainClauses, hnb, Bool.false_eq_true, ↓reduceIte] at hxor
        rcases List.mem_append.mp hxor with heq | hflat
        · simp only [eqGateClauses, List.mem_cons, List.not_mem_nil, or_false] at heq
          rcases heq with rfl | rfl <;>
            { simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> dsimp only <;> omega }
        · obtain ⟨k, hk_r, hk_c⟩ := List.mem_flatMap.mp hflat; have hk := List.mem_range.mp hk_r
          simp only [xorGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hk_c
          rcases hk_c with rfl | rfl | rfl | rfl <;>
            { simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega }
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega

private theorem evalMatrix_xorChainClauses {baseT n : Nat} (hn : 1 ≤ n) (a : QAssign) :
    evalMatrix (xorChainClauses baseT n) a = true ↔
      ∀ m < n, a (baseT + m) = parityWord ((List.range (m + 1)).map a) := by
  have heqG : ∀ v1 v2, evalMatrix (eqGateClauses v1 v2) a = true ↔ a v2 = a v1 := fun v1 v2 => by
    simp only [evalMatrix, eqGateClauses, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
    cases a v1 <;> cases a v2 <;> decide
  have hxorG : ∀ p c t, evalMatrix (xorGateClauses p c t) a = true ↔ a t = xor (a p) (a c) := fun p c t => by
    simp only [evalMatrix, xorGateClauses, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
    cases a p <;> cases a c <;> cases a t <;> decide
  have hstep : ∀ k : Nat, parityWord ((List.range (k + 1)).map a) =
      xor (parityWord ((List.range k).map a)) (a k) := fun k => by
    rw [List.range_succ, List.map_append, List.map_singleton, parityWord_append,
      parityWord_cons, parityWord_nil, Bool.xor_false]
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append,
    Bool.and_eq_true, heqG, evalMatrix_flatMap_eq_true, List.mem_range, hxorG]
  constructor
  · rintro ⟨h0, hs⟩ m hm; induction m with
    | zero =>
        rw [Nat.add_zero, h0, List.range_one, List.map_singleton,
          parityWord_cons, parityWord_nil, Bool.xor_false]
    | succ k ih =>
        rw [show baseT + (k + 1) = baseT + k + 1 from by omega, hs k (by omega), ih (by omega), ← hstep]
  · intro hall; refine ⟨?_, fun k hk => ?_⟩
    · simpa [parityWord_cons, parityWord_nil, Bool.xor_false] using hall 0 hn
    · have hk1 := hall (k + 1) (by omega); have hk0 := hall k (by omega)
      rw [show baseT + (k + 1) = baseT + k + 1 from by omega, hstep (k + 1), ← hk0] at hk1
      exact hk1

private theorem quParity_split_props (n : Nat) :
    (∀ i < n, quantOf (quParityQBF n).qprefix i = some .exist ∧
      levelOf (quParityQBF n).qprefix i = i) ∧
    (quantOf (quParityQBF n).qprefix n = some .univ ∧
      levelOf (quParityQBF n).qprefix n = n) ∧
    (quantOf (quParityQBF n).qprefix (n + 1) = some .univ ∧
      levelOf (quParityQBF n).qprefix (n + 1) = n + 1) ∧
    (∀ i < n, quantOf (quParityQBF n).qprefix (n + 2 + i) = some .exist ∧
      levelOf (quParityQBF n).qprefix (n + 2 + i) = n + 2 + i) := by
  have hnd := (quParityQBF n).wf_prefix
  have hvars : prefixVars (quParityQBF n).qprefix = List.range (2 * n + 2) := quParityPrefix_vars n
  have hmem_q : ∀ q v, (q, v) ∈ (quParityQBF n).qprefix → quantOf (quParityQBF n).qprefix v = some q := by
    have haux : ∀ Q : Prefix, (Q.map Prod.snd).Nodup → ∀ q v, (q, v) ∈ Q → quantOf Q v = some q := by
      intro Q hQ q v hm; induction Q with
      | nil => cases hm
      | cons hd tl ih =>
          obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hQ; rcases hd with ⟨q0, w0⟩
          rcases List.mem_cons.mp hm with hh | ht
          · cases hh; simp [quantOf]
          · have hne : v ≠ w0 := fun h => hnin (h ▸ List.mem_map.mpr ⟨(q, v), ht, rfl⟩)
            simpa [quantOf, hne] using ih htl ht
    exact haux (quParityQBF n).qprefix hnd
  refine ⟨fun i hi => ⟨hmem_q .exist i ?_, levelOf_of_prefixVars_range hvars (by omega)⟩,
    ⟨hmem_q .univ n ?_, levelOf_of_prefixVars_range hvars (by omega)⟩,
    ⟨hmem_q .univ (n + 1) ?_, levelOf_of_prefixVars_range hvars (by omega)⟩,
    fun i hi => ⟨hmem_q .exist (n + 2 + i) ?_, levelOf_of_prefixVars_range hvars (by omega)⟩⟩
  · exact List.mem_append_left _ (List.mem_append_left _
      (by simp only [embedExistentialPrefix, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- **`quParityQBF n` is false** for every `n : Nat`, witnessed by `z_0 = z_1 = ⊕_{i<n} x_i`. -/
theorem quParityQBF_false (n : Nat) : evalPCNF (quParityQBF n) = false := by
  obtain ⟨hqX, hqn, hqn1, _⟩ := quParity_split_props n
  let S : UnivStrategy (quParityQBF n) := {
    resp := fun _ e => parityWord ((List.range n).map e)
    respects_prefix := fun u hu a₁ a₂ hag => by
      have hvars := quParityPrefix_vars n
      have hlu : levelOf (quParityQBF n).qprefix u = u := by
        have hm := mem_vars_of_quantOf_eq_some hu
        change u ∈ (quParityPrefix n).map Prod.snd at hm
        rw [quParityPrefix_vars n, List.mem_range] at hm
        exact levelOf_of_prefixVars_range hvars hm
      have hu_ge : n ≤ u := by
        by_contra hlt
        have hlt' : u < n := Nat.lt_of_not_le hlt
        rw [(hqX u hlt').1] at hu; cases hu
      exact congrArg parityWord (List.map_congr_left fun i hi => by
        have hi_lt := List.mem_range.mp hi
        exact hag i (hqX i hi_lt).1 (by rw [hlu, (hqX i hi_lt).2]; omega))
  }
  refine (evalPCNF_eq_false_iff_exists_strategy (quParityQBF n)).mpr ⟨S, fun e => ?_⟩
  rcases n with _ | k
  · simp [quParityQBF, quParityMatrix, evalMatrix, QClause.eval]
  · let N := k + 1
    let A := S.playAssign e
    have hA_X : ∀ i < N, A i = e i := fun i hi => by
      dsimp only [A, UnivStrategy.playAssign]; rw [(hqX i hi).1]; rfl
    have hA_Z0 : A N = parityWord ((List.range N).map e) := by
      dsimp only [A, UnivStrategy.playAssign, S]; rw [hqn.1]; rfl
    have hA_Z1 : A (N + 1) = parityWord ((List.range N).map e) := by
      dsimp only [A, UnivStrategy.playAssign, S]; rw [hqn1.1]; rfl
    cases hm : evalMatrix (quParityQBF N).matrix A
    · rfl
    · exfalso
      have hn0 : (N == 0) = false := beq_false_of_ne (by omega)
      dsimp only [quParityQBF, quParityMatrix] at hm
      simp only [hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append, Bool.and_eq_true] at hm
      obtain ⟨hxor, hbot⟩ := hm
      have ht_last : A (N + 2 + (N - 1)) = parityWord ((List.range N).map A) := by
        have ht := (evalMatrix_xorChainClauses (baseT := N + 2) (n := N) (by omega) A).mp hxor
          (N - 1) (by omega)
        simpa [show N - 1 + 1 = N from by omega] using ht
      have hpar_eq : parityWord ((List.range N).map A) = parityWord ((List.range N).map e) :=
        congrArg parityWord (List.map_congr_left fun i hi => hA_X i (List.mem_range.mp hi))
      rw [hpar_eq] at ht_last
      simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil, List.any_cons,
        List.any_nil, Bool.or_false, Bool.and_true, ht_last, hA_Z0, hA_Z1] at hbot
      cases hpw : parityWord ((List.range N).map e) <;> simp [hpw] at hbot

/-- **Unique Winning Strategy on `quParityQBF n` (§4.2):**
Every winning countermodel strategy `S` for `quParityQBF n` (`1 ≤ n`) is uniquely forced to set
both universal variables `z_0 = n` and `z_1 = n + 1` equal to `⊕_{i < n} e i`. -/
theorem quParityQBF_unique_winning_strategy {n : Nat} (hn : 1 ≤ n)
    (S : UnivStrategy (quParityQBF n)) (hS : S.falsifies) (e : QAssign) :
    S.resp n e = parityWord ((List.range n).map e) ∧
    S.resp (n + 1) e = parityWord ((List.range n).map e) := by
  obtain ⟨hqX, hqn, hqn1, hqT⟩ := quParity_split_props n
  let e' : QAssign := fun v =>
    if v < n then e v
    else if n + 2 ≤ v then parityWord ((List.range (v - (n + 2) + 1)).map e)
    else false
  have hag0 : S.resp n e' = S.resp n e := by
    refine S.respects_prefix n hqn.1 e' e fun x hqx hlt => ?_
    have hx_lt : x < n := by
      have hm := mem_vars_of_quantOf_eq_some hqx
      change x ∈ (quParityPrefix n).map Prod.snd at hm
      rw [quParityPrefix_vars n, List.mem_range] at hm
      rw [show levelOf (quParityQBF n).qprefix x = x from
          levelOf_of_prefixVars_range (quParityPrefix_vars n) hm, hqn.2] at hlt
      exact hlt
    dsimp only [e']; simp [hx_lt]
  have hag1 : S.resp (n + 1) e' = S.resp (n + 1) e := by
    refine S.respects_prefix (n + 1) hqn1.1 e' e fun x hqx hlt => ?_
    have hx_lt : x < n := by
      have hm := mem_vars_of_quantOf_eq_some hqx
      change x ∈ (quParityPrefix n).map Prod.snd at hm
      rw [quParityPrefix_vars n, List.mem_range] at hm
      rw [show levelOf (quParityQBF n).qprefix x = x from
          levelOf_of_prefixVars_range (quParityPrefix_vars n) hm, hqn1.2] at hlt
      by_contra hge
      have hge' : n ≤ x := Nat.le_of_not_lt hge
      have hxn : x = n := by omega
      subst hxn; rw [hqn.1] at hqx; cases hqx
    dsimp only [e']; simp [hx_lt]
  let A := S.playAssign e'
  have hA_X : ∀ i < n, A i = e i := fun i hi => by
    dsimp only [A, UnivStrategy.playAssign]; rw [(hqX i hi).1]; dsimp only [e']; simp [hi]
  have hA_Z0 : A n = S.resp n e := by
    dsimp only [A, UnivStrategy.playAssign]; rw [hqn.1]; exact hag0
  have hA_Z1 : A (n + 1) = S.resp (n + 1) e := by
    dsimp only [A, UnivStrategy.playAssign]; rw [hqn1.1]; exact hag1
  have hA_T : ∀ m < n, A (n + 2 + m) = parityWord ((List.range (m + 1)).map A) := by
    intro m hm
    dsimp only [A, UnivStrategy.playAssign]; rw [(hqT m hm).1]; dsimp only [e']
    simp only [show ¬(n + 2 + m < n) from by omega, show n + 2 ≤ n + 2 + m from by omega, ↓reduceIte]
    rw [show n + 2 + m - (n + 2) + 1 = m + 1 from by omega]
    exact congrArg parityWord
      (List.map_congr_left fun i hi => (hA_X i (by have := List.mem_range.mp hi; omega)).symm)
  have hxor : evalMatrix (xorChainClauses (n + 2) n) A = true :=
    (evalMatrix_xorChainClauses (baseT := n + 2) (n := n) hn A).mpr hA_T
  have ht_last : A (n + 2 + (n - 1)) = parityWord ((List.range n).map e) := by
    rw [hA_T (n - 1) (by omega), show n - 1 + 1 = n from by omega]
    exact congrArg parityWord (List.map_congr_left fun i hi => hA_X i (List.mem_range.mp hi))
  have hf := hS e'
  change evalMatrix (quParityQBF n).matrix A = false at hf
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  dsimp only [quParityQBF, quParityMatrix] at hf
  simp only [hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append, hxor, Bool.true_and] at hf
  simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.and_true, ht_last, hA_Z0, hA_Z1] at hf
  cases hpw : parityWord ((List.range n).map e) <;>
    cases hz0 : S.resp n e <;> cases hz1 : S.resp (n + 1) e <;>
    simp [hpw, hz0, hz1] at hf <;> exact ⟨rfl, rfl⟩

/-! ## Section 4: Mengel–Slivovsky Theorems 3 & 5 -/

/-- **Theorem 3 (`ms21_theorem3_quRes_strictly_weaker_obddProj`, Mengel–Slivovsky *SAT* 2021):**
`QU-Res ⊊_p OBDD(∧, ∃, ∀)` across all fixed variable orders:
1. For every `Φ : PCNF`, bound `m ≥ pcnfVarBound Φ`, and variable order `π`, every `QUResProof Φ`
   simulates into `QOBDDProjProof Φ m hm π` in `≤ 6 * (m + 1)^2 * P.size + 1` OBDD size.
2. No polynomial-size `QU-Res` (nor `Q-Res`) refutation family exists for `equalityQBF n` or
   `eqPrimeQBF n` (`2 ^ n ≤ P.size`), whereas `QOBDDProjProof` refutes both in `O(n ^ 2)` total
   OBDD size and width `≤ 4` (`obddProj_equalityQBF_poly_refutation`,
   `obddProj_eqPrimeQBF_poly_refutation`). -/
theorem ms21_theorem3_quRes_strictly_weaker_obddProj :
    (∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m))
      (P : QUResProof Φ),
      ∃ Q : QOBDDProjProof Φ m hm π,
        Q.totalSize ≤ 6 * (m + 1) ^ 2 * P.size + 1 ∧ Q.lineCount ≤ (m + 2) * P.size + 1) ∧
    (∀ n : Nat, ∃ (hm : pcnfVarBound (equalityQBF n) ≤ 3 * n)
      (P : QOBDDProjProof (equalityQBF n) (3 * n) hm (eqInterleaveOrder n)),
      P.maxWidth ≤ 4 ∧ P.lineCount ≤ 9 * n + 5 ∧ P.totalSize ≤ 108 * (n + 1) ^ 2 + 1) ∧
    (∀ (A k : Nat) (P : (n : Nat) → QUResProof (equalityQBF n)),
      ¬ (∀ n : Nat, (P n).size ≤ A * (n + 2) ^ k)) ∧
    (∀ n : Nat, ∃ (hm : pcnfVarBound (eqPrimeQBF n) ≤ 4 * n)
      (P : QOBDDProjProof (eqPrimeQBF n) (4 * n) hm (eqPrimeInterleaveOrder n)),
      P.maxWidth ≤ 4 ∧ P.lineCount ≤ 12 * n + 6 ∧ P.totalSize ≤ 300 * (n + 1) ^ 2 + 1) ∧
    (∀ (A k : Nat) (P : (n : Nat) → QUResProof (eqPrimeQBF n)),
      ¬ (∀ n : Nat, (P n).size ≤ A * (n + 2) ^ k)) := by
  refine ⟨fun Φ m hm π P => let res := obddProj_p_simulates_quRes Φ hm π P; ⟨res.1, res.2⟩,
    obddProj_equalityQBF_poly_refutation,
    fun A k P => exp_two_not_poly A k (fun n => (P n).size)
      (fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).2.1 (P n)),
    obddProj_eqPrimeQBF_poly_refutation,
    fun A k P => exp_two_not_poly A k (fun n => (P n).size)
      (fun n => (eqPrimeQBF_exp_lb_all_qres_and_exp n).2.1 (P n))⟩

/-- **Theorem 5 (`ms21_theorem5_irCalc_not_simulates_obddProj`, Mengel–Slivovsky *SAT* 2021):**
Neither `IR-calc` nor `∀Exp+Res` `p`-simulates `OBDD(∧, ∃, ∀)`, witnessed constructively by
both `equalityQBF n` and bounded-clause `eqPrimeQBF n`:
1. `QOBDDProjProof` refutes `equalityQBF n` in width `≤ 4` and size `≤ 108 * (n + 1)^2 + 1`
   and refutes `eqPrimeQBF n` in width `≤ 4` and size `≤ 300 * (n + 1)^2 + 1`.
2. Neither `IR-calc` nor `∀Exp+Res` admits any polynomial-size refutation family for either
   `equalityQBF n` or `eqPrimeQBF n` (`2 ^ n` lower bounds). -/
theorem ms21_theorem5_irCalc_not_simulates_obddProj :
    ((∀ n : Nat, ∃ (hm : pcnfVarBound (equalityQBF n) ≤ 3 * n)
        (P : QOBDDProjProof (equalityQBF n) (3 * n) hm (eqInterleaveOrder n)),
        P.maxWidth ≤ 4 ∧ P.lineCount ≤ 9 * n + 5 ∧ P.totalSize ≤ 108 * (n + 1) ^ 2 + 1) ∧
      (∀ (A k : Nat) (π : (n : Nat) → IRCalcProof (equalityQBF n)),
        ¬ (∀ n : Nat, (π n).size ≤ A * (n + 2) ^ k)) ∧
      (∀ (A k : Nat) (π : (n : Nat) → ForallExpResProof (equalityQBF n)),
        ¬ (∀ n : Nat, (π n).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ n : Nat, ∃ (hm : pcnfVarBound (eqPrimeQBF n) ≤ 4 * n)
        (P : QOBDDProjProof (eqPrimeQBF n) (4 * n) hm (eqPrimeInterleaveOrder n)),
        P.maxWidth ≤ 4 ∧ P.lineCount ≤ 12 * n + 6 ∧ P.totalSize ≤ 300 * (n + 1) ^ 2 + 1) ∧
      (∀ (A k : Nat) (π : (n : Nat) → IRCalcProof (eqPrimeQBF n)),
        ¬ (∀ n : Nat, (π n).size ≤ A * (n + 2) ^ k)) ∧
      (∀ (A k : Nat) (π : (n : Nat) → ForallExpResProof (eqPrimeQBF n)),
        ¬ (∀ n : Nat, (π n).size ≤ A * (n + 2) ^ k))) := by
  refine ⟨⟨obddProj_equalityQBF_poly_refutation,
      fun A k π => exp_two_not_poly A k (fun n => (π n).size)
        (fun n => irCalc_equalityQBF_exp_lower_bound n (π n)),
      fun A k π => exp_two_not_poly A k (fun n => (π n).size)
        (fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).2.2.1 (π n))⟩,
    ⟨obddProj_eqPrimeQBF_poly_refutation,
      fun A k π => exp_two_not_poly A k (fun n => (π n).size)
        (fun n => irCalc_eqPrimeQBF_exp_lower_bound n (π n)),
      fun A k π => exp_two_not_poly A k (fun n => (π n).size)
        (fun n => (eqPrimeQBF_exp_lb_all_qres_and_exp n).2.2.1 (π n))⟩⟩

end PNP.MS21EqualitySeparationTheorem

