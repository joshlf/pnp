/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDK20NondetDecisionTreeSimTheorem

/-!
# Depth-2 LK Equivalence with Nondeterministic Decision-Tree Sequents (`LNDT ≡_p 2-LK`)

Formalizes Theorem 4.9 of Buss, Das, and Knop (*CSL 2020*, LIPIcs Vol. 152, pp. 12:1–12:17,
https://doi.org/10.4230/LIPIcs.CSL.2020.12 ):

1. **Section 1 — `LNDT ≤_p 2-LK` and `Tree-LNDT ≤_p Tree-2-LK`:**
   Translates normal-form `NDTForm` formulas to DNF `BDKLKForm` formulas (`ndtNFToDNF`) by mapping
   each decision-tree leaf `D` to `lkOrList (dtTms D)`, simulates every `decL` / `decR` rule via
   3 cuts against 4 cut-free `Tree-2-LK` decision-tree gadgets (`tree2LK_decR_left`,
   `tree2LK_decR_right`, `tree2LK_decL_left`, `tree2LK_decL_right`) using each premise once, and
   bridges CNF refutation sequents via `tree2LK_clause_to_dtDisj`.
2. **Section 2 — `2-LK ≤_p LNDT` and `Tree-2-LK ≤_p Tree-LNDT`:**
   Translates depth-2 `BDKLKForm` sequents to normal-form `NDTForm` sequents (`seq2LKToNDT`) by
   keeping DNF formulas on their side via `dnfToNDT` and moving non-DNF CNF formulas to the
   opposite side as `dnfToNDT A.neg`. Term conjunctions reuse `depth1ToDT_gadgets` (Proposition
   3.4) lifted via `TreeLDT.toTreeLNDT`; CNF conjunctions use `treeLNDT_depth1_flip` cuts plus
   `orR` / `orL`, using each premise once.
3. **Section 3 — `CNFProofSystem` Packaging & Theorem 4.9 Master Theorems:**
   Exports `lk2CNFSystem`, `treeLK2CNFSystem`, and all four `PSimulates` theorems:
   `lk2_p_simulates_lndt`, `treeLK2_p_simulates_treeLNDT`, `lndt_p_simulates_lk2`, and
   `treeLNDT_p_simulates_treeLK2`.
-/

set_option autoImplicit false

namespace PNP.BDK20Depth2LKSimTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates length_lt_cnfSize)
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20Depth1LKSimTheorem
open PNP.BDK20LNDTNormalFormTheorem
open PNP.BDK20NondetDecisionTreeSimTheorem

local macro "sub_lk" : tactic =>
  `(tactic| (intro _ h
             try dsimp +zetaDelta only [TreeBDKLK.sequent, TreeLNDT.sequent] at h ⊢
             try simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
             try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_eq : _ = _ := h; clear h; subst h_eq)
             all_goals first
               | exact False.elim ‹_›
               | exact rfl
               | assumption
               | exact Or.inl rfl
               | exact Or.inr rfl
               | exact Or.inr (Or.inl rfl)
               | exact Or.inr (Or.inr rfl)
               | exact Or.inr (Or.inr (Or.inl rfl))
               | exact Or.inr (Or.inr (Or.inr rfl))
               | (apply Or.inr; assumption)
               | (apply Or.inr; apply Or.inr; assumption)))

private theorem mem_sz_le_sum {α : Type} (f : α → Nat) {x : α} {xs : List α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := ih hx'; omega

private theorem add_pow_le {a b k : Nat} (hk : 1 ≤ k) : a ^ k + b ^ k ≤ (a + b) ^ k := by
  cases k with
  | zero => omega
  | succ m =>
      have h1 : a ^ (m + 1) ≤ a * (a + b) ^ m :=
        by rw [Nat.pow_succ']; exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) m)
      have h2 : b ^ (m + 1) ≤ b * (a + b) ^ m :=
        by rw [Nat.pow_succ']; exact Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) m)
      have h3 : (a + b) ^ (m + 1) = a * (a + b) ^ m + b * (a + b) ^ m := by
        rw [Nat.pow_succ', Nat.add_mul]
      omega

private theorem add3_pow_le {a b c k : Nat} (hk : 1 ≤ k) :
    a ^ k + b ^ k + c ^ k ≤ (a + b + c) ^ k :=
  Nat.le_trans (Nat.add_le_add_right (add_pow_le hk) _) (add_pow_le hk)

private theorem le_cube {x : Nat} (hx : 1 ≤ x) : x ≤ x ^ 3 := by
  simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 3)

private theorem sq_le_cube {x : Nat} (hx : 1 ≤ x) : x ^ 2 ≤ x ^ 3 :=
  Nat.pow_le_pow_right hx (by decide)

private theorem dec_poly4_arith {S c m : Nat} (hS : 1 ≤ S) (d e : Nat)
    (hm : m ≤ S * (c * S ^ 3 + 8 * S ^ 2 + 2)) :
    m + d * S ^ 2 + e ≤ (c + 10 + d + e) * S ^ 4 := by
  have hS4 : S * (c * S ^ 3 + 8 * S ^ 2 + 2) = c * S ^ 4 + 8 * S ^ 3 + 2 * S := by ring
  have h34 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS (by decide)
  have h24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS (by decide)
  have h14 : S ≤ S ^ 4 := by simpa using Nat.pow_le_pow_right hS (by decide : 1 ≤ 4)
  have h04 : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS
  have hd : d * S ^ 2 ≤ d * S ^ 4 := Nat.mul_le_mul_left d h24
  have he : e ≤ e * S ^ 4 := Nat.le_mul_of_pos_right e h04
  simp only [Nat.add_mul]; omega

private theorem isDepth2_atom {n : Nat} (p : Lit n) : (BDKLKForm.atom p).isDepth2 = true := rfl

private theorem map_sub {α β : Type} (f : α → β) {xs ys : List α} (h : ∀ x ∈ xs, x ∈ ys) :
    ∀ y ∈ xs.map f, y ∈ ys.map f := fun _ hy => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact List.mem_map_of_mem (h x hx)

private theorem map_cons_sub {α β : Type} (f : α → β) {a : α} {xs ys : List α}
    (h : ∀ x ∈ xs, x ∈ a :: ys) : ∀ y ∈ xs.map f, y ∈ f a :: ys.map f := fun _ hy => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rcases List.mem_cons.mp (h x hx) with rfl | hys
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hys)

private theorem bdkLK_neg_neg {n : Nat} : ∀ A : BDKLKForm n, A.neg.neg = A
  | .const b => by cases b <;> rfl
  | .atom p => by simp [BDKLKForm.neg, negLit_negLit]
  | .and A B => by simp [BDKLKForm.neg, bdkLK_neg_neg A, bdkLK_neg_neg B]
  | .or A B => by simp [BDKLKForm.neg, bdkLK_neg_neg A, bdkLK_neg_neg B]

private theorem isDNF_of_isTerm {n : Nat} :
    ∀ A : BDKLKForm n, A.isTerm = true → A.isDNF = true
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .and _ _, h => h
  | .or _ _, h => by cases h

private theorem isDNF_of_isClause {n : Nat} :
    ∀ A : BDKLKForm n, A.isClause = true → A.isDNF = true
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .or A B, h => by
      simp only [BDKLKForm.isClause, BDKLKForm.isDNF, Bool.and_eq_true] at h ⊢
      exact ⟨isDNF_of_isClause A h.1, isDNF_of_isClause B h.2⟩
  | .and _ _, h => by cases h

private theorem isDepth2_of_isDNF {n : Nat} {A : BDKLKForm n} (h : A.isDNF = true) :
    A.isDepth2 = true := by
  simp [BDKLKForm.isDepth2, h]

private theorem isDepth2_of_isCNF {n : Nat} {A : BDKLKForm n} (h : A.isCNF = true) :
    A.isDepth2 = true := by
  simp [BDKLKForm.isDepth2, h]

private theorem isDepth1_of_isDNF_isCNF {n : Nat} :
    ∀ A : BDKLKForm n, A.isDNF = true → A.isCNF = true → A.isDepth1 = true
  | .const _, _, _ => rfl
  | .atom _, _, _ => rfl
  | .or _ _, _, hc => by simp [BDKLKForm.isDepth1, show (BDKLKForm.or _ _).isClause = true from hc]
  | .and _ _, hd, _ => by simp [BDKLKForm.isDepth1, show (BDKLKForm.and _ _).isTerm = true from hd]

private theorem isDNF_lkOrList {n : Nat} :
    ∀ ts : List (BDKLKForm n), (∀ T ∈ ts, T.isTerm = true) → (lkOrList ts).isDNF = true
  | [], _ => rfl
  | [T], h => isDNF_of_isTerm T (h T List.mem_cons_self)
  | T :: T' :: rest, h => by
      simp only [lkOrList, BDKLKForm.isDNF, Bool.and_eq_true]
      exact ⟨isDNF_of_isTerm T (h T List.mem_cons_self),
        isDNF_lkOrList (T' :: rest) (fun X hX => h X (List.mem_cons_of_mem _ hX))⟩

private theorem size_lkOrList_le {n : Nat} :
    ∀ ts : List (BDKLKForm n),
      (lkOrList ts).size ≤ (ts.map BDKLKForm.size).sum + ts.length + 1
  | [] => by simp [lkOrList, BDKLKForm.size]
  | [T] => by simp [lkOrList]; omega
  | T :: T' :: rest => by
      have ih := size_lkOrList_le (T' :: rest)
      simp only [lkOrList, BDKLKForm.size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

private theorem size_lkOrList_tail_le {n : Nat} (T : BDKLKForm n) (T' : BDKLKForm n)
    (rest : List (BDKLKForm n)) :
    (lkOrList (T' :: rest)).size ≤ (lkOrList (T :: T' :: rest)).size := by
  simp only [lkOrList, BDKLKForm.size]; omega

private theorem dt_orList_size_le {n : Nat} {D : DTForm n} {S : Nat} (hS : D.size ≤ S) :
    (lkOrList (dtTms D)).size ≤ 4 * S ^ 2 := by
  have h1 := size_lkOrList_le (dtTms D); have h2 := dtTms_sum_le D
  have h3 := (dtTms_bounds D).1; have hpos := D.size_pos; nlinarith

private theorem ndtToDT_size_le {n : Nat} :
    ∀ A : NDTForm n, (ndtToDT A).size ≤ A.size
  | .const _ => Nat.le_refl _
  | .atom _ => Nat.le_refl _
  | .ite lo _ hi => by
      have h1 := ndtToDT_size_le lo; have h2 := ndtToDT_size_le hi
      simp only [ndtToDT, DTForm.size, NDTForm.size]; omega
  | .or A B => by
      have h1 := ndtToDT_size_le A
      simp only [ndtToDT, NDTForm.size]; omega

private theorem ndtToDT_toNDT_eq {n : Nat} : ∀ D : DTForm n, ndtToDT D.toNDT = D
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo p hi => by
      simp [DTForm.toNDT, ndtToDT, ndtToDT_toNDT_eq lo, ndtToDT_toNDT_eq hi]

/-! ## Section 1: `LNDT ≤_p 2-LK` and `Tree-LNDT ≤_p Tree-2-LK` -/

/-- Translate a normal-form `NDTForm` to a DNF `BDKLKForm`: preserve top-level disjunctions and
convert each decision-tree leaf `D` to its term disjunction `lkOrList (dtTms D)`. -/
def ndtNFToDNF {n : Nat} : NDTForm n → BDKLKForm n
  | .or A B => .or (ndtNFToDNF A) (ndtNFToDNF B)
  | A => lkOrList (dtTms (ndtToDT A))

/-- Every image of `ndtNFToDNF` is a DNF formula. -/
theorem ndtNFToDNF_isDNF {n : Nat} : ∀ A : NDTForm n, (ndtNFToDNF A).isDNF = true
  | .const b => by cases b <;> rfl
  | .atom _ => rfl
  | .ite lo p hi => isDNF_lkOrList _ (dtTms_isTerm _)
  | .or A B => by
      simp only [ndtNFToDNF, BDKLKForm.isDNF, Bool.and_eq_true]
      exact ⟨ndtNFToDNF_isDNF A, ndtNFToDNF_isDNF B⟩

/-- Every image of `ndtNFToDNF` is a depth-2 formula. -/
theorem ndtNFToDNF_isDepth2 {n : Nat} (A : NDTForm n) : (ndtNFToDNF A).isDepth2 = true :=
  isDepth2_of_isDNF (ndtNFToDNF_isDNF A)

/-- `ndtNFToDNF` fixes literals. -/
theorem ndtNFToDNF_atom {n : Nat} (p : Lit n) : ndtNFToDNF (.atom p) = .atom p := rfl

/-- `ndtNFToDNF` fixes Boolean constants. -/
theorem ndtNFToDNF_const {n : Nat} (b : Bool) :
    ndtNFToDNF (.const b : NDTForm n) = .const b := by
  cases b <;> rfl

/-- On any embedded decision tree `D.toNDT`, `ndtNFToDNF` yields `lkOrList (dtTms D)`. -/
theorem ndtNFToDNF_toNDT {n : Nat} (D : DTForm n) :
    ndtNFToDNF D.toNDT = lkOrList (dtTms D) := by
  cases D with
  | const b => cases b <;> rfl
  | atom p => rfl
  | ite lo p hi =>
      simp only [DTForm.toNDT, ndtNFToDNF, ndtToDT, ndtToDT_toNDT_eq]

/-- On any `isDT = true` formula `A`, `ndtNFToDNF A = lkOrList (dtTms (ndtToDT A))`. -/
theorem ndtNFToDNF_of_isDT {n : Nat} :
    ∀ A : NDTForm n, A.isDT = true → ndtNFToDNF A = lkOrList (dtTms (ndtToDT A))
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ite _ _ _, _ => rfl
  | .or _ _, h => by cases h

/-- Quadratic size bound `(ndtNFToDNF A).size ≤ 4 * A.size ^ 2`. -/
theorem ndtNFToDNF_size_le {n : Nat} : ∀ A : NDTForm n, (ndtNFToDNF A).size ≤ 4 * A.size ^ 2
  | .const b => by rw [ndtNFToDNF_const]; simp [BDKLKForm.size, NDTForm.size]
  | .atom _ => by simp [ndtNFToDNF, ndtToDT, dtTms, lkOrList, BDKLKForm.size, NDTForm.size]
  | .ite lo p hi => by
      have h1 := size_lkOrList_le (dtTms (ndtToDT (.ite lo p hi)))
      have h2 := dtTms_sum_le (ndtToDT (.ite lo p hi))
      have h3 := (dtTms_bounds (ndtToDT (.ite lo p hi))).1
      have h4 := ndtToDT_size_le (.ite lo p hi)
      have hpos := (ndtToDT (.ite lo p hi)).size_pos
      have hsq : (ndtToDT (.ite lo p hi)).size ^ 2 ≤ (NDTForm.ite lo p hi).size ^ 2 :=
        Nat.pow_le_pow_left h4 2
      have hlin : (ndtToDT (.ite lo p hi)).size ≤ (ndtToDT (.ite lo p hi)).size ^ 2 := by nlinarith
      dsimp only [ndtNFToDNF]; omega
  | .or A B => by
      have hA := ndtNFToDNF_size_le A; have hB := ndtNFToDNF_size_le B
      have hAp := A.size_pos; have hBp := B.size_pos
      simp only [ndtNFToDNF, BDKLKForm.size, NDTForm.size]
      nlinarith

/-- Translate an `NDTForm` sequent to a DNF `BDKLKForm` sequent via `ndtNFToDNF`. -/
def seqNDTToDNF {n : Nat} (S : BDKSeq (NDTForm n)) : BDKSeq (BDKLKForm n) :=
  ⟨S.ant.map ndtNFToDNF, S.suc.map ndtNFToDNF⟩

/-- Every formula in `seqNDTToDNF S` is depth-2. -/
theorem seqNDTToDNF_isDepth2 {n : Nat} (S : BDKSeq (NDTForm n)) :
    (seqNDTToDNF S).allForm BDKLKForm.isDepth2 = true := by
  simp only [seqNDTToDNF, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun F hF => by obtain ⟨A, _, rfl⟩ := List.mem_map.mp hF; exact ndtNFToDNF_isDepth2 A,
         fun F hF => by obtain ⟨A, _, rfl⟩ := List.mem_map.mp hF; exact ndtNFToDNF_isDepth2 A⟩

/-- Quadratic size bound on `seqNDTToDNF S`. -/
theorem seqNDTToDNF_size_le {n : Nat} (S : BDKSeq (NDTForm n)) :
    (seqNDTToDNF S).size BDKLKForm.size ≤ 4 * (S.size NDTForm.size) ^ 2 := by
  have hmap : ∀ xs : List (NDTForm n),
      ((xs.map ndtNFToDNF).map BDKLKForm.size).sum ≤ 4 * ((xs.map NDTForm.size).sum) ^ 2 := by
    intro xs; induction xs with
    | nil => simp
    | cons A As ih =>
        have hA := ndtNFToDNF_size_le A
        have hpow := add_pow_le (a := A.size) (b := (As.map NDTForm.size).sum) (k := 2) (by omega)
        simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
  have h1 := hmap S.ant; have h2 := hmap S.suc
  have hpow := add3_pow_le (a := (S.ant.map NDTForm.size).sum)
    (b := (S.suc.map NDTForm.size).sum) (c := 1) (k := 2) (by omega)
  simp only [seqNDTToDNF, BDKSeq.size] at *; omega

/-- Cut-free `Tree-2-LK` identity derivation `[F] ⟹ [F]` for any DNF formula `F`. -/
theorem tree2LK_id {n : Nat} :
    ∀ F : BDKLKForm n, F.isDNF = true →
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
        t.sequent = ⟨[F], [F]⟩ ∧ t.size ≤ 4 * F.size ^ 2
  | .const false, _ =>
      ⟨.axFalse ⟨[.const false], [.const false]⟩, by simp [TreeBDKLK.isValid],
       by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth2, BDKLKForm.isDNF,
          BDKLKForm.isTerm], rfl, by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]⟩
  | .const true, _ =>
      ⟨.axTrue ⟨[.const true], [.const true]⟩, by simp [TreeBDKLK.isValid],
       by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth2, BDKLKForm.isDNF,
          BDKLKForm.isTerm], rfl, by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]⟩
  | .atom p, _ =>
      ⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeBDKLK.isValid],
       by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth2, BDKLKForm.isDNF,
          BDKLKForm.isTerm], rfl, by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]⟩
  | .and A B, h => by
      simp only [BDKLKForm.isDNF, BDKLKForm.isTerm, Bool.and_eq_true] at h
      obtain ⟨tA, hvA, haA, hseqA, hszA⟩ := tree2LK_id A (isDNF_of_isTerm A h.1)
      obtain ⟨tB, hvB, haB, hseqB, hszB⟩ := tree2LK_id B (isDNF_of_isTerm B h.2)
      have hAd2 : A.isDepth2 = true := isDepth2_of_isDNF (isDNF_of_isTerm A h.1)
      have hBd2 : B.isDepth2 = true := isDepth2_of_isDNF (isDNF_of_isTerm B h.2)
      have hABd2 : (BDKLKForm.and A B).isDepth2 = true := by
        simp [BDKLKForm.isDepth2, BDKLKForm.isDNF, BDKLKForm.isTerm, h.1, h.2]
      let tL := TreeBDKLK.andL tA A B ⟨[.and A B], [A]⟩
      let tR := TreeBDKLK.andL tB A B ⟨[.and A B], [B]⟩
      let t := TreeBDKLK.andR tL tR A B ⟨[.and A B], [.and A B]⟩
      refine ⟨t, ?_, ?_, rfl, ?_⟩
      · have hvL : tL.isValid = true :=
          TreeBDKLK.isValid_andL hvA List.mem_cons_self
            (by rw [hseqA]; sub_lk) (by rw [hseqA]; sub_lk)
        have hvR : tR.isValid = true :=
          TreeBDKLK.isValid_andL hvB List.mem_cons_self
            (by rw [hseqB]; sub_lk) (by rw [hseqB]; sub_lk)
        exact TreeBDKLK.isValid_andR hvL hvR List.mem_cons_self
          (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk)
      · simp [t, tL, tR, TreeBDKLK.allForm, haA, haB, BDKSeq.allForm, hAd2, hBd2, hABd2]
      · have hAp := A.size_pos; have hBp := B.size_pos
        simp only [t, tL, tR, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, BDKLKForm.size]
        nlinarith
  | .or A B, h => by
      simp only [BDKLKForm.isDNF, Bool.and_eq_true] at h
      obtain ⟨tA, hvA, haA, hseqA, hszA⟩ := tree2LK_id A h.1
      obtain ⟨tB, hvB, haB, hseqB, hszB⟩ := tree2LK_id B h.2
      have hAd2 : A.isDepth2 = true := isDepth2_of_isDNF h.1
      have hBd2 : B.isDepth2 = true := isDepth2_of_isDNF h.2
      have hABd2 : (BDKLKForm.or A B).isDepth2 = true := by
        simp [BDKLKForm.isDepth2, BDKLKForm.isDNF, h.1, h.2]
      let tL := TreeBDKLK.orR tA A B ⟨[A], [.or A B]⟩
      let tR := TreeBDKLK.orR tB A B ⟨[B], [.or A B]⟩
      let t := TreeBDKLK.orL tL tR A B ⟨[.or A B], [.or A B]⟩
      refine ⟨t, ?_, ?_, rfl, ?_⟩
      · have hvL : tL.isValid = true :=
          TreeBDKLK.isValid_orR hvA List.mem_cons_self
            (by rw [hseqA]; sub_lk) (by rw [hseqA]; sub_lk)
        have hvR : tR.isValid = true :=
          TreeBDKLK.isValid_orR hvB List.mem_cons_self
            (by rw [hseqB]; sub_lk) (by rw [hseqB]; sub_lk)
        exact TreeBDKLK.isValid_orL hvL hvR List.mem_cons_self
          (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk)
      · simp [t, tL, tR, TreeBDKLK.allForm, haA, haB, BDKSeq.allForm, hAd2, hBd2, hABd2]
      · have hAp := A.size_pos; have hBp := B.size_pos
        simp only [t, tL, tR, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, BDKLKForm.size]
        nlinarith

/-- Cut-free `Tree-2-LK` right-introduction for `lkOrList`: `[T] ⟹ [lkOrList ts]` for `T ∈ ts`. -/
theorem tree2LK_orList_intro {n : Nat} :
    ∀ (ts : List (BDKLKForm n)) (T : BDKLKForm n),
      (∀ X ∈ ts, X.isTerm = true) → T ∈ ts →
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
        t.sequent = ⟨[T], [lkOrList ts]⟩ ∧
        t.size ≤ 4 * T.size ^ 2 + ts.length * (T.size + (lkOrList ts).size + 1)
  | [], _, _, h => by cases h
  | [X], T, hts, hmem => by
      obtain rfl := List.mem_singleton.mp hmem
      obtain ⟨t, hv, ha, hseq, hsz⟩ := tree2LK_id T (isDNF_of_isTerm T (hts T List.mem_cons_self))
      exact ⟨t, hv, ha, hseq, by simp [lkOrList]; omega⟩
  | X :: Y :: rest, T, hts, hmem => by
      have hTd2 : T.isDepth2 = true := isDepth2_of_isDNF (isDNF_of_isTerm T (hts T hmem))
      have hld2 : (lkOrList (X :: Y :: rest)).isDepth2 = true :=
        isDepth2_of_isDNF (isDNF_lkOrList _ hts)
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · obtain ⟨t0, hv0, ha0, hseq0, hsz0⟩ :=
          tree2LK_id T (isDNF_of_isTerm T (hts T List.mem_cons_self))
        let t := TreeBDKLK.orR t0 T (lkOrList (Y :: rest)) ⟨[T], [lkOrList (T :: Y :: rest)]⟩
        refine ⟨t, TreeBDKLK.isValid_orR hv0 List.mem_cons_self
            (by rw [hseq0]; sub_lk) (by rw [hseq0]; sub_lk),
          by simp [t, TreeBDKLK.allForm, ha0, BDKSeq.allForm, hTd2, hld2], rfl, ?_⟩
        simp only [t, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.length_cons, Nat.add_zero]
        have : 1 * (T.size + (lkOrList (T :: Y :: rest)).size + 1) ≤
            (rest.length + 1 + 1) * (T.size + (lkOrList (T :: Y :: rest)).size + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · obtain ⟨t0, hv0, ha0, hseq0, hsz0⟩ :=
          tree2LK_orList_intro (Y :: rest) T (fun Z hZ => hts Z (List.mem_cons_of_mem _ hZ)) hmem'
        let t := TreeBDKLK.orR t0 X (lkOrList (Y :: rest)) ⟨[T], [lkOrList (X :: Y :: rest)]⟩
        refine ⟨t, TreeBDKLK.isValid_orR hv0 List.mem_cons_self
            (by rw [hseq0]; sub_lk) (by rw [hseq0]; sub_lk),
          by simp [t, TreeBDKLK.allForm, ha0, BDKSeq.allForm, hTd2, hld2], rfl, ?_⟩
        have htail := size_lkOrList_tail_le X Y rest
        have hmul : (rest.length + 1) * (T.size + (lkOrList (Y :: rest)).size + 1) ≤
            (rest.length + 1) * (T.size + (lkOrList (X :: Y :: rest)).size + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [t, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.length_cons, Nat.add_zero] at hsz0 ⊢
        have hexp : (rest.length + 1 + 1) * (T.size + (lkOrList (X :: Y :: rest)).size + 1) =
            (rest.length + 1) * (T.size + (lkOrList (X :: Y :: rest)).size + 1) +
            (T.size + (lkOrList (X :: Y :: rest)).size + 1) := by ring
        omega

/-- Cut-free `Tree-2-LK` left-elimination for `lkOrList`: given branches `T :: Γ ⟹ Δ` for each
`T ∈ ts` of size `≤ B`, derive `lkOrList ts :: Γ ⟹ Δ`. -/
theorem tree2LK_orList_elim {n : Nat} {B : Nat} :
    ∀ (ts Γ Δ : List (BDKLKForm n)),
      (∀ T ∈ ts, T.isTerm = true) →
      Γ.all BDKLKForm.isDepth2 = true → Δ.all BDKLKForm.isDepth2 = true →
      (∀ T ∈ ts, ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
        t.sequent = ⟨T :: Γ, Δ⟩ ∧ t.size ≤ B) →
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
        t.sequent = ⟨lkOrList ts :: Γ, Δ⟩ ∧
        t.size ≤ ts.length * (B + (lkOrList ts).size + (Γ.map BDKLKForm.size).sum +
          (Δ.map BDKLKForm.size).sum + 1) + (Γ.map BDKLKForm.size).sum +
          (Δ.map BDKLKForm.size).sum + 2
  | [], Γ, Δ, _, hΓ, hΔ, _ =>
      ⟨.axFalse ⟨.const false :: Γ, Δ⟩, by simp [TreeBDKLK.isValid],
       by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth2, BDKLKForm.isDNF,
          BDKLKForm.isTerm, hΓ, hΔ], rfl,
       by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]; omega⟩
  | [T], Γ, Δ, _, _, _, hbr => by
      obtain ⟨t, hv, ha, hseq, hsz⟩ := hbr T List.mem_cons_self
      exact ⟨t, hv, ha, hseq, by simp only [List.length_singleton, Nat.one_mul]; omega⟩
  | T :: T' :: rest, Γ, Δ, hts, hΓ, hΔ, hbr => by
      obtain ⟨t1, hv1, ha1, hseq1, hsz1⟩ := hbr T List.mem_cons_self
      obtain ⟨t2, hv2, ha2, hseq2, hsz2⟩ :=
        tree2LK_orList_elim (T' :: rest) Γ Δ
          (fun X hX => hts X (List.mem_cons_of_mem _ hX)) hΓ hΔ
          (fun X hX => hbr X (List.mem_cons_of_mem _ hX))
      have hld2 : (lkOrList (T :: T' :: rest)).isDepth2 = true :=
        isDepth2_of_isDNF (isDNF_lkOrList _ hts)
      let t := TreeBDKLK.orL t1 t2 T (lkOrList (T' :: rest)) ⟨lkOrList (T :: T' :: rest) :: Γ, Δ⟩
      refine ⟨t, TreeBDKLK.isValid_orL hv1 hv2 List.mem_cons_self
          (by rw [hseq1]; sub_lk) (by rw [hseq1]; sub_lk)
          (by rw [hseq2]; sub_lk) (by rw [hseq2]; sub_lk),
        by simp [t, TreeBDKLK.allForm, ha1, ha2, BDKSeq.allForm, hld2, hΓ, hΔ], rfl, ?_⟩
      have htail := size_lkOrList_tail_le T T' rest
      have hmul : (rest.length + 1) * (B + (lkOrList (T' :: rest)).size +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) ≤
          (rest.length + 1) * (B + (lkOrList (T :: T' :: rest)).size +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [t, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.sum_cons,
        List.length_cons] at hsz2 ⊢
      have hexp : (rest.length + 1 + 1) * (B + (lkOrList (T :: T' :: rest)).size +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) =
          (rest.length + 1) * (B + (lkOrList (T :: T' :: rest)).size +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) +
          (B + (lkOrList (T :: T' :: rest)).size +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) := by ring
      omega

/-- Cut-free `Tree-2-LK` gadget for `decR` left branch:
`[lkOrList (dtTms D_A)] ⟹ [lkOrList (dtTms (D_A.ite p D_B)), .atom p]`. -/
theorem tree2LK_decR_left {n : Nat} (D_A D_B : DTForm n) (p : Lit n) :
    ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
      t.sequent = ⟨[lkOrList (dtTms D_A)], [lkOrList (dtTms (D_A.ite p D_B)), .atom p]⟩ ∧
      t.size ≤ 160 * (D_A.ite p D_B).size ^ 4 := by
  let D_I := D_A.ite p D_B
  let FI := lkOrList (dtTms D_I)
  have hFId2 : FI.isDepth2 = true := isDepth2_of_isDNF (isDNF_lkOrList _ (dtTms_isTerm _))
  have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
  set S := D_I.size
  have hSpos : 1 ≤ S := D_I.size_pos
  have hAS : D_A.size ≤ S := by simp [S, D_I, DTForm.size]; omega
  have hFIsz : FI.size ≤ 4 * S ^ 2 := dt_orList_size_le (le_refl S)
  have hFAsz : (lkOrList (dtTms D_A)).size ≤ 4 * S ^ 2 := dt_orList_size_le hAS
  have hlenA : (dtTms D_A).length ≤ S := Nat.le_trans (dtTms_bounds D_A).1 hAS
  have hlenI : (dtTms D_I).length ≤ S := (dtTms_bounds D_I).1
  obtain ⟨t, hv, ha, hseq, hsz⟩ :=
    tree2LK_orList_elim (B := 120 * S ^ 3) (dtTms D_A) [] [FI, .atom p]
      (dtTms_isTerm D_A) rfl (by simp [hFId2, hpd2])
      (fun T hT => by
        have hTt : T.isTerm = true := dtTms_isTerm D_A T hT
        have hTd2 : T.isDepth2 = true := isDepth2_of_isDNF (isDNF_of_isTerm T hTt)
        have hTsz : T.size ≤ 2 * S := Nat.le_trans ((dtTms_bounds D_A).2 T hT) (by omega)
        have hmem : BDKLKForm.and (.atom (negLit p)) T ∈ dtTms D_I :=
          List.mem_append_left _ (List.mem_map_of_mem hT)
        obtain ⟨tid, hvid, haid, hseqid, hszid⟩ := tree2LK_id T (isDNF_of_isTerm T hTt)
        obtain ⟨tin, hvin, hain, hseqin, hszin⟩ :=
          tree2LK_orList_intro (dtTms D_I) (.and (.atom (negLit p)) T) (dtTms_isTerm D_I) hmem
        let ax := TreeBDKLK.axEM (negLit p) ⟨[], [.atom (negLit p), .atom p]⟩
        let t1 := TreeBDKLK.andR ax tid (.atom (negLit p)) T
          ⟨[T], [.and (.atom (negLit p)) T, .atom p]⟩
        let t2 := TreeBDKLK.cut t1 tin (.and (.atom (negLit p)) T) ⟨[T], [FI, .atom p]⟩
        have hqTd2 : (BDKLKForm.and (.atom (negLit p)) T).isDepth2 = true := by
          simp [BDKLKForm.isDepth2, BDKLKForm.isDNF, BDKLKForm.isTerm, hTt]
        have hv1 : t1.isValid = true :=
          TreeBDKLK.isValid_andR (by simp [ax, TreeBDKLK.isValid, negLit_negLit]) hvid
            List.mem_cons_self (by sub_lk) (by sub_lk)
            (by rw [hseqid]; sub_lk) (by rw [hseqid]; sub_lk)
        refine ⟨t2, TreeBDKLK.isValid_cut hv1 hvin
            (by sub_lk) (by sub_lk) (by rw [hseqin]; sub_lk) (by rw [hseqin]; sub_lk),
          by simp [t2, t1, ax, TreeBDKLK.allForm, haid, hain, BDKSeq.allForm, hTd2, hFId2,
            hqTd2, isDepth2_atom],
          rfl, ?_⟩
        simp only [t2, t1, ax, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, BDKLKForm.size, Nat.add_zero] at hszid hszin ⊢
        have hmul1 : (dtTms D_I).length * (1 + T.size + 1 + (lkOrList (dtTms D_I)).size + 1) ≤
            S * (3 + 2 * S + 4 * S ^ 2) :=
          Nat.mul_le_mul hlenI (by dsimp only [FI] at hFIsz; omega)
        have hTsq : T.size ^ 2 ≤ 4 * S ^ 2 := by nlinarith
        have hT2sq : (1 + T.size + 1) ^ 2 ≤ 16 * S ^ 2 := by nlinarith
        have hS13 := le_cube hSpos; have hS23 := sq_le_cube hSpos
        have hS3 : S * (3 + 2 * S + 4 * S ^ 2) = 3 * S + 2 * S ^ 2 + 4 * S ^ 3 := by ring
        have h03 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hSpos
        omega)
  refine ⟨t, hv, ha, hseq, ?_⟩
  simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, BDKLKForm.size,
    Nat.add_zero] at hsz
  have hmul : (dtTms D_A).length * (120 * S ^ 3 + (lkOrList (dtTms D_A)).size +
      (FI.size + 1) + 1) ≤ S * (120 * S ^ 3 + 8 * S ^ 2 + 2) :=
    Nat.mul_le_mul hlenA (by omega)
  have := dec_poly4_arith hSpos 4 4 hmul; omega

/-- Cut-free `Tree-2-LK` gadget for `decR` right branch:
`[.atom p, lkOrList (dtTms D_B)] ⟹ [lkOrList (dtTms (D_A.ite p D_B))]`. -/
theorem tree2LK_decR_right {n : Nat} (D_A D_B : DTForm n) (p : Lit n) :
    ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
      t.sequent = ⟨[.atom p, lkOrList (dtTms D_B)], [lkOrList (dtTms (D_A.ite p D_B))]⟩ ∧
      t.size ≤ 160 * (D_A.ite p D_B).size ^ 4 := by
  let D_I := D_A.ite p D_B
  let FI := lkOrList (dtTms D_I)
  have hFId2 : FI.isDepth2 = true := isDepth2_of_isDNF (isDNF_lkOrList _ (dtTms_isTerm _))
  have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
  set S := D_I.size
  have hSpos : 1 ≤ S := D_I.size_pos
  have hBS : D_B.size ≤ S := by simp [S, D_I, DTForm.size]; omega
  have hFIsz : FI.size ≤ 4 * S ^ 2 := dt_orList_size_le (le_refl S)
  have hFBsz : (lkOrList (dtTms D_B)).size ≤ 4 * S ^ 2 := dt_orList_size_le hBS
  have hlenB : (dtTms D_B).length ≤ S := Nat.le_trans (dtTms_bounds D_B).1 hBS
  have hlenI : (dtTms D_I).length ≤ S := (dtTms_bounds D_I).1
  obtain ⟨t0, hv0, ha0, hseq0, hsz0⟩ :=
    tree2LK_orList_elim (B := 120 * S ^ 3) (dtTms D_B) [.atom p] [FI]
      (dtTms_isTerm D_B) (by simp [hpd2]) (by simp [hFId2])
      (fun T hT => by
        have hTt : T.isTerm = true := dtTms_isTerm D_B T hT
        have hTd2 : T.isDepth2 = true := isDepth2_of_isDNF (isDNF_of_isTerm T hTt)
        have hTsz : T.size ≤ 2 * S := Nat.le_trans ((dtTms_bounds D_B).2 T hT) (by omega)
        have hmem : BDKLKForm.and (.atom p) T ∈ dtTms D_I :=
          List.mem_append_right _ (List.mem_map_of_mem hT)
        obtain ⟨tid, hvid, haid, hseqid, hszid⟩ := tree2LK_id T (isDNF_of_isTerm T hTt)
        obtain ⟨tin, hvin, hain, hseqin, hszin⟩ :=
          tree2LK_orList_intro (dtTms D_I) (.and (.atom p) T) (dtTms_isTerm D_I) hmem
        let ax := TreeBDKLK.axId p ⟨[.atom p], [.atom p]⟩
        let t1 := TreeBDKLK.andR ax tid (.atom p) T ⟨[T, .atom p], [.and (.atom p) T]⟩
        let t2 := TreeBDKLK.cut t1 tin (.and (.atom p) T) ⟨[T, .atom p], [FI]⟩
        have hpTd2 : (BDKLKForm.and (.atom p) T).isDepth2 = true := by
          simp [BDKLKForm.isDepth2, BDKLKForm.isDNF, BDKLKForm.isTerm, hTt]
        have hv1 : t1.isValid = true :=
          TreeBDKLK.isValid_andR (by simp [ax, TreeBDKLK.isValid]) hvid
            List.mem_cons_self (by sub_lk) (by sub_lk)
            (by rw [hseqid]; sub_lk) (by rw [hseqid]; sub_lk)
        refine ⟨t2, TreeBDKLK.isValid_cut hv1 hvin
            (by sub_lk) (by sub_lk) (by rw [hseqin]; sub_lk) (by rw [hseqin]; sub_lk),
          by simp [t2, t1, ax, TreeBDKLK.allForm, haid, hain, BDKSeq.allForm, hTd2, hFId2,
            hpTd2, hpd2],
          rfl, ?_⟩
        simp only [t2, t1, ax, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, BDKLKForm.size, Nat.add_zero] at hszid hszin ⊢
        have hmul1 : (dtTms D_I).length * (1 + T.size + 1 + (lkOrList (dtTms D_I)).size + 1) ≤
            S * (3 + 2 * S + 4 * S ^ 2) :=
          Nat.mul_le_mul hlenI (by dsimp only [FI] at hFIsz; omega)
        have hTsq : T.size ^ 2 ≤ 4 * S ^ 2 := by nlinarith
        have hT2sq : (1 + T.size + 1) ^ 2 ≤ 16 * S ^ 2 := by nlinarith
        have hS13 := le_cube hSpos; have hS23 := sq_le_cube hSpos
        have hS3 : S * (3 + 2 * S + 4 * S ^ 2) = 3 * S + 2 * S ^ 2 + 4 * S ^ 3 := by ring
        have h03 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hSpos
        omega)
  have hFBd2 : (lkOrList (dtTms D_B)).isDepth2 = true :=
    isDepth2_of_isDNF (isDNF_lkOrList _ (dtTms_isTerm _))
  let t := TreeBDKLK.struct t0 ⟨[.atom p, lkOrList (dtTms D_B)], [FI]⟩
  refine ⟨t, TreeBDKLK.isValid_struct hv0 (by rw [hseq0]; sub_lk) (by rw [hseq0]; sub_lk),
    by simp [t, TreeBDKLK.allForm, ha0, BDKSeq.allForm, hpd2, hFBd2, hFId2], rfl, ?_⟩
  simp only [t, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BDKLKForm.size, Nat.add_zero] at hsz0 ⊢
  have hmul : (dtTms D_B).length * (120 * S ^ 3 + (lkOrList (dtTms D_B)).size + 1 + FI.size + 1) ≤
      S * (120 * S ^ 3 + 8 * S ^ 2 + 2) :=
    Nat.mul_le_mul hlenB (by omega)
  have := dec_poly4_arith hSpos 12 6 hmul; omega

/-- Cut-free `Tree-2-LK` gadget for `decL` left branch:
`[lkOrList (dtTms (D_A.ite p D_B))] ⟹ [lkOrList (dtTms D_A), .atom p]`. -/
theorem tree2LK_decL_left {n : Nat} (D_A D_B : DTForm n) (p : Lit n) :
    ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
      t.sequent = ⟨[lkOrList (dtTms (D_A.ite p D_B))], [lkOrList (dtTms D_A), .atom p]⟩ ∧
      t.size ≤ 120 * (D_A.ite p D_B).size ^ 4 := by
  let D_I := D_A.ite p D_B
  let FA := lkOrList (dtTms D_A)
  have hFAd2 : FA.isDepth2 = true := isDepth2_of_isDNF (isDNF_lkOrList _ (dtTms_isTerm _))
  have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
  set S := D_I.size
  have hSpos : 1 ≤ S := D_I.size_pos
  have hAS : D_A.size ≤ S := by simp [S, D_I, DTForm.size]; omega
  have hFIsz : (lkOrList (dtTms D_I)).size ≤ 4 * S ^ 2 := dt_orList_size_le (le_refl S)
  have hFAsz : FA.size ≤ 4 * S ^ 2 := dt_orList_size_le hAS
  have hlenA : (dtTms D_A).length ≤ S := Nat.le_trans (dtTms_bounds D_A).1 hAS
  have hlenI : (dtTms D_I).length ≤ S := (dtTms_bounds D_I).1
  obtain ⟨t, hv, ha, hseq, hsz⟩ :=
    tree2LK_orList_elim (B := 100 * S ^ 3) (dtTms D_I) [] [FA, .atom p]
      (dtTms_isTerm D_I) rfl (by simp [hFAd2, hpd2])
      (fun T hT => by
        have hTd2 : T.isDepth2 = true := isDepth2_of_isDNF (isDNF_of_isTerm T (dtTms_isTerm _ T hT))
        have hTsz : T.size ≤ 2 * S := (dtTms_bounds D_I).2 T hT
        rcases List.mem_append.mp hT with hL | hR
        · obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hL
          have hT'sz : T'.size ≤ 2 * S := Nat.le_trans ((dtTms_bounds D_A).2 T' hT') (by omega)
          obtain ⟨tin, hvin, hain, hseqin, hszin⟩ :=
            tree2LK_orList_intro (dtTms D_A) T' (dtTms_isTerm D_A) hT'
          let t1 := TreeBDKLK.andL tin (.atom (negLit p)) T'
            ⟨[.and (.atom (negLit p)) T'], [FA, .atom p]⟩
          refine ⟨t1, TreeBDKLK.isValid_andL hvin List.mem_cons_self
              (by rw [hseqin]; sub_lk) (by rw [hseqin]; sub_lk),
            by simp [t1, TreeBDKLK.allForm, hain, BDKSeq.allForm, hTd2, hFAd2, hpd2], rfl, ?_⟩
          simp only [t1, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, BDKLKForm.size, Nat.add_zero] at hszin ⊢
          have hmul1 : (dtTms D_A).length * (T'.size + (lkOrList (dtTms D_A)).size + 1) ≤
              S * (2 * S + 4 * S ^ 2 + 1) :=
            Nat.mul_le_mul hlenA (by dsimp only [FA] at hFAsz; omega)
          have hT'sq : T'.size ^ 2 ≤ 4 * S ^ 2 := by nlinarith
          have hS13 := le_cube hSpos; have hS23 := sq_le_cube hSpos
          have hS3 : S * (2 * S + 4 * S ^ 2 + 1) = 2 * S ^ 2 + 4 * S ^ 3 + S := by ring
          have h03 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hSpos
          omega
        · obtain ⟨T', _, rfl⟩ := List.mem_map.mp hR
          let ax := TreeBDKLK.axId p ⟨[.atom p], [.atom p]⟩
          let t1 := TreeBDKLK.andL ax (.atom p) T' ⟨[.and (.atom p) T'], [FA, .atom p]⟩
          refine ⟨t1, TreeBDKLK.isValid_andL (by simp [ax, TreeBDKLK.isValid]) List.mem_cons_self
              (by sub_lk) (by sub_lk),
            by simp [t1, ax, TreeBDKLK.allForm, BDKSeq.allForm, hTd2, hFAd2, hpd2], rfl, ?_⟩
          simp only [t1, ax, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, BDKLKForm.size, Nat.add_zero] at hTsz ⊢
          have hS13 := le_cube hSpos; have hS23 := sq_le_cube hSpos
          have h03 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hSpos
          omega)
  refine ⟨t, hv, ha, hseq, ?_⟩
  simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, BDKLKForm.size,
    Nat.add_zero] at hsz
  have hmul : (dtTms D_I).length * (100 * S ^ 3 + (lkOrList (dtTms D_I)).size +
      (FA.size + 1) + 1) ≤ S * (100 * S ^ 3 + 8 * S ^ 2 + 2) :=
    Nat.mul_le_mul hlenI (by omega)
  have := dec_poly4_arith hSpos 4 4 hmul; omega

/-- Cut-free `Tree-2-LK` gadget for `decL` right branch:
`[lkOrList (dtTms (D_A.ite p D_B)), .atom p] ⟹ [lkOrList (dtTms D_B)]`. -/
theorem tree2LK_decL_right {n : Nat} (D_A D_B : DTForm n) (p : Lit n) :
    ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
      t.sequent = ⟨[lkOrList (dtTms (D_A.ite p D_B)), .atom p], [lkOrList (dtTms D_B)]⟩ ∧
      t.size ≤ 120 * (D_A.ite p D_B).size ^ 4 := by
  let D_I := D_A.ite p D_B
  let FB := lkOrList (dtTms D_B)
  have hFBd2 : FB.isDepth2 = true := isDepth2_of_isDNF (isDNF_lkOrList _ (dtTms_isTerm _))
  have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
  set S := D_I.size
  have hSpos : 1 ≤ S := D_I.size_pos
  have hBS : D_B.size ≤ S := by simp [S, D_I, DTForm.size]; omega
  have hFIsz : (lkOrList (dtTms D_I)).size ≤ 4 * S ^ 2 := dt_orList_size_le (le_refl S)
  have hFBsz : FB.size ≤ 4 * S ^ 2 := dt_orList_size_le hBS
  have hlenB : (dtTms D_B).length ≤ S := Nat.le_trans (dtTms_bounds D_B).1 hBS
  have hlenI : (dtTms D_I).length ≤ S := (dtTms_bounds D_I).1
  obtain ⟨t, hv, ha, hseq, hsz⟩ :=
    tree2LK_orList_elim (B := 100 * S ^ 3) (dtTms D_I) [.atom p] [FB]
      (dtTms_isTerm D_I) (by simp [hpd2]) (by simp [hFBd2])
      (fun T hT => by
        have hTd2 : T.isDepth2 = true := isDepth2_of_isDNF (isDNF_of_isTerm T (dtTms_isTerm _ T hT))
        have hTsz : T.size ≤ 2 * S := (dtTms_bounds D_I).2 T hT
        rcases List.mem_append.mp hT with hL | hR
        · obtain ⟨T', _, rfl⟩ := List.mem_map.mp hL
          let ax := TreeBDKLK.axContra p ⟨[.atom p, .atom (negLit p)], []⟩
          let t1 := TreeBDKLK.andL ax (.atom (negLit p)) T'
            ⟨[.and (.atom (negLit p)) T', .atom p], [FB]⟩
          refine ⟨t1, TreeBDKLK.isValid_andL (by simp [ax, TreeBDKLK.isValid]) List.mem_cons_self
              (by sub_lk) (by sub_lk),
            by simp [t1, ax, TreeBDKLK.allForm, BDKSeq.allForm, hTd2, hFBd2, isDepth2_atom],
            rfl, ?_⟩
          simp only [t1, ax, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, BDKLKForm.size, Nat.add_zero] at hTsz ⊢
          have hS13 := le_cube hSpos; have hS23 := sq_le_cube hSpos
          have h03 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hSpos
          omega
        · obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hR
          have hT'sz : T'.size ≤ 2 * S := Nat.le_trans ((dtTms_bounds D_B).2 T' hT') (by omega)
          obtain ⟨tin, hvin, hain, hseqin, hszin⟩ :=
            tree2LK_orList_intro (dtTms D_B) T' (dtTms_isTerm D_B) hT'
          let t1 := TreeBDKLK.andL tin (.atom p) T' ⟨[.and (.atom p) T', .atom p], [FB]⟩
          refine ⟨t1, TreeBDKLK.isValid_andL hvin List.mem_cons_self
              (by rw [hseqin]; sub_lk) (by rw [hseqin]; sub_lk),
            by simp [t1, TreeBDKLK.allForm, hain, BDKSeq.allForm, hTd2, hFBd2, hpd2], rfl, ?_⟩
          simp only [t1, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, BDKLKForm.size, Nat.add_zero] at hszin ⊢
          have hmul1 : (dtTms D_B).length * (T'.size + (lkOrList (dtTms D_B)).size + 1) ≤
              S * (2 * S + 4 * S ^ 2 + 1) :=
            Nat.mul_le_mul hlenB (by dsimp only [FB] at hFBsz; omega)
          have hT'sq : T'.size ^ 2 ≤ 4 * S ^ 2 := by nlinarith
          have hS13 := le_cube hSpos; have hS23 := sq_le_cube hSpos
          have hS3 : S * (2 * S + 4 * S ^ 2 + 1) = 2 * S ^ 2 + 4 * S ^ 3 + S := by ring
          have h03 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hSpos
          omega)
  refine ⟨t, hv, ha, hseq, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BDKLKForm.size,
    Nat.add_zero] at hsz
  have hmul : (dtTms D_I).length * (100 * S ^ 3 + (lkOrList (dtTms D_I)).size + 1 + FB.size + 1) ≤
      S * (100 * S ^ 3 + 8 * S ^ 2 + 2) :=
    Nat.mul_le_mul hlenI (by omega)
  have := dec_poly4_arith hSpos 4 4 hmul; omega

/-- **Theorem 4.9 (`Tree-LNDT_NF ≤_p Tree-2-LK`):** Every normal-form `Tree-LNDT` proof translates
into a polynomial-size `Tree-2-LK` proof of `seqNDTToDNF t.sequent`. -/
theorem treeLNDT_nf_to_tree2LK {n : Nat} :
    ∀ t : TreeLNDT n, t.isValid = true → t.allForm NDTForm.isNormalForm = true →
      ∃ u : TreeBDKLK n, u.isValid = true ∧ u.allForm BDKLKForm.isDepth2 = true ∧
        u.sequent = seqNDTToDNF t.sequent ∧ u.size ≤ 400 * t.size ^ 5
  | .axId p S, hv, _ => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := seqNDTToDNF_size_le S
      have h25 := Nat.pow_le_pow_right (S.size_pos NDTForm.size) (by decide : 2 ≤ 5)
      refine ⟨.axId p (seqNDTToDNF S), ?_, by simp [TreeBDKLK.allForm, seqNDTToDNF_isDepth2],
        rfl, by simp only [TreeBDKLK.size, TreeLNDT.size]; omega⟩
      simp only [TreeBDKLK.isValid, seqNDTToDNF, Bool.and_eq_true]
      exact ⟨by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hv.1,
             by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hv.2⟩
  | .axEM p S, hv, _ => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := seqNDTToDNF_size_le S
      have h25 := Nat.pow_le_pow_right (S.size_pos NDTForm.size) (by decide : 2 ≤ 5)
      refine ⟨.axEM p (seqNDTToDNF S), ?_, by simp [TreeBDKLK.allForm, seqNDTToDNF_isDepth2],
        rfl, by simp only [TreeBDKLK.size, TreeLNDT.size]; omega⟩
      simp only [TreeBDKLK.isValid, seqNDTToDNF, Bool.and_eq_true]
      exact ⟨by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hv.1,
             by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hv.2⟩
  | .axContra p S, hv, _ => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := seqNDTToDNF_size_le S
      have h25 := Nat.pow_le_pow_right (S.size_pos NDTForm.size) (by decide : 2 ≤ 5)
      refine ⟨.axContra p (seqNDTToDNF S), ?_, by simp [TreeBDKLK.allForm, seqNDTToDNF_isDepth2],
        rfl, by simp only [TreeBDKLK.size, TreeLNDT.size]; omega⟩
      simp only [TreeBDKLK.isValid, seqNDTToDNF, Bool.and_eq_true]
      exact ⟨by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hv.1,
             by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hv.2⟩
  | .axFalse S, hv, _ => by
      simp only [TreeLNDT.isValid, decide_eq_true_eq] at hv
      have h1 := seqNDTToDNF_size_le S
      have h25 := Nat.pow_le_pow_right (S.size_pos NDTForm.size) (by decide : 2 ≤ 5)
      refine ⟨.axFalse (seqNDTToDNF S), ?_, by simp [TreeBDKLK.allForm, seqNDTToDNF_isDepth2],
        rfl, by simp only [TreeBDKLK.size, TreeLNDT.size]; omega⟩
      simp only [TreeBDKLK.isValid, seqNDTToDNF]
      simpa [ndtNFToDNF_const] using List.mem_map_of_mem (f := ndtNFToDNF) hv
  | .axTrue S, hv, _ => by
      simp only [TreeLNDT.isValid, decide_eq_true_eq] at hv
      have h1 := seqNDTToDNF_size_le S
      have h25 := Nat.pow_le_pow_right (S.size_pos NDTForm.size) (by decide : 2 ≤ 5)
      refine ⟨.axTrue (seqNDTToDNF S), ?_, by simp [TreeBDKLK.allForm, seqNDTToDNF_isDepth2],
        rfl, by simp only [TreeBDKLK.size, TreeLNDT.size]; omega⟩
      simp only [TreeBDKLK.isValid, seqNDTToDNF]
      simpa [ndtNFToDNF_const] using List.mem_map_of_mem (f := ndtNFToDNF) hv
  | .struct t S, hv, ha => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := treeLNDT_nf_to_tree2LK t hv.1.1 ha.1
      have h1 := seqNDTToDNF_size_le S
      have h25 := Nat.pow_le_pow_right (S.size_pos NDTForm.size) (by decide : 2 ≤ 5)
      have hpow : t.size ^ 5 + (S.size NDTForm.size) ^ 5 ≤ (t.size + S.size NDTForm.size) ^ 5 :=
        add_pow_le (by omega)
      exact ⟨.struct u (seqNDTToDNF S), TreeBDKLK.isValid_struct hvu
          (hsequ ▸ map_sub ndtNFToDNF hv.1.2) (hsequ ▸ map_sub ndtNFToDNF hv.2),
        by simp [TreeBDKLK.allForm, hau, seqNDTToDNF_isDepth2], rfl,
        by simp only [TreeBDKLK.size, TreeLNDT.size]; omega⟩
  | .cut t₁ t₂ A S, hv, ha => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := treeLNDT_nf_to_tree2LK t₁ hv.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := treeLNDT_nf_to_tree2LK t₂ hv.1.1.1.1.2 ha.1.2
      have h1 := seqNDTToDNF_size_le S
      have h25 := Nat.pow_le_pow_right (S.size_pos NDTForm.size) (by decide : 2 ≤ 5)
      have hpow : t₁.size ^ 5 + t₂.size ^ 5 + (S.size NDTForm.size) ^ 5 ≤
          (t₁.size + t₂.size + S.size NDTForm.size) ^ 5 := add3_pow_le (by omega)
      exact ⟨.cut u₁ u₂ (ndtNFToDNF A) (seqNDTToDNF S), TreeBDKLK.isValid_cut hvu₁ hvu₂
          (hsequ₁ ▸ map_sub ndtNFToDNF hv.1.1.1.2) (hsequ₁ ▸ map_cons_sub ndtNFToDNF hv.1.1.2)
          (hsequ₂ ▸ map_cons_sub ndtNFToDNF hv.1.2) (hsequ₂ ▸ map_sub ndtNFToDNF hv.2),
        by simp [TreeBDKLK.allForm, hau₁, hau₂, seqNDTToDNF_isDepth2], rfl,
        by simp only [TreeBDKLK.size, TreeLNDT.size]; omega⟩
  | .orL t₁ t₂ A B S, hv, ha => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := treeLNDT_nf_to_tree2LK t₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := treeLNDT_nf_to_tree2LK t₂ hv.1.1.1.1.1.2 ha.1.2
      have h1 := seqNDTToDNF_size_le S
      have h25 := Nat.pow_le_pow_right (S.size_pos NDTForm.size) (by decide : 2 ≤ 5)
      have hpow : t₁.size ^ 5 + t₂.size ^ 5 + (S.size NDTForm.size) ^ 5 ≤
          (t₁.size + t₂.size + S.size NDTForm.size) ^ 5 := add3_pow_le (by omega)
      exact ⟨.orL u₁ u₂ (ndtNFToDNF A) (ndtNFToDNF B) (seqNDTToDNF S),
        TreeBDKLK.isValid_orL hvu₁ hvu₂ (List.mem_map_of_mem hv.1.1.1.1.2)
          (hsequ₁ ▸ map_cons_sub ndtNFToDNF hv.1.1.1.2) (hsequ₁ ▸ map_sub ndtNFToDNF hv.1.1.2)
          (hsequ₂ ▸ map_cons_sub ndtNFToDNF hv.1.2) (hsequ₂ ▸ map_sub ndtNFToDNF hv.2),
        by simp [TreeBDKLK.allForm, hau₁, hau₂, seqNDTToDNF_isDepth2], rfl,
        by simp only [TreeBDKLK.size, TreeLNDT.size]; omega⟩
  | .orR t A B S, hv, ha => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := treeLNDT_nf_to_tree2LK t hv.1.1.1 ha.1
      refine ⟨.orR u (ndtNFToDNF A) (ndtNFToDNF B) (seqNDTToDNF S),
        TreeBDKLK.isValid_orR hvu (List.mem_map_of_mem hv.1.1.2)
          (by rw [hsequ]; intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
              exact List.mem_map_of_mem (hv.1.2 X hX))
          (by rw [hsequ]; intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
              rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hY'
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hY' with rfl | hYs
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hYs))),
        by simp [TreeBDKLK.allForm, hau, seqNDTToDNF_isDepth2], rfl, ?_⟩
      have h1 := seqNDTToDNF_size_le S; have hSp := S.size_pos NDTForm.size
      have hpow : t.size ^ 5 + (S.size NDTForm.size) ^ 5 ≤ (t.size + S.size NDTForm.size) ^ 5 :=
        add_pow_le (by omega)
      have h25 : (S.size NDTForm.size) ^ 2 ≤ (S.size NDTForm.size) ^ 5 :=
        Nat.pow_le_pow_right hSp (by decide)
      simp only [TreeBDKLK.size, TreeLNDT.size]; omega
  | .decR t₁ t₂ A B p S, hv, ha => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := treeLNDT_nf_to_tree2LK t₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := treeLNDT_nf_to_tree2LK t₂ hv.1.1.1.1.1.2 ha.1.2
      have hSnf := ha.2
      simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hSnf
      have hInf : (NDTForm.ite A p B).isNormalForm = true := hSnf.2 _ hv.1.1.1.1.2
      simp only [NDTForm.isNormalForm, NDTForm.isDT, Bool.and_eq_true] at hInf
      let D_A := ndtToDT A; let D_B := ndtToDT B
      have hFA : ndtNFToDNF A = lkOrList (dtTms D_A) := ndtNFToDNF_of_isDT A hInf.1
      have hFB : ndtNFToDNF B = lkOrList (dtTms D_B) := ndtNFToDNF_of_isDT B hInf.2
      have hFI : ndtNFToDNF (.ite A p B) = lkOrList (dtTms (D_A.ite p D_B)) := rfl
      obtain ⟨gL, hvgL, hagL, hseqgL, hszgL⟩ := tree2LK_decR_left D_A D_B p
      obtain ⟨gR, hvgR, hagR, hseqgR, hszgR⟩ := tree2LK_decR_right D_A D_B p
      let S' := seqNDTToDNF S
      have hS'd2 := seqNDTToDNF_isDepth2 S
      simp only [BDKSeq.allForm, Bool.and_eq_true] at hS'd2
      have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
      let c1 := TreeBDKLK.cut u₁ gL (ndtNFToDNF A) ⟨S'.ant, .atom p :: S'.suc⟩
      let c2 := TreeBDKLK.cut u₂ gR (ndtNFToDNF B) ⟨.atom p :: S'.ant, S'.suc⟩
      let c3 := TreeBDKLK.cut c1 c2 (.atom p) S'
      have hImem : lkOrList (dtTms (D_A.ite p D_B)) ∈ S'.suc :=
        hFI ▸ List.mem_map_of_mem hv.1.1.1.1.2
      have hvc1 : c1.isValid = true := TreeBDKLK.isValid_cut hvu₁ hvgL
        (by rw [hsequ₁]; intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
            exact List.mem_map_of_mem (hv.1.1.1.2 X hX))
        (by rw [hsequ₁]; intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
            rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hY'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hY' with rfl | hYs
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)))
        (by rw [hseqgL, ← hFA]; sub_lk)
        (by rw [hseqgL]; intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'
            · exact List.mem_cons_of_mem _ hImem
            · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_self)
      have hvc2 : c2.isValid = true := TreeBDKLK.isValid_cut hvu₂ hvgR
        (by rw [hsequ₂]; intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
            rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hXa))
        (by rw [hsequ₂]; intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
            rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hYs
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs))
        (by rw [hseqgR, ← hFB]; intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
        (by rw [hseqgR]; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact hImem)
      refine ⟨c3, TreeBDKLK.isValid_cut hvc1 hvc2 (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk),
        by simp [c3, c2, c1, S', TreeBDKLK.allForm, hau₁, hau₂, hagL, hagR, BDKSeq.allForm,
          hS'd2.1, hS'd2.2, hpd2], rfl, ?_⟩
      have hIsz : (D_A.ite p D_B).size ≤ S.size NDTForm.size := by
        have h1 := ndtToDT_size_le (.ite A p B)
        have h2 := mem_sz_le_sum NDTForm.size hv.1.1.1.1.2
        dsimp only [D_A, D_B, ndtToDT] at *; simp only [BDKSeq.size] at *; omega
      have hS'sz := seqNDTToDNF_size_le S
      have hSp := S.size_pos NDTForm.size
      have hI4 : (D_A.ite p D_B).size ^ 4 ≤ (S.size NDTForm.size) ^ 4 :=
        Nat.pow_le_pow_left hIsz 4
      have h45 : (S.size NDTForm.size) ^ 4 ≤ (S.size NDTForm.size) ^ 5 :=
        Nat.pow_le_pow_right hSp (by decide)
      have h25 : (S.size NDTForm.size) ^ 2 ≤ (S.size NDTForm.size) ^ 5 :=
        Nat.pow_le_pow_right hSp (by decide)
      have h15 : 1 ≤ (S.size NDTForm.size) ^ 5 := Nat.one_le_pow 5 _ hSp
      have hpow : t₁.size ^ 5 + t₂.size ^ 5 + (S.size NDTForm.size) ^ 5 ≤
          (t₁.size + t₂.size + S.size NDTForm.size) ^ 5 := add3_pow_le (by omega)
      have hc1sz : (BDKSeq.mk S'.ant (.atom p :: S'.suc)).size BDKLKForm.size =
          S'.size BDKLKForm.size + 1 := by simp [BDKSeq.size, BDKLKForm.size]; omega
      have hc2sz : (BDKSeq.mk (.atom p :: S'.ant) S'.suc).size BDKLKForm.size =
          S'.size BDKLKForm.size + 1 := by simp [BDKSeq.size, BDKLKForm.size]; omega
      simp only [c3, c2, c1, TreeBDKLK.size, TreeLNDT.size, hc1sz, hc2sz]
      dsimp only [S']
      omega
  | .decL t₁ t₂ A B p S, hv, ha => by
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := treeLNDT_nf_to_tree2LK t₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := treeLNDT_nf_to_tree2LK t₂ hv.1.1.1.1.1.2 ha.1.2
      have hSnf := ha.2
      simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hSnf
      have hInf : (NDTForm.ite A p B).isNormalForm = true := hSnf.1 _ hv.1.1.1.1.2
      simp only [NDTForm.isNormalForm, NDTForm.isDT, Bool.and_eq_true] at hInf
      let D_A := ndtToDT A; let D_B := ndtToDT B
      have hFA : ndtNFToDNF A = lkOrList (dtTms D_A) := ndtNFToDNF_of_isDT A hInf.1
      have hFB : ndtNFToDNF B = lkOrList (dtTms D_B) := ndtNFToDNF_of_isDT B hInf.2
      have hFI : ndtNFToDNF (.ite A p B) = lkOrList (dtTms (D_A.ite p D_B)) := rfl
      obtain ⟨gL, hvgL, hagL, hseqgL, hszgL⟩ := tree2LK_decL_left D_A D_B p
      obtain ⟨gR, hvgR, hagR, hseqgR, hszgR⟩ := tree2LK_decL_right D_A D_B p
      let S' := seqNDTToDNF S
      have hS'd2 := seqNDTToDNF_isDepth2 S
      simp only [BDKSeq.allForm, Bool.and_eq_true] at hS'd2
      have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
      let c1 := TreeBDKLK.cut gL u₁ (ndtNFToDNF A) ⟨S'.ant, .atom p :: S'.suc⟩
      let c2 := TreeBDKLK.cut gR u₂ (ndtNFToDNF B) ⟨.atom p :: S'.ant, S'.suc⟩
      let c3 := TreeBDKLK.cut c1 c2 (.atom p) S'
      have hImem : lkOrList (dtTms (D_A.ite p D_B)) ∈ S'.ant :=
        hFI ▸ List.mem_map_of_mem hv.1.1.1.1.2
      have hvc1 : c1.isValid = true := TreeBDKLK.isValid_cut hvgL hvu₁
        (by rw [hseqgL]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact hImem)
        (by rw [hseqgL, ← hFA]; intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'
            · exact List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (by rw [hsequ₁]; intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
            rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with rfl | hXa
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hXa))
        (by rw [hsequ₁]; intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
            rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs))
      have hvc2 : c2.isValid = true := TreeBDKLK.isValid_cut hvgR hvu₂
        (by rw [hseqgR]; intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · exact List.mem_cons_of_mem _ hImem
            · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
        (by rw [hseqgR, ← hFB]; sub_lk)
        (by rw [hsequ₂]; intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
            rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hX'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hX' with rfl | hXa
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hXa)))
        (by rw [hsequ₂]; intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
            exact List.mem_map_of_mem (hv.2 Y hY))
      refine ⟨c3, TreeBDKLK.isValid_cut hvc1 hvc2 (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk),
        by simp [c3, c2, c1, S', TreeBDKLK.allForm, hau₁, hau₂, hagL, hagR, BDKSeq.allForm,
          hS'd2.1, hS'd2.2, hpd2], rfl, ?_⟩
      have hIsz : (D_A.ite p D_B).size ≤ S.size NDTForm.size := by
        have h1 := ndtToDT_size_le (.ite A p B)
        have h2 := mem_sz_le_sum NDTForm.size hv.1.1.1.1.2
        dsimp only [D_A, D_B, ndtToDT] at *; simp only [BDKSeq.size] at *; omega
      have hS'sz := seqNDTToDNF_size_le S
      have hSp := S.size_pos NDTForm.size
      have hI4 : (D_A.ite p D_B).size ^ 4 ≤ (S.size NDTForm.size) ^ 4 :=
        Nat.pow_le_pow_left hIsz 4
      have h45 : (S.size NDTForm.size) ^ 4 ≤ (S.size NDTForm.size) ^ 5 :=
        Nat.pow_le_pow_right hSp (by decide)
      have h25 : (S.size NDTForm.size) ^ 2 ≤ (S.size NDTForm.size) ^ 5 :=
        Nat.pow_le_pow_right hSp (by decide)
      have h15 : 1 ≤ (S.size NDTForm.size) ^ 5 := Nat.one_le_pow 5 _ hSp
      have hpow : t₁.size ^ 5 + t₂.size ^ 5 + (S.size NDTForm.size) ^ 5 ≤
          (t₁.size + t₂.size + S.size NDTForm.size) ^ 5 := add3_pow_le (by omega)
      have hc1sz : (BDKSeq.mk S'.ant (.atom p :: S'.suc)).size BDKLKForm.size =
          S'.size BDKLKForm.size + 1 := by simp [BDKSeq.size, BDKLKForm.size]; omega
      have hc2sz : (BDKSeq.mk (.atom p :: S'.ant) S'.suc).size BDKLKForm.size =
          S'.size BDKLKForm.size + 1 := by simp [BDKSeq.size, BDKLKForm.size]; omega
      simp only [c3, c2, c1, TreeBDKLK.size, TreeLNDT.size, hc1sz, hc2sz]
      dsimp only [S']
      omega

/-- **Theorem 4.9 (`LNDT_NF ≤_p 2-LK`):** Every normal-form DAG `LNDT` proof translates into a
polynomial-size DAG `2-LK` proof of `seqNDTToDNF goal`. -/
theorem dagLNDT_nf_to_dag2LK {n : Nat} {goal : BDKSeq (NDTForm n)} (π : LNDTProof goal)
    (hnf : π.steps.all (fun s => s.sequent.allForm NDTForm.isNormalForm) = true) :
    ∃ p : RestrictedBDKLKProof BDKLKForm.isDepth2 (seqNDTToDNF goal),
      p.proof.size ≤ 410 * π.size ^ 5 := by
  have hcompile : ∀ (prev : List (BDKSeq (NDTForm n))) (ss : List (LNDTStep n))
      (b : LKBuf n BDKLKForm.isDepth2) (idxMap : Nat → Nat),
      lndtStepsValid prev ss = true →
      ss.all (fun s => s.sequent.allForm NDTForm.isNormalForm) = true →
      (∀ i S, getElem? prev i = some S → b.seqAt (idxMap i) = some (seqNDTToDNF S)) →
      ∃ (b' : LKBuf n BDKLKForm.isDepth2) (idxMap' : Nat → Nat),
        (∀ i S, getElem? (prev ++ ss.map LNDTStep.sequent) i = some S →
          b'.seqAt (idxMap' i) = some (seqNDTToDNF S)) ∧
        b'.size ≤ b.size +
          400 * ((ss.map (fun s => s.sequent.size NDTForm.size)).sum) ^ 5 := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro b idxMap _ _ hmap; exact ⟨b, idxMap, by simpa using hmap, by simp⟩
    | cons s rest ih =>
        intro b idxMap hval hall hmap
        simp only [lndtStepsValid, List.all_cons, Bool.and_eq_true] at hval hall
        have hstep : ∃ (b1 : LKBuf n BDKLKForm.isDepth2) (newIdx : Nat),
            (∀ i S, getElem? prev i = some S → b1.seqAt (idxMap i) = some (seqNDTToDNF S)) ∧
            b1.seqAt newIdx = some (seqNDTToDNF s.sequent) ∧
            b1.size ≤ b.size + 400 * (s.sequent.size NDTForm.size) ^ 5 := by
          have push1 (st : BDKSepLKStep n)
              (hv : st.isValid (b.steps.map BDKSepLKStep.sequent) = true)
              (hseq : st.sequent = seqNDTToDNF s.sequent) :
              ∃ (b1 : LKBuf n BDKLKForm.isDepth2) (newIdx : Nat),
                (∀ i S, getElem? prev i = some S → b1.seqAt (idxMap i) = some (seqNDTToDNF S)) ∧
                b1.seqAt newIdx = some (seqNDTToDNF s.sequent) ∧
                b1.size ≤ b.size + 400 * (s.sequent.size NDTForm.size) ^ 5 := by
            have hp : st.sequent.allForm BDKLKForm.isDepth2 = true := hseq ▸ seqNDTToDNF_isDepth2 _
            refine ⟨b.push st hv hp, b.steps.length, fun i S h => b.push_old st hv hp (hmap i S h),
              by rw [b.push_new, hseq], ?_⟩
            rw [b.push_size, hseq]
            have h1 := seqNDTToDNF_size_le s.sequent
            have hSp := s.sequent.size_pos NDTForm.size
            have h25 : (s.sequent.size NDTForm.size) ^ 2 ≤ (s.sequent.size NDTForm.size) ^ 5 :=
              Nat.pow_le_pow_right hSp (by decide)
            omega
          cases s with
          | axId p S =>
              simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
              exact push1 (.axId p (seqNDTToDNF S))
                (by simp only [BDKSepLKStep.isValid, seqNDTToDNF, Bool.and_eq_true]
                    exact ⟨by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hval.1.1,
                           by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hval.1.2⟩) rfl
          | axEM p S =>
              simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
              exact push1 (.axEM p (seqNDTToDNF S))
                (by simp only [BDKSepLKStep.isValid, seqNDTToDNF, Bool.and_eq_true]
                    exact ⟨by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hval.1.1,
                           by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hval.1.2⟩) rfl
          | axContra p S =>
              simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
              exact push1 (.axContra p (seqNDTToDNF S))
                (by simp only [BDKSepLKStep.isValid, seqNDTToDNF, Bool.and_eq_true]
                    exact ⟨by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hval.1.1,
                           by simpa [ndtNFToDNF_atom] using List.mem_map_of_mem (f := ndtNFToDNF) hval.1.2⟩) rfl
          | axFalse S =>
              simp only [LNDTStep.isValid, decide_eq_true_eq] at hval
              exact push1 (.axFalse (seqNDTToDNF S))
                (by simp only [BDKSepLKStep.isValid, seqNDTToDNF]
                    simpa [ndtNFToDNF_const] using List.mem_map_of_mem (f := ndtNFToDNF) hval.1) rfl
          | axTrue S =>
              simp only [LNDTStep.isValid, decide_eq_true_eq] at hval
              exact push1 (.axTrue (seqNDTToDNF S))
                (by simp only [BDKSepLKStep.isValid, seqNDTToDNF]
                    simpa [ndtNFToDNF_const] using List.mem_map_of_mem (f := ndtNFToDNF) hval.1) rfl
          | struct i S =>
              dsimp only [LNDTStep.isValid] at hval
              cases h1 : getElem? prev i with
              | none => simp [h1] at hval
              | some S₁ =>
                  simp only [h1, Bool.and_eq_true, listSubBool_eq_true_iff] at hval
                  have hm1 := hmap i S₁ h1; dsimp only [LKBuf.seqAt] at hm1
                  exact push1 (.struct (idxMap i) (seqNDTToDNF S))
                    (by simp only [BDKSepLKStep.isValid, hm1, Bool.and_eq_true,
                          listSubBool_eq_true_iff]
                        exact ⟨map_sub ndtNFToDNF hval.1.1, map_sub ndtNFToDNF hval.1.2⟩) rfl
          | cut i₁ i₂ A S =>
              dsimp only [LNDTStep.isValid] at hval
              cases h1 : getElem? prev i₁ with
              | none => simp [h1] at hval
              | some S₁ =>
                  cases h2 : getElem? prev i₂ with
                  | none => simp [h1, h2] at hval
                  | some S₂ =>
                      simp only [h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff] at hval
                      have hm1 := hmap i₁ S₁ h1; have hm2 := hmap i₂ S₂ h2
                      dsimp only [LKBuf.seqAt] at hm1 hm2
                      exact push1 (.cut (idxMap i₁) (idxMap i₂) (ndtNFToDNF A) (seqNDTToDNF S))
                        (by simp only [BDKSepLKStep.isValid, hm1, hm2, Bool.and_eq_true,
                              listSubBool_eq_true_iff]
                            exact ⟨⟨⟨map_sub ndtNFToDNF hval.1.1.1.1,
                              map_cons_sub ndtNFToDNF hval.1.1.1.2⟩,
                              map_cons_sub ndtNFToDNF hval.1.1.2⟩,
                              map_sub ndtNFToDNF hval.1.2⟩) rfl
          | orL i₁ i₂ A B S =>
              dsimp only [LNDTStep.isValid] at hval
              cases h1 : getElem? prev i₁ with
              | none => simp [h1] at hval
              | some S₁ =>
                  cases h2 : getElem? prev i₂ with
                  | none => simp [h1, h2] at hval
                  | some S₂ =>
                      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq,
                        listSubBool_eq_true_iff] at hval
                      have hm1 := hmap i₁ S₁ h1; have hm2 := hmap i₂ S₂ h2
                      dsimp only [LKBuf.seqAt] at hm1 hm2
                      exact push1 (.orL (idxMap i₁) (idxMap i₂) (ndtNFToDNF A) (ndtNFToDNF B)
                          (seqNDTToDNF S))
                        (by simp only [BDKSepLKStep.isValid, hm1, hm2, Bool.and_eq_true,
                              decide_eq_true_eq, listSubBool_eq_true_iff]
                            exact ⟨⟨⟨⟨List.mem_map_of_mem hval.1.1.1.1.1,
                              map_cons_sub ndtNFToDNF hval.1.1.1.1.2⟩,
                              map_sub ndtNFToDNF hval.1.1.1.2⟩,
                              map_cons_sub ndtNFToDNF hval.1.1.2⟩,
                              map_sub ndtNFToDNF hval.1.2⟩) rfl
          | orR i A B S =>
              dsimp only [LNDTStep.isValid] at hval
              cases h1 : getElem? prev i with
              | none => simp [h1] at hval
              | some S₁ =>
                  simp only [h1, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hval
                  have hm1 := hmap i S₁ h1; dsimp only [LKBuf.seqAt] at hm1
                  exact push1 (.orR (idxMap i) (ndtNFToDNF A) (ndtNFToDNF B) (seqNDTToDNF S))
                    (by simp only [BDKSepLKStep.isValid, hm1, Bool.and_eq_true,
                          decide_eq_true_eq, listSubBool_eq_true_iff]
                        refine ⟨⟨List.mem_map_of_mem hval.1.1.1, ?_⟩, ?_⟩
                        · intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
                          exact List.mem_map_of_mem (hval.1.1.2 X hX)
                        · intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
                          rcases List.mem_cons.mp (hval.1.2 Y hY) with rfl | hY'
                          · exact List.mem_cons_self
                          · rcases List.mem_cons.mp hY' with rfl | hYs
                            · exact List.mem_cons_of_mem _ List.mem_cons_self
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                (List.mem_map_of_mem hYs))) rfl
          | decR i₁ i₂ A B p S =>
              dsimp only [LNDTStep.isValid] at hval
              cases h1 : getElem? prev i₁ with
              | none => simp [h1] at hval
              | some S₁ =>
                  cases h2 : getElem? prev i₂ with
                  | none => simp [h1, h2] at hval
                  | some S₂ =>
                      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq,
                        listSubBool_eq_true_iff] at hval
                      have hSnf := hall.1
                      simp only [LNDTStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                        List.all_eq_true] at hSnf
                      have hInf : (NDTForm.ite A p B).isNormalForm = true :=
                        hSnf.2 _ hval.1.1.1.1.1
                      simp only [NDTForm.isNormalForm, NDTForm.isDT, Bool.and_eq_true] at hInf
                      let D_A := ndtToDT A; let D_B := ndtToDT B
                      have hFA : ndtNFToDNF A = lkOrList (dtTms D_A) := ndtNFToDNF_of_isDT A hInf.1
                      have hFB : ndtNFToDNF B = lkOrList (dtTms D_B) := ndtNFToDNF_of_isDT B hInf.2
                      have hFI : ndtNFToDNF (.ite A p B) = lkOrList (dtTms (D_A.ite p D_B)) := rfl
                      obtain ⟨gL, hvgL, hagL, hseqgL, hszgL⟩ := tree2LK_decR_left D_A D_B p
                      obtain ⟨gR, hvgR, hagR, hseqgR, hszgR⟩ := tree2LK_decR_right D_A D_B p
                      let S' := seqNDTToDNF S
                      have hS'd2 := seqNDTToDNF_isDepth2 S
                      simp only [BDKSeq.allForm, Bool.and_eq_true] at hS'd2
                      have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
                      have hImem : lkOrList (dtTms (D_A.ite p D_B)) ∈ S'.suc :=
                        hFI ▸ List.mem_map_of_mem hval.1.1.1.1.1
                      let b1 := b.pushTree gL hvgL hagL
                      let igL := b1.steps.length - 1
                      have higL : b1.seqAt igL = some gL.sequent := b.pushTree_new gL hvgL hagL
                      have hm1_1 : b1.seqAt (idxMap i₁) = some (seqNDTToDNF S₁) :=
                        b.pushTree_old gL hvgL hagL (hmap i₁ S₁ h1)
                      let st1 := BDKSepLKStep.cut (idxMap i₁) igL (ndtNFToDNF A)
                        ⟨S'.ant, .atom p :: S'.suc⟩
                      have hv1 : st1.isValid (b1.steps.map BDKSepLKStep.sequent) = true := by
                        dsimp only [LKBuf.seqAt] at hm1_1 higL
                        simp only [st1, igL, b1, BDKSepLKStep.isValid, hm1_1, higL, Bool.and_eq_true,
                          listSubBool_eq_true_iff]
                        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                        · intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
                          exact List.mem_map_of_mem (hval.1.1.1.1.2 X hX)
                        · intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
                          rcases List.mem_cons.mp (hval.1.1.1.2 Y hY) with rfl | hY'
                          · exact List.mem_cons_self
                          · rcases List.mem_cons.mp hY' with rfl | hYs
                            · exact List.mem_cons_of_mem _ List.mem_cons_self
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                (List.mem_map_of_mem hYs))
                        · rw [hseqgL, ← hFA]; sub_lk
                        · rw [hseqgL]; intro Y hY
                          rcases List.mem_cons.mp hY with rfl | hY'
                          · exact List.mem_cons_of_mem _ hImem
                          · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_self
                      have hp1 : st1.sequent.allForm BDKLKForm.isDepth2 = true := by
                        simp [st1, S', BDKSepLKStep.sequent, BDKSeq.allForm, hS'd2.1, hS'd2.2, hpd2]
                      let b2 := b1.push st1 hv1 hp1
                      let ic1 := b1.steps.length
                      have hic1_2 : b2.seqAt ic1 = some ⟨S'.ant, .atom p :: S'.suc⟩ :=
                        b1.push_new st1 hv1 hp1
                      let b3 := b2.pushTree gR hvgR hagR
                      let igR := b3.steps.length - 1
                      have higR : b3.seqAt igR = some gR.sequent := b2.pushTree_new gR hvgR hagR
                      have hm2_3 : b3.seqAt (idxMap i₂) = some (seqNDTToDNF S₂) :=
                        b2.pushTree_old gR hvgR hagR (b1.push_old st1 hv1 hp1
                          (b.pushTree_old gL hvgL hagL (hmap i₂ S₂ h2)))
                      let st2 := BDKSepLKStep.cut (idxMap i₂) igR (ndtNFToDNF B)
                        ⟨.atom p :: S'.ant, S'.suc⟩
                      have hv2 : st2.isValid (b3.steps.map BDKSepLKStep.sequent) = true := by
                        dsimp only [LKBuf.seqAt] at hm2_3 higR
                        simp only [st2, igR, b3, BDKSepLKStep.isValid, hm2_3, higR, Bool.and_eq_true,
                          listSubBool_eq_true_iff]
                        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                        · intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
                          rcases List.mem_cons.mp (hval.1.1.2 X hX) with rfl | hXa
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hXa)
                        · intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
                          rcases List.mem_cons.mp (hval.1.2 Y hY) with rfl | hYs
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)
                        · rw [hseqgR, ← hFB]; intro X hX
                          rcases List.mem_cons.mp hX with rfl | hX'
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self
                        · rw [hseqgR]; intro Y hY
                          obtain rfl := List.mem_singleton.mp hY; exact hImem
                      have hp2 : st2.sequent.allForm BDKLKForm.isDepth2 = true := by
                        simp [st2, S', BDKSepLKStep.sequent, BDKSeq.allForm, hS'd2.1, hS'd2.2, hpd2]
                      let b4 := b3.push st2 hv2 hp2
                      let ic2 := b3.steps.length
                      have hic1_4 : b4.seqAt ic1 = some ⟨S'.ant, .atom p :: S'.suc⟩ :=
                        b3.push_old st2 hv2 hp2 (b2.pushTree_old gR hvgR hagR hic1_2)
                      have hic2_4 : b4.seqAt ic2 = some ⟨.atom p :: S'.ant, S'.suc⟩ :=
                        b3.push_new st2 hv2 hp2
                      let st3 := BDKSepLKStep.cut ic1 ic2 (.atom p) S'
                      have hv3 : st3.isValid (b4.steps.map BDKSepLKStep.sequent) = true := by
                        dsimp only [LKBuf.seqAt] at hic1_4 hic2_4
                        simp only [st3, ic1, ic2, b4, BDKSepLKStep.isValid, hic1_4, hic2_4,
                          Bool.and_eq_true, listSubBool_eq_true_iff]
                        exact ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun _ h => h⟩, fun _ h => h⟩
                      have hp3 : st3.sequent.allForm BDKLKForm.isDepth2 = true :=
                        seqNDTToDNF_isDepth2 S
                      let b5 := b4.push st3 hv3 hp3
                      refine ⟨b5, b4.steps.length,
                        fun i T hT => b4.push_old st3 hv3 hp3 (b3.push_old st2 hv2 hp2
                          (b2.pushTree_old gR hvgR hagR (b1.push_old st1 hv1 hp1
                            (b.pushTree_old gL hvgL hagL (hmap i T hT))))),
                        b4.push_new st3 hv3 hp3, ?_⟩
                      have hsz5 : b5.size = b.size + gL.size + st1.sequent.size BDKLKForm.size +
                          gR.size + st2.sequent.size BDKLKForm.size +
                          st3.sequent.size BDKLKForm.size := by
                        dsimp only [b5, b4, b3, b2, b1]
                        rw [LKBuf.push_size, LKBuf.push_size, LKBuf.pushTree_size,
                          LKBuf.push_size, LKBuf.pushTree_size]
                      have hIsz : (D_A.ite p D_B).size ≤ S.size NDTForm.size := by
                        have h1' := ndtToDT_size_le (.ite A p B)
                        have h2' := mem_sz_le_sum NDTForm.size hval.1.1.1.1.1
                        dsimp only [D_A, D_B, ndtToDT] at *; simp only [BDKSeq.size] at *; omega
                      have hS'sz := seqNDTToDNF_size_le S
                      have hSp := S.size_pos NDTForm.size
                      have hI4 : (D_A.ite p D_B).size ^ 4 ≤ (S.size NDTForm.size) ^ 4 :=
                        Nat.pow_le_pow_left hIsz 4
                      have h45 : (S.size NDTForm.size) ^ 4 ≤ (S.size NDTForm.size) ^ 5 :=
                        Nat.pow_le_pow_right hSp (by decide)
                      have h25 : (S.size NDTForm.size) ^ 2 ≤ (S.size NDTForm.size) ^ 5 :=
                        Nat.pow_le_pow_right hSp (by decide)
                      have h15 : 1 ≤ (S.size NDTForm.size) ^ 5 := Nat.one_le_pow 5 _ hSp
                      have hst1sz : st1.sequent.size BDKLKForm.size = S'.size BDKLKForm.size + 1 := by
                        simp [st1, BDKSepLKStep.sequent, BDKSeq.size, BDKLKForm.size]; omega
                      have hst2sz : st2.sequent.size BDKLKForm.size = S'.size BDKLKForm.size + 1 := by
                        simp [st2, BDKSepLKStep.sequent, BDKSeq.size, BDKLKForm.size]; omega
                      have hst3sz : st3.sequent.size BDKLKForm.size = S'.size BDKLKForm.size := rfl
                      rw [hst1sz, hst2sz, hst3sz] at hsz5
                      dsimp only [S'] at hsz5
                      simp only [LNDTStep.sequent]
                      omega
          | decL i₁ i₂ A B p S =>
              dsimp only [LNDTStep.isValid] at hval
              cases h1 : getElem? prev i₁ with
              | none => simp [h1] at hval
              | some S₁ =>
                  cases h2 : getElem? prev i₂ with
                  | none => simp [h1, h2] at hval
                  | some S₂ =>
                      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq,
                        listSubBool_eq_true_iff] at hval
                      have hSnf := hall.1
                      simp only [LNDTStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                        List.all_eq_true] at hSnf
                      have hInf : (NDTForm.ite A p B).isNormalForm = true :=
                        hSnf.1 _ hval.1.1.1.1.1
                      simp only [NDTForm.isNormalForm, NDTForm.isDT, Bool.and_eq_true] at hInf
                      let D_A := ndtToDT A; let D_B := ndtToDT B
                      have hFA : ndtNFToDNF A = lkOrList (dtTms D_A) := ndtNFToDNF_of_isDT A hInf.1
                      have hFB : ndtNFToDNF B = lkOrList (dtTms D_B) := ndtNFToDNF_of_isDT B hInf.2
                      have hFI : ndtNFToDNF (.ite A p B) = lkOrList (dtTms (D_A.ite p D_B)) := rfl
                      obtain ⟨gL, hvgL, hagL, hseqgL, hszgL⟩ := tree2LK_decL_left D_A D_B p
                      obtain ⟨gR, hvgR, hagR, hseqgR, hszgR⟩ := tree2LK_decL_right D_A D_B p
                      let S' := seqNDTToDNF S
                      have hS'd2 := seqNDTToDNF_isDepth2 S
                      simp only [BDKSeq.allForm, Bool.and_eq_true] at hS'd2
                      have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
                      have hImem : lkOrList (dtTms (D_A.ite p D_B)) ∈ S'.ant :=
                        hFI ▸ List.mem_map_of_mem hval.1.1.1.1.1
                      let b1 := b.pushTree gL hvgL hagL
                      let igL := b1.steps.length - 1
                      have higL : b1.seqAt igL = some gL.sequent := b.pushTree_new gL hvgL hagL
                      have hm1_1 : b1.seqAt (idxMap i₁) = some (seqNDTToDNF S₁) :=
                        b.pushTree_old gL hvgL hagL (hmap i₁ S₁ h1)
                      let st1 := BDKSepLKStep.cut igL (idxMap i₁) (ndtNFToDNF A)
                        ⟨S'.ant, .atom p :: S'.suc⟩
                      have hv1 : st1.isValid (b1.steps.map BDKSepLKStep.sequent) = true := by
                        dsimp only [LKBuf.seqAt] at hm1_1 higL
                        simp only [st1, igL, b1, BDKSepLKStep.isValid, hm1_1, higL, Bool.and_eq_true,
                          listSubBool_eq_true_iff]
                        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                        · rw [hseqgL]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact hImem
                        · rw [hseqgL, ← hFA]; intro Y hY
                          rcases List.mem_cons.mp hY with rfl | hY'
                          · exact List.mem_cons_self
                          · obtain rfl := List.mem_singleton.mp hY'
                            exact List.mem_cons_of_mem _ List.mem_cons_self
                        · intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
                          rcases List.mem_cons.mp (hval.1.1.1.1.2 X hX) with rfl | hXa
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hXa)
                        · intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
                          rcases List.mem_cons.mp (hval.1.1.1.2 Y hY) with rfl | hYs
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)
                      have hp1 : st1.sequent.allForm BDKLKForm.isDepth2 = true := by
                        simp [st1, S', BDKSepLKStep.sequent, BDKSeq.allForm, hS'd2.1, hS'd2.2, hpd2]
                      let b2 := b1.push st1 hv1 hp1
                      let ic1 := b1.steps.length
                      have hic1_2 : b2.seqAt ic1 = some ⟨S'.ant, .atom p :: S'.suc⟩ :=
                        b1.push_new st1 hv1 hp1
                      let b3 := b2.pushTree gR hvgR hagR
                      let igR := b3.steps.length - 1
                      have higR : b3.seqAt igR = some gR.sequent := b2.pushTree_new gR hvgR hagR
                      have hm2_3 : b3.seqAt (idxMap i₂) = some (seqNDTToDNF S₂) :=
                        b2.pushTree_old gR hvgR hagR (b1.push_old st1 hv1 hp1
                          (b.pushTree_old gL hvgL hagL (hmap i₂ S₂ h2)))
                      let st2 := BDKSepLKStep.cut igR (idxMap i₂) (ndtNFToDNF B)
                        ⟨.atom p :: S'.ant, S'.suc⟩
                      have hv2 : st2.isValid (b3.steps.map BDKSepLKStep.sequent) = true := by
                        dsimp only [LKBuf.seqAt] at hm2_3 higR
                        simp only [st2, igR, b3, BDKSepLKStep.isValid, hm2_3, higR, Bool.and_eq_true,
                          listSubBool_eq_true_iff]
                        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                        · rw [hseqgR]; intro X hX
                          rcases List.mem_cons.mp hX with rfl | hX'
                          · exact List.mem_cons_of_mem _ hImem
                          · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self
                        · rw [hseqgR, ← hFB]; sub_lk
                        · intro F hF; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hF
                          rcases List.mem_cons.mp (hval.1.1.2 X hX) with rfl | hX'
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · rcases List.mem_cons.mp hX' with rfl | hXa
                            · exact List.mem_cons_self
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                (List.mem_map_of_mem hXa))
                        · intro F hF; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hF
                          exact List.mem_map_of_mem (hval.1.2 Y hY)
                      have hp2 : st2.sequent.allForm BDKLKForm.isDepth2 = true := by
                        simp [st2, S', BDKSepLKStep.sequent, BDKSeq.allForm, hS'd2.1, hS'd2.2, hpd2]
                      let b4 := b3.push st2 hv2 hp2
                      let ic2 := b3.steps.length
                      have hic1_4 : b4.seqAt ic1 = some ⟨S'.ant, .atom p :: S'.suc⟩ :=
                        b3.push_old st2 hv2 hp2 (b2.pushTree_old gR hvgR hagR hic1_2)
                      have hic2_4 : b4.seqAt ic2 = some ⟨.atom p :: S'.ant, S'.suc⟩ :=
                        b3.push_new st2 hv2 hp2
                      let st3 := BDKSepLKStep.cut ic1 ic2 (.atom p) S'
                      have hv3 : st3.isValid (b4.steps.map BDKSepLKStep.sequent) = true := by
                        dsimp only [LKBuf.seqAt] at hic1_4 hic2_4
                        simp only [st3, ic1, ic2, b4, BDKSepLKStep.isValid, hic1_4, hic2_4,
                          Bool.and_eq_true, listSubBool_eq_true_iff]
                        exact ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun _ h => h⟩, fun _ h => h⟩
                      have hp3 : st3.sequent.allForm BDKLKForm.isDepth2 = true :=
                        seqNDTToDNF_isDepth2 S
                      let b5 := b4.push st3 hv3 hp3
                      refine ⟨b5, b4.steps.length,
                        fun i T hT => b4.push_old st3 hv3 hp3 (b3.push_old st2 hv2 hp2
                          (b2.pushTree_old gR hvgR hagR (b1.push_old st1 hv1 hp1
                            (b.pushTree_old gL hvgL hagL (hmap i T hT))))),
                        b4.push_new st3 hv3 hp3, ?_⟩
                      have hsz5 : b5.size = b.size + gL.size + st1.sequent.size BDKLKForm.size +
                          gR.size + st2.sequent.size BDKLKForm.size +
                          st3.sequent.size BDKLKForm.size := by
                        dsimp only [b5, b4, b3, b2, b1]
                        rw [LKBuf.push_size, LKBuf.push_size, LKBuf.pushTree_size,
                          LKBuf.push_size, LKBuf.pushTree_size]
                      have hIsz : (D_A.ite p D_B).size ≤ S.size NDTForm.size := by
                        have h1' := ndtToDT_size_le (.ite A p B)
                        have h2' := mem_sz_le_sum NDTForm.size hval.1.1.1.1.1
                        dsimp only [D_A, D_B, ndtToDT] at *; simp only [BDKSeq.size] at *; omega
                      have hS'sz := seqNDTToDNF_size_le S
                      have hSp := S.size_pos NDTForm.size
                      have hI4 : (D_A.ite p D_B).size ^ 4 ≤ (S.size NDTForm.size) ^ 4 :=
                        Nat.pow_le_pow_left hIsz 4
                      have h45 : (S.size NDTForm.size) ^ 4 ≤ (S.size NDTForm.size) ^ 5 :=
                        Nat.pow_le_pow_right hSp (by decide)
                      have h25 : (S.size NDTForm.size) ^ 2 ≤ (S.size NDTForm.size) ^ 5 :=
                        Nat.pow_le_pow_right hSp (by decide)
                      have h15 : 1 ≤ (S.size NDTForm.size) ^ 5 := Nat.one_le_pow 5 _ hSp
                      have hst1sz : st1.sequent.size BDKLKForm.size = S'.size BDKLKForm.size + 1 := by
                        simp [st1, BDKSepLKStep.sequent, BDKSeq.size, BDKLKForm.size]; omega
                      have hst2sz : st2.sequent.size BDKLKForm.size = S'.size BDKLKForm.size + 1 := by
                        simp [st2, BDKSepLKStep.sequent, BDKSeq.size, BDKLKForm.size]; omega
                      have hst3sz : st3.sequent.size BDKLKForm.size = S'.size BDKLKForm.size := rfl
                      rw [hst1sz, hst2sz, hst3sz] at hsz5
                      dsimp only [S'] at hsz5
                      simp only [LNDTStep.sequent]
                      omega
        obtain ⟨b1, newIdx, hold, hnew, hsz1⟩ := hstep
        let idxMap1 : Nat → Nat := fun j => if j = prev.length then newIdx else idxMap j
        have hmap1 : ∀ i S, getElem? (prev ++ [s.sequent]) i = some S →
            b1.seqAt (idxMap1 i) = some (seqNDTToDNF S) := by
          intro i S hi
          by_cases hlt : i < prev.length
          · rw [List.getElem?_append_left hlt] at hi
            dsimp only [idxMap1]; rw [ite_eq_right (by omega)]; exact hold i S hi
          · rw [List.getElem?_append_right (by omega)] at hi
            cases hsub : i - prev.length with
            | zero =>
                rw [hsub] at hi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi; dsimp only [idxMap1]; rw [ite_eq_left (by omega)]; exact hnew
            | succ k => rw [hsub] at hi; simp at hi
        obtain ⟨b', idxMap', hmap', hsz'⟩ := ih (prev ++ [s.sequent]) b1 idxMap1 hval.2 hall.2 hmap1
        refine ⟨b', idxMap', ?_, ?_⟩
        · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hmap'
        · have hpow : (s.sequent.size NDTForm.size) ^ 5 +
              ((rest.map (fun x => x.sequent.size NDTForm.size)).sum) ^ 5 ≤
              (s.sequent.size NDTForm.size +
                (rest.map (fun x => x.sequent.size NDTForm.size)).sum) ^ 5 :=
            add_pow_le (by omega)
          simp only [List.map_cons, List.sum_cons]
          omega
  let b0 : LKBuf n BDKLKForm.isDepth2 := { steps := [], valid := rfl, allP := rfl }
  obtain ⟨b1, idxMap, hmap, hsz1⟩ :=
    hcompile [] π.steps b0 (fun _ => 0) π.valid hnf (fun _ _ h => by simp at h)
  have hlast_get : getElem? (π.steps.map LNDTStep.sequent) (π.steps.length - 1) = some goal := by
    have hpos := List.length_pos_of_ne_nil π.nonempty
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
      ← List.getLast_eq_getElem π.nonempty, π.last_eq]
  have hm_last := hmap (π.steps.length - 1) goal (by simpa using hlast_get)
  have hfinv : (BDKSepLKStep.struct (idxMap (π.steps.length - 1)) (seqNDTToDNF goal)).isValid
      (b1.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at hm_last
    simp only [BDKSepLKStep.isValid, hm_last, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun _ h => h, fun _ h => h⟩
  let b2 := b1.push (.struct (idxMap (π.steps.length - 1)) (seqNDTToDNF goal))
    hfinv (seqNDTToDNF_isDepth2 goal)
  refine ⟨⟨{ steps := b2.steps, valid := b2.valid, nonempty := by simp [b2, LKBuf.push],
             last_eq := by simp [b2, LKBuf.push, BDKSepLKStep.sequent] }, b2.allP⟩, ?_⟩
  have hsz2 : b2.size = b1.size + (seqNDTToDNF goal).size BDKLKForm.size :=
    b1.push_size _ hfinv _
  have hgsz : goal.size NDTForm.size ≤ π.size := by
    simpa [LNDTProof.size, π.last_eq] using
      mem_sz_le_sum (fun x : LNDTStep n => x.sequent.size NDTForm.size) (List.getLast_mem π.nonempty)
  have hS'sz := seqNDTToDNF_size_le goal
  have hPpos : 1 ≤ π.size := Nat.le_trans (goal.size_pos NDTForm.size) hgsz
  have h25 : (goal.size NDTForm.size) ^ 2 ≤ π.size ^ 5 :=
    Nat.le_trans (Nat.pow_le_pow_left hgsz 2) (Nat.pow_le_pow_right hPpos (by decide))
  have hb0z : b0.size = 0 := rfl
  rw [hb0z, Nat.zero_add] at hsz1
  change b2.size ≤ 410 * (π.steps.map (fun s => s.sequent.size NDTForm.size)).sum ^ 5
  dsimp only [LNDTProof.size] at hgsz hPpos h25
  omega

/-- Low-cut `Tree-2-LK` CNF bridge: `[clauseToBDKLK c] ⟹ [lkOrList (dtTms (dtDisj c))]`. -/
theorem tree2LK_clause_to_dtDisj {n : Nat} :
    ∀ c : Clause n,
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
        t.sequent = ⟨[clauseToBDKLK c], [lkOrList (dtTms (dtDisj c))]⟩ ∧
        t.size ≤ 10000 * (c.length + 1) ^ 5
  | [] =>
      ⟨.axFalse ⟨[.const false], [.const false]⟩, by simp [TreeBDKLK.isValid],
       by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth2, BDKLKForm.isDNF,
          BDKLKForm.isTerm], rfl,
       by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]⟩
  | [p] =>
      ⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeBDKLK.isValid],
       by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth2, BDKLKForm.isDNF,
          BDKLKForm.isTerm], rfl,
       by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]⟩
  | p :: q :: ps => by
      obtain ⟨tih, hvih, haih, hseqih, hszih⟩ := tree2LK_clause_to_dtDisj (q :: ps)
      let Dq := dtDisj (q :: ps)
      let Dp := dtDisj (p :: q :: ps)
      have hDp_eq : Dp = Dq.ite p (.atom p) := rfl
      let Fp := lkOrList (dtTms Dp)
      have hFpd2 : Fp.isDepth2 = true := isDepth2_of_isDNF (isDNF_lkOrList _ (dtTms_isTerm _))
      have hpd2 : (BDKLKForm.atom p).isDepth2 = true := rfl
      have hCd2 : (clauseToBDKLK (p :: q :: ps)).isDepth2 = true :=
        isDepth2_of_isDNF (isDNF_of_isClause _ (isClause_clauseToBDKLK _))
      have hCqd2 : (clauseToBDKLK (q :: ps)).isDepth2 = true :=
        isDepth2_of_isDNF (isDNF_of_isClause _ (isClause_clauseToBDKLK _))
      have hmem : BDKLKForm.and (.atom p) (.atom p) ∈ dtTms Dp := by
        rw [hDp_eq]; exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨tin, hvin, hain, hseqin, hszin⟩ :=
        tree2LK_orList_intro (dtTms Dp) (.and (.atom p) (.atom p)) (dtTms_isTerm Dp) hmem
      let tp0 := TreeBDKLK.andR (.axId p ⟨[.atom p], [.atom p]⟩)
        (.axId p ⟨[.atom p], [.atom p]⟩) (.atom p) (.atom p)
        ⟨[.atom p], [.and (.atom p) (.atom p)]⟩
      let tp := TreeBDKLK.cut tp0 tin (.and (.atom p) (.atom p)) ⟨[.atom p], [Fp]⟩
      have hvtp : tp.isValid = true :=
        TreeBDKLK.isValid_cut
          (TreeBDKLK.isValid_andR (by simp [TreeBDKLK.isValid]) (by simp [TreeBDKLK.isValid])
            List.mem_cons_self (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk))
          hvin (by sub_lk) (by sub_lk) (by rw [hseqin]; sub_lk) (by rw [hseqin]; sub_lk)
      obtain ⟨gL, hvgL, hagL, hseqgL, hszgL⟩ := tree2LK_decR_left Dq (.atom p) p
      let tq1 := TreeBDKLK.cut tih gL (lkOrList (dtTms Dq)) ⟨[clauseToBDKLK (q :: ps)], [Fp, .atom p]⟩
      let tq := TreeBDKLK.cut tq1 tp (.atom p) ⟨[clauseToBDKLK (q :: ps)], [Fp]⟩
      have hvtq1 : tq1.isValid = true := TreeBDKLK.isValid_cut hvih hvgL
        (by rw [hseqih]; sub_lk) (by rw [hseqih]; sub_lk)
        (by rw [hseqgL]; sub_lk) (by rw [hseqgL]; sub_lk)
      have hvtq : tq.isValid = true := TreeBDKLK.isValid_cut hvtq1 hvtp
        (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk)
      let t := TreeBDKLK.orL tp tq (.atom p) (clauseToBDKLK (q :: ps))
        ⟨[clauseToBDKLK (p :: q :: ps)], [Fp]⟩
      have hppd2 : (BDKLKForm.and (.atom p) (.atom p)).isDepth2 = true := rfl
      refine ⟨t, TreeBDKLK.isValid_orL hvtp hvtq List.mem_cons_self
          (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk),
        by simp [t, tq, tq1, tp, tp0, TreeBDKLK.allForm, haih, hagL, hain, BDKSeq.allForm,
          hCd2, hCqd2, hFpd2, hpd2, hppd2],
        rfl, ?_⟩
      set k := ps.length + 2
      have hDpsz : Dp.size ≤ 2 * (k + 1) := by
        have := dtDisj_size_le (p :: q :: ps); dsimp only [Dp]
        simp only [List.length_cons] at this; omega
      have hFpsz : Fp.size ≤ 16 * (k + 1) ^ 2 := by
        have h1 := size_lkOrList_le (dtTms Dp); have h2 := dtTms_sum_le Dp
        have h3 := (dtTms_bounds Dp).1; nlinarith
      have hlenDp : (dtTms Dp).length ≤ 2 * (k + 1) := Nat.le_trans (dtTms_bounds Dp).1 hDpsz
      have hCqsz : (clauseToBDKLK (q :: ps)).size ≤ 2 * k + 1 := by
        have := size_clauseToBDKLK_le (q :: ps); simp only [List.length_cons] at this; omega
      have hCpsz : (clauseToBDKLK (p :: q :: ps)).size ≤ 2 * (k + 1) + 1 := by
        have := size_clauseToBDKLK_le (p :: q :: ps); simp only [List.length_cons] at this; omega
      have htin_le : tin.size ≤ 80 * (k + 1) ^ 3 := by
        simp only [BDKLKForm.size] at hszin
        have hmul : (dtTms Dp).length * (1 + 1 + 1 + (lkOrList (dtTms Dp)).size + 1) ≤
            (2 * (k + 1)) * (4 + 16 * (k + 1) ^ 2) :=
          Nat.mul_le_mul hlenDp (by dsimp only [Fp] at hFpsz; omega)
        have h3 : (2 * (k + 1)) * (4 + 16 * (k + 1) ^ 2) = 8 * (k + 1) + 32 * (k + 1) ^ 3 := by
          ring
        have h13 := le_cube (show 1 ≤ k + 1 by omega)
        have h03 : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        omega
      have hgL_le : gL.size ≤ 2560 * (k + 1) ^ 4 := by
        have hpow4 : (Dq.ite p (.atom p)).size ^ 4 ≤ (2 * (k + 1)) ^ 4 :=
          Nat.pow_le_pow_left (by simpa [← hDp_eq] using hDpsz) 4
        have hexp4 : (2 * (k + 1)) ^ 4 = 16 * (k + 1) ^ 4 := by ring
        omega
      simp only [t, tq, tq1, tp, tp0, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, BDKLKForm.size, List.length_cons, Nat.add_zero] at hszih ⊢
      have hdiff : (k + 1) ^ 5 = k ^ 5 + 5 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1 := by ring
      have h4le : (k + 1) ^ 4 ≤ 16 * k ^ 4 := by
        have h4 : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by ring
        have h34 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h24 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h14 : k ≤ k ^ 4 := by simpa using Nat.pow_le_pow_right (show 1 ≤ k by omega) (by decide : 1 ≤ 4)
        have h04 : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega)
        omega
      have h3le : (k + 1) ^ 3 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h2le : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h1le : k + 1 ≤ (k + 1) ^ 4 := by
        simpa using Nat.pow_le_pow_right (show 1 ≤ k + 1 by omega) (by decide : 1 ≤ 4)
      have h0le : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      have hk_eq : ps.length + 1 + 1 = k := by omega
      have hkp_eq : ps.length + 1 + 1 + 1 = k + 1 := by omega
      rw [hk_eq] at hszih; rw [hkp_eq]
      omega

/-! ## Section 2: `2-LK ≤_p LNDT` and `Tree-2-LK ≤_p Tree-LNDT` -/

/-- Translate a DNF `BDKLKForm` to a normal-form `NDTForm`: preserve top-level disjunctions and
convert each term/atom/constant leaf via `(depth1ToDT A).toNDT`. -/
def dnfToNDT {n : Nat} : BDKLKForm n → NDTForm n
  | .or A B => .or (dnfToNDT A) (dnfToNDT B)
  | A => (depth1ToDT A).toNDT

/-- Every image of `dnfToNDT` is in normal form (`isNormalForm = true`). -/
theorem dnfToNDT_isNormalForm {n : Nat} : ∀ A : BDKLKForm n, (dnfToNDT A).isNormalForm = true
  | .const _ => NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT _)
  | .atom _ => NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT _)
  | .and _ _ => NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT _)
  | .or A B => by
      simp only [dnfToNDT, NDTForm.isNormalForm, Bool.and_eq_true]
      exact ⟨dnfToNDT_isNormalForm A, dnfToNDT_isNormalForm B⟩

/-- `dnfToNDT` fixes literals. -/
theorem dnfToNDT_atom {n : Nat} (p : Lit n) : dnfToNDT (.atom p) = .atom p := rfl

/-- `dnfToNDT` fixes Boolean constants. -/
theorem dnfToNDT_const {n : Nat} (b : Bool) :
    dnfToNDT (.const b : BDKLKForm n) = .const b := by
  cases b <;> rfl

/-- On any term formula, `dnfToNDT` agrees with `(depth1ToDT A).toNDT`. -/
theorem dnfToNDT_of_isTerm {n : Nat} :
    ∀ A : BDKLKForm n, A.isTerm = true → dnfToNDT A = (depth1ToDT A).toNDT
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .and _ _, _ => rfl
  | .or _ _, h => by cases h

/-- Linear size bound `(dnfToNDT A).size ≤ 3 * A.size`. -/
theorem dnfToNDT_size_le {n : Nat} : ∀ A : BDKLKForm n, (dnfToNDT A).size ≤ 3 * A.size
  | .const b => by rw [dnfToNDT_const]; simp [NDTForm.size, BDKLKForm.size]
  | .atom p => by rw [dnfToNDT_atom]; simp [NDTForm.size, BDKLKForm.size]
  | .and A B => by
      have h1 := depth1ToDT_size_le (.and A B)
      have hpos := (BDKLKForm.and A B).size_pos
      simp only [dnfToNDT, DTForm.size_toNDT]; omega
  | .or A B => by
      have hA := dnfToNDT_size_le A; have hB := dnfToNDT_size_le B
      simp only [dnfToNDT, NDTForm.size, BDKLKForm.size]; omega

/-- Translate a depth-2 `BDKLKForm` sequent to a normal-form `NDTForm` sequent: keep DNF formulas
on their side via `dnfToNDT` and move non-DNF CNF formulas to the opposite side as
`dnfToNDT A.neg`. -/
def seq2LKToNDT {n : Nat} (S : BDKSeq (BDKLKForm n)) : BDKSeq (NDTForm n) :=
  ⟨(S.ant.filter BDKLKForm.isDNF).map dnfToNDT ++
   (S.suc.filter (fun A => !A.isDNF)).map (fun A => dnfToNDT A.neg),
   (S.suc.filter BDKLKForm.isDNF).map dnfToNDT ++
   (S.ant.filter (fun A => !A.isDNF)).map (fun A => dnfToNDT A.neg)⟩

/-- Every formula in `seq2LKToNDT S` is in normal form. -/
theorem seq2LKToNDT_isNormalForm {n : Nat} (S : BDKSeq (BDKLKForm n)) :
    (seq2LKToNDT S).allForm NDTForm.isNormalForm = true := by
  simp only [seq2LKToNDT, BDKSeq.allForm, List.all_append, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨fun X hX => by obtain ⟨A, _, rfl⟩ := List.mem_map.mp hX; exact dnfToNDT_isNormalForm A,
          fun X hX => by obtain ⟨A, _, rfl⟩ := List.mem_map.mp hX; exact dnfToNDT_isNormalForm _⟩,
         ⟨fun X hX => by obtain ⟨A, _, rfl⟩ := List.mem_map.mp hX; exact dnfToNDT_isNormalForm A,
          fun X hX => by obtain ⟨A, _, rfl⟩ := List.mem_map.mp hX; exact dnfToNDT_isNormalForm _⟩⟩

/-- Linear size bound on `seq2LKToNDT S`. -/
theorem seq2LKToNDT_size_le {n : Nat} (S : BDKSeq (BDKLKForm n)) :
    (seq2LKToNDT S).size NDTForm.size ≤ 3 * S.size BDKLKForm.size := by
  have hsplit : ∀ xs : List (BDKLKForm n),
      ((xs.filter BDKLKForm.isDNF).map dnfToNDT |>.map NDTForm.size).sum +
      ((xs.filter (fun A => !A.isDNF)).map (fun A => dnfToNDT A.neg) |>.map NDTForm.size).sum ≤
      3 * (xs.map BDKLKForm.size).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons A rest ih =>
        have hA1 := dnfToNDT_size_le A
        have hA2 : (dnfToNDT A.neg).size ≤ 3 * A.size := by
          simpa [BDKLKForm.size_neg] using dnfToNDT_size_le A.neg
        cases hd : A.isDNF with
        | true =>
            simp only [List.filter_cons, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons] at ih ⊢
            omega
        | false =>
            simp only [List.filter_cons, hd, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons] at ih ⊢
            omega
  have ha := hsplit S.ant; have hs := hsplit S.suc
  simp only [seq2LKToNDT, BDKSeq.size, List.map_append, List.sum_append]
  omega

private theorem mem_seq2LK_ant_of_dnf {n : Nat} {S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (hA : A ∈ S.ant) (hd : A.isDNF = true) : dnfToNDT A ∈ (seq2LKToNDT S).ant :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hA, hd⟩))

private theorem mem_seq2LK_ant_of_neg {n : Nat} {S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (hA : A ∈ S.suc) (hd : A.isDNF = false) : dnfToNDT A.neg ∈ (seq2LKToNDT S).ant :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hA, by simp [hd]⟩))

private theorem mem_seq2LK_suc_of_dnf {n : Nat} {S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (hA : A ∈ S.suc) (hd : A.isDNF = true) : dnfToNDT A ∈ (seq2LKToNDT S).suc :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hA, hd⟩))

private theorem mem_seq2LK_suc_of_neg {n : Nat} {S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (hA : A ∈ S.ant) (hd : A.isDNF = false) : dnfToNDT A.neg ∈ (seq2LKToNDT S).suc :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hA, by simp [hd]⟩))

private theorem mem_seq2LK_ant_elim {n : Nat} {S : BDKSeq (BDKLKForm n)} {X : NDTForm n}
    (hX : X ∈ (seq2LKToNDT S).ant) :
    (∃ A ∈ S.ant, A.isDNF = true ∧ dnfToNDT A = X) ∨
    (∃ A ∈ S.suc, A.isDNF = false ∧ dnfToNDT A.neg = X) := by
  simp only [seq2LKToNDT, List.mem_append, List.mem_map, List.mem_filter,
    Bool.not_eq_true'] at hX
  rcases hX with ⟨A, ⟨hA, hd⟩, rfl⟩ | ⟨A, ⟨hA, hd⟩, rfl⟩
  · exact Or.inl ⟨A, hA, hd, rfl⟩
  · exact Or.inr ⟨A, hA, hd, rfl⟩

private theorem mem_seq2LK_suc_elim {n : Nat} {S : BDKSeq (BDKLKForm n)} {Y : NDTForm n}
    (hY : Y ∈ (seq2LKToNDT S).suc) :
    (∃ A ∈ S.suc, A.isDNF = true ∧ dnfToNDT A = Y) ∨
    (∃ A ∈ S.ant, A.isDNF = false ∧ dnfToNDT A.neg = Y) := by
  simp only [seq2LKToNDT, List.mem_append, List.mem_map, List.mem_filter,
    Bool.not_eq_true'] at hY
  rcases hY with ⟨A, ⟨hA, hd⟩, rfl⟩ | ⟨A, ⟨hA, hd⟩, rfl⟩
  · exact Or.inl ⟨A, hA, hd, rfl⟩
  · exact Or.inr ⟨A, hA, hd, rfl⟩

private theorem seq2LK_struct_ant {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)}
    (ha : ∀ A ∈ S₁.ant, A ∈ S.ant) (hs : ∀ A ∈ S₁.suc, A ∈ S.suc) :
    ∀ X ∈ (seq2LKToNDT S₁).ant, X ∈ (seq2LKToNDT S).ant := fun _ hX => by
  rcases mem_seq2LK_ant_elim hX with ⟨A, hA, hd, rfl⟩ | ⟨A, hA, hd, rfl⟩
  · exact mem_seq2LK_ant_of_dnf (ha A hA) hd
  · exact mem_seq2LK_ant_of_neg (hs A hA) hd

private theorem seq2LK_struct_suc {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)}
    (ha : ∀ A ∈ S₁.ant, A ∈ S.ant) (hs : ∀ A ∈ S₁.suc, A ∈ S.suc) :
    ∀ Y ∈ (seq2LKToNDT S₁).suc, Y ∈ (seq2LKToNDT S).suc := fun _ hY => by
  rcases mem_seq2LK_suc_elim hY with ⟨A, hA, hd, rfl⟩ | ⟨A, hA, hd, rfl⟩
  · exact mem_seq2LK_suc_of_dnf (hs A hA) hd
  · exact mem_seq2LK_suc_of_neg (ha A hA) hd

private theorem seq2LK_ant_cons_dnf {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (ha : ∀ B ∈ S₁.ant, B ∈ A :: S.ant) (hs : ∀ B ∈ S₁.suc, B ∈ S.suc) :
    ∀ X ∈ (seq2LKToNDT S₁).ant, X ∈ dnfToNDT A :: (seq2LKToNDT S).ant := fun _ hX => by
  rcases mem_seq2LK_ant_elim hX with ⟨B, hB, hBd, rfl⟩ | ⟨B, hB, hBd, rfl⟩
  · rcases List.mem_cons.mp (ha B hB) with rfl | hBa
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_seq2LK_ant_of_dnf hBa hBd)
  · exact List.mem_cons_of_mem _ (mem_seq2LK_ant_of_neg (hs B hB) hBd)

private theorem seq2LK_suc_cons_dnf {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (ha : ∀ B ∈ S₁.ant, B ∈ S.ant) (hs : ∀ B ∈ S₁.suc, B ∈ A :: S.suc) :
    ∀ Y ∈ (seq2LKToNDT S₁).suc, Y ∈ dnfToNDT A :: (seq2LKToNDT S).suc := fun _ hY => by
  rcases mem_seq2LK_suc_elim hY with ⟨B, hB, hBd, rfl⟩ | ⟨B, hB, hBd, rfl⟩
  · rcases List.mem_cons.mp (hs B hB) with rfl | hBs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_seq2LK_suc_of_dnf hBs hBd)
  · exact List.mem_cons_of_mem _ (mem_seq2LK_suc_of_neg (ha B hB) hBd)

private theorem seq2LK_ant_drop_suc {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (hd : A.isDNF = true) (ha : ∀ B ∈ S₁.ant, B ∈ S.ant) (hs : ∀ B ∈ S₁.suc, B ∈ A :: S.suc) :
    ∀ X ∈ (seq2LKToNDT S₁).ant, X ∈ (seq2LKToNDT S).ant := fun _ hX => by
  rcases mem_seq2LK_ant_elim hX with ⟨B, hB, hBd, rfl⟩ | ⟨B, hB, hBd, rfl⟩
  · exact mem_seq2LK_ant_of_dnf (ha B hB) hBd
  · rcases List.mem_cons.mp (hs B hB) with rfl | hBs
    · rw [hd] at hBd; cases hBd
    · exact mem_seq2LK_ant_of_neg hBs hBd

private theorem seq2LK_suc_drop_ant {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (hd : A.isDNF = true) (ha : ∀ B ∈ S₁.ant, B ∈ A :: S.ant) (hs : ∀ B ∈ S₁.suc, B ∈ S.suc) :
    ∀ Y ∈ (seq2LKToNDT S₁).suc, Y ∈ (seq2LKToNDT S).suc := fun _ hY => by
  rcases mem_seq2LK_suc_elim hY with ⟨B, hB, hBd, rfl⟩ | ⟨B, hB, hBd, rfl⟩
  · exact mem_seq2LK_suc_of_dnf (hs B hB) hBd
  · rcases List.mem_cons.mp (ha B hB) with rfl | hBa
    · rw [hd] at hBd; cases hBd
    · exact mem_seq2LK_suc_of_neg hBa hBd

private theorem seq2LK_ant_cons_neg {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (ha : ∀ B ∈ S₁.ant, B ∈ S.ant) (hs : ∀ B ∈ S₁.suc, B ∈ A :: S.suc) :
    ∀ X ∈ (seq2LKToNDT S₁).ant, X ∈ dnfToNDT A.neg :: (seq2LKToNDT S).ant := fun _ hX => by
  rcases mem_seq2LK_ant_elim hX with ⟨B, hB, hBd, rfl⟩ | ⟨B, hB, hBd, rfl⟩
  · exact List.mem_cons_of_mem _ (mem_seq2LK_ant_of_dnf (ha B hB) hBd)
  · rcases List.mem_cons.mp (hs B hB) with rfl | hBs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_seq2LK_ant_of_neg hBs hBd)

private theorem seq2LK_suc_cons_neg {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (ha : ∀ B ∈ S₁.ant, B ∈ A :: S.ant) (hs : ∀ B ∈ S₁.suc, B ∈ S.suc) :
    ∀ Y ∈ (seq2LKToNDT S₁).suc, Y ∈ dnfToNDT A.neg :: (seq2LKToNDT S).suc := fun _ hY => by
  rcases mem_seq2LK_suc_elim hY with ⟨B, hB, hBd, rfl⟩ | ⟨B, hB, hBd, rfl⟩
  · exact List.mem_cons_of_mem _ (mem_seq2LK_suc_of_dnf (hs B hB) hBd)
  · rcases List.mem_cons.mp (ha B hB) with rfl | hBa
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_seq2LK_suc_of_neg hBa hBd)

private theorem seq2LK_ant_drop_ant_neg {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (hd : A.isDNF = false) (ha : ∀ B ∈ S₁.ant, B ∈ A :: S.ant) (hs : ∀ B ∈ S₁.suc, B ∈ S.suc) :
    ∀ X ∈ (seq2LKToNDT S₁).ant, X ∈ (seq2LKToNDT S).ant := fun _ hX => by
  rcases mem_seq2LK_ant_elim hX with ⟨B, hB, hBd, rfl⟩ | ⟨B, hB, hBd, rfl⟩
  · rcases List.mem_cons.mp (ha B hB) with rfl | hBa
    · rw [hd] at hBd; cases hBd
    · exact mem_seq2LK_ant_of_dnf hBa hBd
  · exact mem_seq2LK_ant_of_neg (hs B hB) hBd

private theorem seq2LK_suc_drop_suc_neg {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A : BDKLKForm n}
    (hd : A.isDNF = false) (ha : ∀ B ∈ S₁.ant, B ∈ S.ant) (hs : ∀ B ∈ S₁.suc, B ∈ A :: S.suc) :
    ∀ Y ∈ (seq2LKToNDT S₁).suc, Y ∈ (seq2LKToNDT S).suc := fun _ hY => by
  rcases mem_seq2LK_suc_elim hY with ⟨B, hB, hBd, rfl⟩ | ⟨B, hB, hBd, rfl⟩
  · rcases List.mem_cons.mp (hs B hB) with rfl | hBs
    · rw [hd] at hBd; cases hBd
    · exact mem_seq2LK_suc_of_dnf hBs hBd
  · exact mem_seq2LK_suc_of_neg (ha B hB) hBd

private theorem seq2LK_ant_drop2_suc {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A B : BDKLKForm n}
    (hAd : A.isDNF = true) (hBd : B.isDNF = true)
    (ha : ∀ C ∈ S₁.ant, C ∈ S.ant) (hs : ∀ C ∈ S₁.suc, C ∈ A :: B :: S.suc) :
    ∀ X ∈ (seq2LKToNDT S₁).ant, X ∈ (seq2LKToNDT S).ant := fun _ hX => by
  rcases mem_seq2LK_ant_elim hX with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
  · exact mem_seq2LK_ant_of_dnf (ha C hC) hCd
  · rcases List.mem_cons.mp (hs C hC) with rfl | hC'
    · rw [hAd] at hCd; cases hCd
    · rcases List.mem_cons.mp hC' with rfl | hCs
      · rw [hBd] at hCd; cases hCd
      · exact mem_seq2LK_ant_of_neg hCs hCd

private theorem seq2LK_suc_cons2_dnf {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {A B : BDKLKForm n}
    (ha : ∀ C ∈ S₁.ant, C ∈ S.ant) (hs : ∀ C ∈ S₁.suc, C ∈ A :: B :: S.suc) :
    ∀ Y ∈ (seq2LKToNDT S₁).suc, Y ∈ dnfToNDT A :: dnfToNDT B :: (seq2LKToNDT S).suc := fun _ hY => by
  rcases mem_seq2LK_suc_elim hY with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
  · rcases List.mem_cons.mp (hs C hC) with rfl | hC'
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hC' with rfl | hCs
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_seq2LK_suc_of_dnf hCs hCd))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_seq2LK_suc_of_neg (ha C hC) hCd))

private theorem isDNF_of_or_depth2 {n : Nat} {A B : BDKLKForm n}
    (h : (BDKLKForm.or A B).isDepth2 = true) : (BDKLKForm.or A B).isDNF = true := by
  simp only [BDKLKForm.isDepth2, Bool.or_eq_true] at h
  rcases h with hd | hc; exact hd; exact isDNF_of_isClause _ hc

private theorem seq2LK_andR_flip_ant {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {X : BDKLKForm n}
    (ha : ∀ C ∈ S₁.ant, C ∈ S.ant) (hs : ∀ C ∈ S₁.suc, C ∈ X :: S.suc) :
    ∀ Z ∈ (seq2LKToNDT S₁).ant,
      Z ∈ (if !X.isDNF then [dnfToNDT X.neg] else []) ++ (seq2LKToNDT S).ant := fun _ hZ => by
  rcases mem_seq2LK_ant_elim hZ with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
  · exact List.mem_append_right _ (mem_seq2LK_ant_of_dnf (ha C hC) hCd)
  · rcases List.mem_cons.mp (hs C hC) with rfl | hCs
    · simp [hCd]
    · exact List.mem_append_right _ (mem_seq2LK_ant_of_neg hCs hCd)

private theorem seq2LK_andR_flip_suc {n : Nat} {S₁ S : BDKSeq (BDKLKForm n)} {X : BDKLKForm n}
    (ha : ∀ C ∈ S₁.ant, C ∈ S.ant) (hs : ∀ C ∈ S₁.suc, C ∈ X :: S.suc) :
    ∀ Z ∈ (seq2LKToNDT S₁).suc,
      Z ∈ (if X.isDNF then [dnfToNDT X] else []) ++ (seq2LKToNDT S).suc := fun _ hZ => by
  rcases mem_seq2LK_suc_elim hZ with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
  · rcases List.mem_cons.mp (hs C hC) with rfl | hCs
    · simp [hCd]
    · exact List.mem_append_right _ (mem_seq2LK_suc_of_dnf hCs hCd)
  · exact List.mem_append_right _ (mem_seq2LK_suc_of_neg (ha C hC) hCd)

/-- Normal-form `Tree-LNDT` polarity-flip gadgets for any term formula `A`:
`[dnfToNDT A, dnfToNDT A.neg] ⟹ []` and `[] ⟹ [dnfToNDT A, dnfToNDT A.neg]`. -/
theorem treeLNDT_term_flip {n : Nat} :
    ∀ A : BDKLKForm n, A.isTerm = true →
      (∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨[dnfToNDT A, dnfToNDT A.neg], []⟩ ∧ t.size ≤ 200 * A.size ^ 3) ∧
      (∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨[], [dnfToNDT A, dnfToNDT A.neg]⟩ ∧ t.size ≤ 200 * A.size ^ 3)
  | .const false, _ =>
      ⟨⟨.axFalse ⟨[.const false, .const true], []⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT], rfl,
        by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size, BDKLKForm.size]⟩,
       ⟨.axTrue ⟨[], [.const false, .const true]⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT], rfl,
        by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size, BDKLKForm.size]⟩⟩
  | .const true, _ =>
      ⟨⟨.axFalse ⟨[.const true, .const false], []⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT], rfl,
        by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size, BDKLKForm.size]⟩,
       ⟨.axTrue ⟨[], [.const true, .const false]⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT], rfl,
        by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size, BDKLKForm.size]⟩⟩
  | .atom p, _ =>
      ⟨⟨.axContra p ⟨[.atom p, .atom (negLit p)], []⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT], rfl,
        by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size, BDKLKForm.size]⟩,
       ⟨.axEM p ⟨[], [.atom p, .atom (negLit p)]⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT], rfl,
        by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size, BDKLKForm.size]⟩⟩
  | .or _ _, h => by cases h
  | .and A B, h => by
      simp only [BDKLKForm.isTerm, Bool.and_eq_true] at h
      obtain ⟨⟨tA1, hvA1, haA1, hseqA1, hszA1⟩, ⟨tA2, hvA2, haA2, hseqA2, hszA2⟩⟩ :=
        treeLNDT_term_flip A h.1
      obtain ⟨⟨tB1, hvB1, haB1, hseqB1, hszB1⟩, ⟨tB2, hvB2, haB2, hseqB2, hszB2⟩⟩ :=
        treeLNDT_term_flip B h.2
      obtain ⟨⟨g1, hvg1, _, hseqg1, hszg1⟩, ⟨g2, hvg2, _, hseqg2, hszg2⟩,
              ⟨g3, hvg3, _, hseqg3, hszg3⟩⟩ := (depth1ToDT_gadgets A B).1 h.1 h.2
      have hsp1 := g1.toTreeLNDT_spec
      have hsp2 := g2.toTreeLNDT_spec
      have hsp3 := g3.toTreeLNDT_spec
      have hAeq : dnfToNDT A = (depth1ToDT A).toNDT := dnfToNDT_of_isTerm A h.1
      have hBeq : dnfToNDT B = (depth1ToDT B).toNDT := dnfToNDT_of_isTerm B h.2
      have hABeq : dnfToNDT (.and A B) = (depth1ToDT (.and A B)).toNDT := rfl
      have hABnf := dnfToNDT_isNormalForm (.and A B)
      have hAnf := dnfToNDT_isNormalForm A.neg
      have hBnf := dnfToNDT_isNormalForm B.neg
      have hABneg : dnfToNDT (BDKLKForm.and A B).neg = .or (dnfToNDT A.neg) (dnfToNDT B.neg) := rfl
      have hAp := A.size_pos; have hBp := B.size_pos
      have hABsz : (dnfToNDT (.and A B)).size ≤ 3 * (A.size + B.size + 1) := by
        simpa [BDKLKForm.size] using dnfToNDT_size_le (.and A B)
      have hAsz : (dnfToNDT A.neg).size ≤ 3 * A.size := by
        simpa [BDKLKForm.size_neg] using dnfToNDT_size_le A.neg
      have hBsz : (dnfToNDT B.neg).size ≤ 3 * B.size := by
        simpa [BDKLKForm.size_neg] using dnfToNDT_size_le B.neg
      have hcub : 200 * A.size ^ 3 + 200 * B.size ^ 3 + 100 * (A.size + B.size + 2) ^ 2 +
          40 * (A.size + B.size + 2) ≤ 200 * (A.size + B.size + 1) ^ 3 := by
        have h1 : (A.size + B.size + 1) ^ 3 =
            A.size ^ 3 + B.size ^ 3 +
            3 * ((A.size + B.size) * (A.size * B.size + A.size + B.size + 1)) + 1 := by ring
        have h2 : (A.size + B.size + 2) ^ 2 ≤ 4 * ((A.size + B.size) * (A.size + B.size + 1)) := by
          nlinarith
        have h3 : (A.size + B.size) * (A.size + B.size + 1) ≤
            (A.size + B.size) * (A.size * B.size + A.size + B.size + 1) :=
          Nat.mul_le_mul_left _ (by nlinarith)
        have h4 : A.size + B.size + 2 ≤ (A.size + B.size) * (A.size + B.size + 1) := by nlinarith
        omega
      constructor
      · -- Contradiction: [dnfToNDT (A ∧ B), dnfToNDT A.neg ∨ dnfToNDT B.neg] ⟹ []
        let c1 := TreeLNDT.cut g1.toTreeLNDT tA1 (dnfToNDT A)
          ⟨[dnfToNDT (.and A B), dnfToNDT A.neg], []⟩
        let c2 := TreeLNDT.cut g2.toTreeLNDT tB1 (dnfToNDT B)
          ⟨[dnfToNDT (.and A B), dnfToNDT B.neg], []⟩
        let t := TreeLNDT.orL c1 c2 (dnfToNDT A.neg) (dnfToNDT B.neg)
          ⟨[dnfToNDT (.and A B), dnfToNDT (BDKLKForm.and A B).neg], []⟩
        have hvc1 : c1.isValid = true := TreeLNDT.isValid_cut (hsp1.2.1 hvg1) hvA1
          (by rw [hsp1.1, hseqg1, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hABeq]; sub_lk)
          (by rw [hsp1.1, hseqg1, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hAeq]; sub_lk)
          (by rw [hseqA1]; sub_lk) (by rw [hseqA1]; sub_lk)
        have hvc2 : c2.isValid = true := TreeLNDT.isValid_cut (hsp2.2.1 hvg2) hvB1
          (by rw [hsp2.1, hseqg2, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hABeq]; sub_lk)
          (by rw [hsp2.1, hseqg2, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hBeq]; sub_lk)
          (by rw [hseqB1]; sub_lk) (by rw [hseqB1]; sub_lk)
        refine ⟨t, TreeLNDT.isValid_orL hvc1 hvc2 (by rw [hABneg]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk),
          by simp [t, c1, c2, TreeLNDT.allForm, hsp1.2.2.2.1, hsp2.2.2.2.1, haA1, haB1,
            BDKSeq.allForm, hABnf, hAnf, hBnf, hABneg, NDTForm.isNormalForm], rfl, ?_⟩
        simp only [t, c1, c2, TreeLNDT.size, hsp1.2.2.2.2, hsp2.2.2.2.2, BDKSeq.size,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hABneg, NDTForm.size,
          BDKLKForm.size, Nat.add_zero]
        omega
      · -- Excluded middle: [] ⟹ [dnfToNDT (A ∧ B), dnfToNDT A.neg ∨ dnfToNDT B.neg]
        let c1 := TreeLNDT.cut tA2 g3.toTreeLNDT (dnfToNDT A)
          ⟨[dnfToNDT B], [dnfToNDT (.and A B), dnfToNDT A.neg]⟩
        let c2 := TreeLNDT.cut tB2 c1 (dnfToNDT B)
          ⟨[], [dnfToNDT (.and A B), dnfToNDT A.neg, dnfToNDT B.neg]⟩
        let t := TreeLNDT.orR c2 (dnfToNDT A.neg) (dnfToNDT B.neg)
          ⟨[], [dnfToNDT (.and A B), dnfToNDT (BDKLKForm.and A B).neg]⟩
        have hvc1 : c1.isValid = true := TreeLNDT.isValid_cut hvA2 (hsp3.2.1 hvg3)
          (by rw [hseqA2]; sub_lk) (by rw [hseqA2]; sub_lk)
          (by rw [hsp3.1, hseqg3, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hAeq, ← hBeq]; sub_lk)
          (by rw [hsp3.1, hseqg3, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hABeq]; sub_lk)
        have hvc2 : c2.isValid = true := TreeLNDT.isValid_cut hvB2 hvc1
          (by rw [hseqB2]; sub_lk) (by rw [hseqB2]; sub_lk) (by sub_lk) (by sub_lk)
        have hBsz' : (dnfToNDT B).size ≤ 3 * B.size := dnfToNDT_size_le B
        refine ⟨t, TreeLNDT.isValid_orR hvc2 (by rw [hABneg]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            (by sub_lk) (by sub_lk),
          by simp [t, c2, c1, TreeLNDT.allForm, hsp3.2.2.2.1, haA2, haB2, BDKSeq.allForm,
            hABnf, hAnf, hBnf, dnfToNDT_isNormalForm B, hABneg, NDTForm.isNormalForm], rfl, ?_⟩
        simp only [t, c2, c1, TreeLNDT.size, hsp3.2.2.2.2, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, hABneg, NDTForm.size, BDKLKForm.size, Nat.add_zero]
        omega

/-- Normal-form `Tree-LNDT` polarity-flip gadgets for any depth-1 formula `A` (`isDNF ∧ isCNF`):
`[dnfToNDT A, dnfToNDT A.neg] ⟹ []` and `[] ⟹ [dnfToNDT A, dnfToNDT A.neg]`. -/
theorem treeLNDT_depth1_flip {n : Nat} (A : BDKLKForm n) (hd : A.isDNF = true)
    (hc : A.isCNF = true) :
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[dnfToNDT A, dnfToNDT A.neg], []⟩ ∧ t.size ≤ 220 * A.size ^ 3) ∧
    (∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨[], [dnfToNDT A, dnfToNDT A.neg]⟩ ∧ t.size ≤ 220 * A.size ^ 3) := by
  have hd1 := isDepth1_of_isDNF_isCNF A hd hc
  simp only [BDKLKForm.isDepth1, Bool.or_eq_true] at hd1
  rcases hd1 with hcl | htm
  · have hnt : A.neg.isTerm = true := by rw [BDKLKForm.isTerm_neg_iff]; exact hcl
    obtain ⟨⟨t1, hv1, ha1, hseq1, hsz1⟩, ⟨t2, hv2, ha2, hseq2, hsz2⟩⟩ :=
      treeLNDT_term_flip A.neg hnt
    rw [bdkLK_neg_neg] at hseq1 hseq2
    rw [BDKLKForm.size_neg] at hsz1 hsz2
    have hAsz := dnfToNDT_size_le A
    have hAnsz : (dnfToNDT A.neg).size ≤ 3 * A.size := by
      simpa [BDKLKForm.size_neg] using dnfToNDT_size_le A.neg
    have hAp := A.size_pos
    have h13 := le_cube hAp
    exact ⟨⟨.struct t1 ⟨[dnfToNDT A, dnfToNDT A.neg], []⟩,
        TreeLNDT.isValid_struct hv1 (by rw [hseq1]; sub_lk) (by rw [hseq1]; sub_lk),
        by simp [TreeLNDT.allForm, ha1, BDKSeq.allForm, dnfToNDT_isNormalForm], rfl,
        by simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]; omega⟩,
      ⟨.struct t2 ⟨[], [dnfToNDT A, dnfToNDT A.neg]⟩,
        TreeLNDT.isValid_struct hv2 (by rw [hseq2]; sub_lk) (by rw [hseq2]; sub_lk),
        by simp [TreeLNDT.allForm, ha2, BDKSeq.allForm, dnfToNDT_isNormalForm], rfl,
        by simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]; omega⟩⟩
  · obtain ⟨⟨t1, hv1, ha1, hseq1, hsz1⟩, ⟨t2, hv2, ha2, hseq2, hsz2⟩⟩ := treeLNDT_term_flip A htm
    exact ⟨⟨t1, hv1, ha1, hseq1, by omega⟩, ⟨t2, hv2, ha2, hseq2, by omega⟩⟩

/-- **Theorem 4.9 (`Tree-2-LK ≤_p Tree-LNDT`):** Every `Tree-2-LK` proof translates into a
polynomial-size normal-form `Tree-LNDT` proof of `seq2LKToNDT t.sequent`. -/
theorem tree2LK_to_treeLNDT {n : Nat} :
    ∀ t : TreeBDKLK n, t.isValid = true → t.allForm BDKLKForm.isDepth2 = true →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
        u.sequent = seq2LKToNDT t.sequent ∧ u.size ≤ 600 * t.size ^ 3
  | .axId p S, hv, _ => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      refine ⟨.axId p (seq2LKToNDT S), ?_, by simp [TreeLNDT.allForm, seq2LKToNDT_isNormalForm],
        rfl, by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨mem_seq2LK_ant_of_dnf hv.1 rfl, mem_seq2LK_suc_of_dnf hv.2 rfl⟩
  | .axEM p S, hv, _ => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      refine ⟨.axEM p (seq2LKToNDT S), ?_, by simp [TreeLNDT.allForm, seq2LKToNDT_isNormalForm],
        rfl, by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨mem_seq2LK_suc_of_dnf hv.1 rfl, mem_seq2LK_suc_of_dnf hv.2 rfl⟩
  | .axContra p S, hv, _ => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      refine ⟨.axContra p (seq2LKToNDT S), ?_, by simp [TreeLNDT.allForm, seq2LKToNDT_isNormalForm],
        rfl, by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨mem_seq2LK_ant_of_dnf hv.1 rfl, mem_seq2LK_ant_of_dnf hv.2 rfl⟩
  | .axFalse S, hv, _ => by
      simp only [TreeBDKLK.isValid, decide_eq_true_eq] at hv
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      refine ⟨.axFalse (seq2LKToNDT S), ?_, by simp [TreeLNDT.allForm, seq2LKToNDT_isNormalForm],
        rfl, by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
      simp only [TreeLNDT.isValid, decide_eq_true_eq]
      exact dnfToNDT_const false ▸ mem_seq2LK_ant_of_dnf hv rfl
  | .axTrue S, hv, _ => by
      simp only [TreeBDKLK.isValid, decide_eq_true_eq] at hv
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      refine ⟨.axTrue (seq2LKToNDT S), ?_, by simp [TreeLNDT.allForm, seq2LKToNDT_isNormalForm],
        rfl, by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
      simp only [TreeLNDT.isValid, decide_eq_true_eq]
      exact dnfToNDT_const true ▸ mem_seq2LK_suc_of_dnf hv rfl
  | .struct t S, hv, ha => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := tree2LK_to_treeLNDT t hv.1.1 ha.1
      refine ⟨.struct u (seq2LKToNDT S), TreeLNDT.isValid_struct hvu
          (hsequ ▸ seq2LK_struct_ant hv.1.2 hv.2) (hsequ ▸ seq2LK_struct_suc hv.1.2 hv.2),
        by simp [TreeLNDT.allForm, hau, seq2LKToNDT_isNormalForm], rfl, ?_⟩
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      have hpow : t.size ^ 3 + (S.size BDKLKForm.size) ^ 3 ≤ (t.size + S.size BDKLKForm.size) ^ 3 :=
        add_pow_le (by omega)
      simp only [TreeLNDT.size, TreeBDKLK.size]; omega
  | .cut t₁ t₂ A S, hv, ha => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := tree2LK_to_treeLNDT t₁ hv.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := tree2LK_to_treeLNDT t₂ hv.1.1.1.1.2 ha.1.2
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      have hpow : t₁.size ^ 3 + t₂.size ^ 3 + (S.size BDKLKForm.size) ^ 3 ≤
          (t₁.size + t₂.size + S.size BDKLKForm.size) ^ 3 := add3_pow_le (by omega)
      cases hd : A.isDNF with
      | true =>
          exact ⟨.cut u₁ u₂ (dnfToNDT A) (seq2LKToNDT S), TreeLNDT.isValid_cut hvu₁ hvu₂
              (hsequ₁ ▸ seq2LK_ant_drop_suc hd hv.1.1.1.2 hv.1.1.2)
              (hsequ₁ ▸ seq2LK_suc_cons_dnf hv.1.1.1.2 hv.1.1.2)
              (hsequ₂ ▸ seq2LK_ant_cons_dnf hv.1.2 hv.2)
              (hsequ₂ ▸ seq2LK_suc_drop_ant hd hv.1.2 hv.2),
            by simp [TreeLNDT.allForm, hau₁, hau₂, seq2LKToNDT_isNormalForm], rfl,
            by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
      | false =>
          exact ⟨.cut u₂ u₁ (dnfToNDT A.neg) (seq2LKToNDT S), TreeLNDT.isValid_cut hvu₂ hvu₁
              (hsequ₂ ▸ seq2LK_ant_drop_ant_neg hd hv.1.2 hv.2)
              (hsequ₂ ▸ seq2LK_suc_cons_neg hv.1.2 hv.2)
              (hsequ₁ ▸ seq2LK_ant_cons_neg hv.1.1.1.2 hv.1.1.2)
              (hsequ₁ ▸ seq2LK_suc_drop_suc_neg hd hv.1.1.1.2 hv.1.1.2),
            by simp [TreeLNDT.allForm, hau₁, hau₂, seq2LKToNDT_isNormalForm], rfl,
            by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
  | .orL t₁ t₂ A B S, hv, ha => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := tree2LK_to_treeLNDT t₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := tree2LK_to_treeLNDT t₂ hv.1.1.1.1.1.2 ha.1.2
      have hSd2 := ha.2
      simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hSd2
      have hABd := isDNF_of_or_depth2 (hSd2.1 _ hv.1.1.1.1.2)
      have hABd' : A.isDNF = true ∧ B.isDNF = true := by
        simpa [BDKLKForm.isDNF, Bool.and_eq_true] using hABd
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      have hpow : t₁.size ^ 3 + t₂.size ^ 3 + (S.size BDKLKForm.size) ^ 3 ≤
          (t₁.size + t₂.size + S.size BDKLKForm.size) ^ 3 := add3_pow_le (by omega)
      exact ⟨.orL u₁ u₂ (dnfToNDT A) (dnfToNDT B) (seq2LKToNDT S),
        TreeLNDT.isValid_orL hvu₁ hvu₂ (mem_seq2LK_ant_of_dnf hv.1.1.1.1.2 hABd)
          (hsequ₁ ▸ seq2LK_ant_cons_dnf hv.1.1.1.2 hv.1.1.2)
          (hsequ₁ ▸ seq2LK_suc_drop_ant hABd'.1 hv.1.1.1.2 hv.1.1.2)
          (hsequ₂ ▸ seq2LK_ant_cons_dnf hv.1.2 hv.2)
          (hsequ₂ ▸ seq2LK_suc_drop_ant hABd'.2 hv.1.2 hv.2),
        by simp [TreeLNDT.allForm, hau₁, hau₂, seq2LKToNDT_isNormalForm], rfl,
        by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
  | .orR t A B S, hv, ha => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := tree2LK_to_treeLNDT t hv.1.1.1 ha.1
      have hSd2 := ha.2
      simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hSd2
      have hABd := isDNF_of_or_depth2 (hSd2.2 _ hv.1.1.2)
      have hABd' : A.isDNF = true ∧ B.isDNF = true := by
        simpa [BDKLKForm.isDNF, Bool.and_eq_true] using hABd
      have h1 := seq2LKToNDT_size_le S; have h13 := le_cube (S.size_pos BDKLKForm.size)
      have hpow : t.size ^ 3 + (S.size BDKLKForm.size) ^ 3 ≤ (t.size + S.size BDKLKForm.size) ^ 3 :=
        add_pow_le (by omega)
      exact ⟨.orR u (dnfToNDT A) (dnfToNDT B) (seq2LKToNDT S),
        TreeLNDT.isValid_orR hvu (mem_seq2LK_suc_of_dnf hv.1.1.2 hABd)
          (hsequ ▸ seq2LK_ant_drop2_suc hABd'.1 hABd'.2 hv.1.2 hv.2)
          (hsequ ▸ seq2LK_suc_cons2_dnf hv.1.2 hv.2),
        by simp [TreeLNDT.allForm, hau, seq2LKToNDT_isNormalForm], rfl,
        by simp only [TreeLNDT.size, TreeBDKLK.size]; omega⟩
  | .andL t A B S, hv, ha => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := tree2LK_to_treeLNDT t hv.1.1.1 ha.1
      have hSd2 := ha.2
      simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hSd2
      have hABd2 : (BDKLKForm.and A B).isDepth2 = true := hSd2.1 _ hv.1.1.2
      have hABsz : (BDKLKForm.and A B).size ≤ S.size BDKLKForm.size := by
        have := mem_sz_le_sum BDKLKForm.size hv.1.1.2; simp only [BDKSeq.size] at *; omega
      have hS'sz := seq2LKToNDT_size_le S
      have hS'nf := seq2LKToNDT_isNormalForm S
      simp only [BDKSeq.allForm, Bool.and_eq_true] at hS'nf
      have hSp := S.size_pos BDKLKForm.size
      have hpow : t.size ^ 3 + (S.size BDKLKForm.size) ^ 3 ≤ (t.size + S.size BDKLKForm.size) ^ 3 :=
        add_pow_le (by omega)
      cases hd : (BDKLKForm.and A B).isDNF with
      | true =>
          have htm : A.isTerm = true ∧ B.isTerm = true := by
            simpa [BDKLKForm.isDNF, BDKLKForm.isTerm, Bool.and_eq_true] using hd
          have hAd : A.isDNF = true := isDNF_of_isTerm A htm.1
          have hBd : B.isDNF = true := isDNF_of_isTerm B htm.2
          obtain ⟨⟨g1, hvg1, _, hseqg1, hszg1⟩, ⟨g2, hvg2, _, hseqg2, hszg2⟩, _⟩ :=
            (depth1ToDT_gadgets A B).1 htm.1 htm.2
          have hsp1 := g1.toTreeLNDT_spec; have hsp2 := g2.toTreeLNDT_spec
          have hAeq : dnfToNDT A = (depth1ToDT A).toNDT := dnfToNDT_of_isTerm A htm.1
          have hBeq : dnfToNDT B = (depth1ToDT B).toNDT := dnfToNDT_of_isTerm B htm.2
          have hABeq : dnfToNDT (.and A B) = (depth1ToDT (.and A B)).toNDT := rfl
          let S' := seq2LKToNDT S
          let c1 := TreeLNDT.cut g1.toTreeLNDT u (dnfToNDT A) ⟨dnfToNDT B :: S'.ant, S'.suc⟩
          let c2 := TreeLNDT.cut g2.toTreeLNDT c1 (dnfToNDT B) S'
          have hABmem : dnfToNDT (.and A B) ∈ S'.ant := mem_seq2LK_ant_of_dnf hv.1.1.2 hd
          have hvc1 : c1.isValid = true := TreeLNDT.isValid_cut (hsp1.2.1 hvg1) hvu
            (by rw [hsp1.1, hseqg1, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hABeq]
                intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ hABmem)
            (by rw [hsp1.1, hseqg1, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hAeq]; sub_lk)
            (by rw [hsequ]; intro X hX
                rcases mem_seq2LK_ant_elim hX with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
                · rcases List.mem_cons.mp (hv.1.2 C hC) with rfl | hC'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp hC' with rfl | hCa
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_seq2LK_ant_of_dnf hCa hCd))
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_seq2LK_ant_of_neg (hv.2 C hC) hCd)))
            (by rw [hsequ]; intro Y hY
                rcases mem_seq2LK_suc_elim hY with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
                · exact mem_seq2LK_suc_of_dnf (hv.2 C hC) hCd
                · rcases List.mem_cons.mp (hv.1.2 C hC) with rfl | hC'
                  · rw [hAd] at hCd; cases hCd
                  · rcases List.mem_cons.mp hC' with rfl | hCa
                    · rw [hBd] at hCd; cases hCd
                    · exact mem_seq2LK_suc_of_neg hCa hCd)
          refine ⟨c2, TreeLNDT.isValid_cut (hsp2.2.1 hvg2) hvc1
              (by rw [hsp2.1, hseqg2, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hABeq]
                  intro X hX; obtain rfl := List.mem_singleton.mp hX; exact hABmem)
              (by rw [hsp2.1, hseqg2, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hBeq]; sub_lk)
              (by sub_lk) (by sub_lk),
            by simp [c2, c1, S', TreeLNDT.allForm, hsp1.2.2.2.1, hsp2.2.2.2.1, hau, BDKSeq.allForm,
              hS'nf.1, hS'nf.2, dnfToNDT_isNormalForm B], rfl, ?_⟩
          have hBsz := dnfToNDT_size_le B
          have hAB2 : (A.size + B.size + 2) ^ 2 ≤ 4 * (S.size BDKLKForm.size) ^ 2 := by
            simp only [BDKLKForm.size] at hABsz; nlinarith
          have h13 := le_cube hSp; have h23 := sq_le_cube hSp
          have hc1sz : (BDKSeq.mk (dnfToNDT B :: S'.ant) S'.suc).size NDTForm.size =
              S'.size NDTForm.size + (dnfToNDT B).size := by simp [BDKSeq.size]; omega
          simp only [c2, c1, TreeLNDT.size, hsp1.2.2.2.2, hsp2.2.2.2.2, TreeBDKLK.size, hc1sz]
          dsimp only [S']; simp only [BDKLKForm.size] at hABsz
          omega
      | false =>
          have hcnf : A.isCNF = true ∧ B.isCNF = true := by
            simp only [BDKLKForm.isDepth2, hd, Bool.false_or, BDKLKForm.isCNF, Bool.and_eq_true] at hABd2
            exact hABd2
          let S' := seq2LKToNDT S
          -- Flip A (if DNF) and B (if DNF) from ant to suc as A.neg, B.neg
          have hflip : ∀ (X : BDKLKForm n) (Γ Δ : List (NDTForm n)) (w : TreeLNDT n),
              X.isCNF = true → w.isValid = true → w.allForm NDTForm.isNormalForm = true →
              Γ.all NDTForm.isNormalForm = true → Δ.all NDTForm.isNormalForm = true →
              (∀ Z ∈ w.sequent.ant, Z ∈ (if X.isDNF then [dnfToNDT X] else []) ++ Γ) →
              (∀ Z ∈ w.sequent.suc, Z ∈ (if !X.isDNF then [dnfToNDT X.neg] else []) ++ Δ) →
              ∃ w' : TreeLNDT n, w'.isValid = true ∧ w'.allForm NDTForm.isNormalForm = true ∧
                w'.sequent = ⟨Γ, dnfToNDT X.neg :: Δ⟩ ∧
                w'.size ≤ w.size + 220 * X.size ^ 3 + (Γ.map NDTForm.size).sum +
                  (Δ.map NDTForm.size).sum + (dnfToNDT X.neg).size + 1 := by
            intro X Γ Δ w hXc hvw haw hΓ hΔ hwa hws
            cases hXd : X.isDNF with
            | false =>
                refine ⟨.struct w ⟨Γ, dnfToNDT X.neg :: Δ⟩,
                  TreeLNDT.isValid_struct hvw
                    (by simpa [hXd] using hwa) (by simpa [hXd] using hws),
                  by simp [TreeLNDT.allForm, haw, BDKSeq.allForm, hΓ, hΔ, dnfToNDT_isNormalForm],
                  rfl, by simp [TreeLNDT.size, BDKSeq.size]; omega⟩
            | true =>
                obtain ⟨_, ⟨tf, hvtf, hatf, hseqtf, hsztf⟩⟩ := treeLNDT_depth1_flip X hXd hXc
                refine ⟨.cut tf w (dnfToNDT X) ⟨Γ, dnfToNDT X.neg :: Δ⟩,
                  TreeLNDT.isValid_cut hvtf hvw
                    (by rw [hseqtf]; sub_lk) (by rw [hseqtf]; sub_lk)
                    (by simpa [hXd] using hwa)
                    (by intro Z hZ; exact List.mem_cons_of_mem _ (by simpa [hXd] using hws Z hZ)),
                  by simp [TreeLNDT.allForm, hatf, haw, BDKSeq.allForm, hΓ, hΔ,
                    dnfToNDT_isNormalForm], rfl,
                  by simp [TreeLNDT.size, BDKSeq.size]; omega⟩
          -- First lift u to (if A.isDNF then [A] else []) ++ (if B.isDNF then [B] else []) ++ S'.ant
          --              ⟹ (if !A.isDNF then [A.neg] else []) ++ (if !B.isDNF then [B.neg] else []) ++ S'.suc
          let Γ1 := (if B.isDNF then [dnfToNDT B] else []) ++ S'.ant
          let Δ1 := (if !B.isDNF then [dnfToNDT B.neg] else []) ++ S'.suc
          have hΓ1nf : Γ1.all NDTForm.isNormalForm = true := by
            dsimp only [Γ1, S']; split <;> simp [hS'nf.1, dnfToNDT_isNormalForm]
          have hΔ1nf : Δ1.all NDTForm.isNormalForm = true := by
            dsimp only [Δ1, S']; split <;> simp [hS'nf.2, dnfToNDT_isNormalForm]
          obtain ⟨w1, hvw1, haw1, hseqw1, hszw1⟩ :=
            hflip A Γ1 Δ1 u hcnf.1 hvu hau hΓ1nf hΔ1nf
              (by rw [hsequ]; intro X hX
                  rcases mem_seq2LK_ant_elim hX with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
                  · rcases List.mem_cons.mp (hv.1.2 C hC) with rfl | hC'
                    · simp [hCd]
                    · rcases List.mem_cons.mp hC' with rfl | hCa
                      · apply List.mem_append_right; simp [Γ1, hCd]
                      · apply List.mem_append_right; exact List.mem_append_right _ (mem_seq2LK_ant_of_dnf hCa hCd)
                  · apply List.mem_append_right; exact List.mem_append_right _ (mem_seq2LK_ant_of_neg (hv.2 C hC) hCd))
              (by rw [hsequ]; intro Y hY
                  rcases mem_seq2LK_suc_elim hY with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
                  · apply List.mem_append_right; exact List.mem_append_right _ (mem_seq2LK_suc_of_dnf (hv.2 C hC) hCd)
                  · rcases List.mem_cons.mp (hv.1.2 C hC) with rfl | hC'
                    · simp [hCd]
                    · rcases List.mem_cons.mp hC' with rfl | hCa
                      · apply List.mem_append_right; simp [Δ1, hCd]
                      · apply List.mem_append_right; exact List.mem_append_right _ (mem_seq2LK_suc_of_neg hCa hCd))
          obtain ⟨w2, hvw2, haw2, hseqw2, hszw2⟩ :=
            hflip B S'.ant (dnfToNDT A.neg :: S'.suc) w1 hcnf.2 hvw1 haw1 hS'nf.1
              (by simp [S', hS'nf.2, dnfToNDT_isNormalForm])
              (by rw [hseqw1]; intro _ h; exact h)
              (by rw [hseqw1]; intro Y hY
                  rcases List.mem_cons.mp hY with rfl | hY'
                  · exact List.mem_append_right _ List.mem_cons_self
                  · rcases List.mem_append.mp hY' with h1 | h2
                    · exact List.mem_append_left _ h1
                    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
          let w3 := TreeLNDT.orR w2 (dnfToNDT A.neg) (dnfToNDT B.neg) S'
          have hABneg_mem : .or (dnfToNDT A.neg) (dnfToNDT B.neg) ∈ S'.suc :=
            mem_seq2LK_suc_of_neg hv.1.1.2 hd
          refine ⟨w3, TreeLNDT.isValid_orR hvw2 hABneg_mem
              (by rw [hseqw2]; sub_lk) (by rw [hseqw2]; sub_lk),
            by simp [w3, S', TreeLNDT.allForm, haw2, BDKSeq.allForm, hS'nf.1, hS'nf.2], rfl, ?_⟩
          have hAsz : (dnfToNDT A.neg).size ≤ 3 * A.size := by
            simpa [BDKLKForm.size_neg] using dnfToNDT_size_le A.neg
          have hBsz1 : (dnfToNDT B).size ≤ 3 * B.size := dnfToNDT_size_le B
          have hBsz2 : (dnfToNDT B.neg).size ≤ 3 * B.size := by
            simpa [BDKLKForm.size_neg] using dnfToNDT_size_le B.neg
          have hΓ1_le : (Γ1.map NDTForm.size).sum ≤ 3 * B.size + (S'.ant.map NDTForm.size).sum := by
            dsimp only [Γ1]; split; simp; omega; simp
          have hΔ1_le : (Δ1.map NDTForm.size).sum ≤ 3 * B.size + (S'.suc.map NDTForm.size).sum := by
            dsimp only [Δ1]; split; simp; omega; simp
          have hcubAB : A.size ^ 3 + B.size ^ 3 ≤ (S.size BDKLKForm.size) ^ 3 := by
            have h1 := add_pow_le (a := A.size) (b := B.size) (k := 3) (by omega)
            have h2 : A.size + B.size ≤ S.size BDKLKForm.size := by
              simp only [BDKLKForm.size] at hABsz; omega
            exact Nat.le_trans h1 (Nat.pow_le_pow_left h2 3)
          have h13 := le_cube hSp
          have hS'sum : (S'.ant.map NDTForm.size).sum + (S'.suc.map NDTForm.size).sum + 1 =
              S'.size NDTForm.size := rfl
          simp only [w3, TreeLNDT.size, TreeBDKLK.size] at hszw1 hszw2 ⊢
          simp only [List.map_cons, List.sum_cons] at hszw2
          dsimp only [S'] at hS'sum hΓ1_le hΔ1_le hszw1 hszw2 ⊢
          simp only [BDKLKForm.size] at hABsz
          omega
  | .andR t₁ t₂ A B S, hv, ha => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := tree2LK_to_treeLNDT t₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := tree2LK_to_treeLNDT t₂ hv.1.1.1.1.1.2 ha.1.2
      have hSd2 := ha.2
      simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hSd2
      have hABd2 : (BDKLKForm.and A B).isDepth2 = true := hSd2.2 _ hv.1.1.1.1.2
      have hABsz : (BDKLKForm.and A B).size ≤ S.size BDKLKForm.size := by
        have := mem_sz_le_sum BDKLKForm.size hv.1.1.1.1.2; simp only [BDKSeq.size] at *; omega
      have hS'sz := seq2LKToNDT_size_le S
      have hS'nf := seq2LKToNDT_isNormalForm S
      simp only [BDKSeq.allForm, Bool.and_eq_true] at hS'nf
      have hSp := S.size_pos BDKLKForm.size
      have hpow : t₁.size ^ 3 + t₂.size ^ 3 + (S.size BDKLKForm.size) ^ 3 ≤
          (t₁.size + t₂.size + S.size BDKLKForm.size) ^ 3 := add3_pow_le (by omega)
      cases hd : (BDKLKForm.and A B).isDNF with
      | true =>
          have htm : A.isTerm = true ∧ B.isTerm = true := by
            simpa [BDKLKForm.isDNF, BDKLKForm.isTerm, Bool.and_eq_true] using hd
          have hAd : A.isDNF = true := isDNF_of_isTerm A htm.1
          have hBd : B.isDNF = true := isDNF_of_isTerm B htm.2
          obtain ⟨_, _, ⟨g3, hvg3, _, hseqg3, hszg3⟩⟩ := (depth1ToDT_gadgets A B).1 htm.1 htm.2
          have hsp3 := g3.toTreeLNDT_spec
          have hAeq : dnfToNDT A = (depth1ToDT A).toNDT := dnfToNDT_of_isTerm A htm.1
          have hBeq : dnfToNDT B = (depth1ToDT B).toNDT := dnfToNDT_of_isTerm B htm.2
          have hABeq : dnfToNDT (.and A B) = (depth1ToDT (.and A B)).toNDT := rfl
          let S' := seq2LKToNDT S
          let c1 := TreeLNDT.cut u₁ g3.toTreeLNDT (dnfToNDT A) ⟨dnfToNDT B :: S'.ant, S'.suc⟩
          let c2 := TreeLNDT.cut u₂ c1 (dnfToNDT B) S'
          have hABmem : dnfToNDT (.and A B) ∈ S'.suc := mem_seq2LK_suc_of_dnf hv.1.1.1.1.2 hd
          have hvc1 : c1.isValid = true := TreeLNDT.isValid_cut hvu₁ (hsp3.2.1 hvg3)
            (fun _ hX => List.mem_cons_of_mem _
              (seq2LK_ant_drop_suc hAd hv.1.1.1.2 hv.1.1.2 _ (hsequ₁ ▸ hX)))
            (hsequ₁ ▸ seq2LK_suc_cons_dnf hv.1.1.1.2 hv.1.1.2)
            (by rw [hsp3.1, hseqg3, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hAeq, ← hBeq]; sub_lk)
            (by rw [hsp3.1, hseqg3, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hABeq]
                intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact hABmem)
          refine ⟨c2, TreeLNDT.isValid_cut hvu₂ hvc1
              (hsequ₂ ▸ seq2LK_ant_drop_suc hBd hv.1.2 hv.2)
              (hsequ₂ ▸ seq2LK_suc_cons_dnf hv.1.2 hv.2)
              (by sub_lk) (by sub_lk),
            by simp [c2, c1, S', TreeLNDT.allForm, hsp3.2.2.2.1, hau₁, hau₂, BDKSeq.allForm,
              hS'nf.1, hS'nf.2, dnfToNDT_isNormalForm B], rfl, ?_⟩
          have hBsz := dnfToNDT_size_le B
          have hAB2 : (A.size + B.size + 2) ^ 2 ≤ 4 * (S.size BDKLKForm.size) ^ 2 := by
            simp only [BDKLKForm.size] at hABsz; nlinarith
          have h13 := le_cube hSp; have h23 := sq_le_cube hSp
          have hc1sz : (BDKSeq.mk (dnfToNDT B :: S'.ant) S'.suc).size NDTForm.size =
              S'.size NDTForm.size + (dnfToNDT B).size := by simp [BDKSeq.size]; omega
          simp only [c2, c1, TreeLNDT.size, hsp3.2.2.2.2, TreeBDKLK.size, hc1sz]
          dsimp only [S']; simp only [BDKLKForm.size] at hABsz
          omega
      | false =>
          have hcnf : A.isCNF = true ∧ B.isCNF = true := by
            simp only [BDKLKForm.isDepth2, hd, Bool.false_or, BDKLKForm.isCNF, Bool.and_eq_true] at hABd2
            exact hABd2
          let S' := seq2LKToNDT S
          have hflip : ∀ (X : BDKLKForm n) (w : TreeLNDT n),
              X.isCNF = true → w.isValid = true → w.allForm NDTForm.isNormalForm = true →
              (∀ Z ∈ w.sequent.ant, Z ∈ (if !X.isDNF then [dnfToNDT X.neg] else []) ++ S'.ant) →
              (∀ Z ∈ w.sequent.suc, Z ∈ (if X.isDNF then [dnfToNDT X] else []) ++ S'.suc) →
              ∃ w' : TreeLNDT n, w'.isValid = true ∧ w'.allForm NDTForm.isNormalForm = true ∧
                w'.sequent = ⟨dnfToNDT X.neg :: S'.ant, S'.suc⟩ ∧
                w'.size ≤ w.size + 220 * X.size ^ 3 + S'.size NDTForm.size +
                  (dnfToNDT X.neg).size := by
            intro X w hXc hvw haw hwa hws
            cases hXd : X.isDNF with
            | false =>
                refine ⟨.struct w ⟨dnfToNDT X.neg :: S'.ant, S'.suc⟩,
                  TreeLNDT.isValid_struct hvw
                    (by simpa [hXd] using hwa) (by simpa [hXd] using hws),
                  by simp [S', TreeLNDT.allForm, haw, BDKSeq.allForm, hS'nf.1, hS'nf.2,
                    dnfToNDT_isNormalForm], rfl,
                  by simp [TreeLNDT.size, BDKSeq.size]; omega⟩
            | true =>
                obtain ⟨⟨tf, hvtf, hatf, hseqtf, hsztf⟩, _⟩ := treeLNDT_depth1_flip X hXd hXc
                refine ⟨.cut w tf (dnfToNDT X) ⟨dnfToNDT X.neg :: S'.ant, S'.suc⟩,
                  TreeLNDT.isValid_cut hvw hvtf
                    (by intro Z hZ; exact List.mem_cons_of_mem _ (by simpa [hXd] using hwa Z hZ))
                    (by simpa [hXd] using hws)
                    (by rw [hseqtf]; sub_lk) (by rw [hseqtf]; sub_lk),
                  by simp [S', TreeLNDT.allForm, hatf, haw, BDKSeq.allForm, hS'nf.1, hS'nf.2,
                    dnfToNDT_isNormalForm], rfl,
                  by simp [TreeLNDT.size, BDKSeq.size]; omega⟩
          obtain ⟨w1, hvw1, haw1, hseqw1, hszw1⟩ :=
            hflip A u₁ hcnf.1 hvu₁ hau₁
              (hsequ₁ ▸ seq2LK_andR_flip_ant hv.1.1.1.2 hv.1.1.2)
              (hsequ₁ ▸ seq2LK_andR_flip_suc hv.1.1.1.2 hv.1.1.2)
          obtain ⟨w2, hvw2, haw2, hseqw2, hszw2⟩ :=
            hflip B u₂ hcnf.2 hvu₂ hau₂
              (hsequ₂ ▸ seq2LK_andR_flip_ant hv.1.2 hv.2)
              (hsequ₂ ▸ seq2LK_andR_flip_suc hv.1.2 hv.2)
          let w3 := TreeLNDT.orL w1 w2 (dnfToNDT A.neg) (dnfToNDT B.neg) S'
          have hABneg_mem : .or (dnfToNDT A.neg) (dnfToNDT B.neg) ∈ S'.ant :=
            mem_seq2LK_ant_of_neg hv.1.1.1.1.2 hd
          refine ⟨w3, TreeLNDT.isValid_orL hvw1 hvw2 hABneg_mem
              (by rw [hseqw1]; sub_lk) (by rw [hseqw1]; sub_lk)
              (by rw [hseqw2]; sub_lk) (by rw [hseqw2]; sub_lk),
            by simp [w3, S', TreeLNDT.allForm, haw1, haw2, BDKSeq.allForm, hS'nf.1, hS'nf.2], rfl, ?_⟩
          have hAsz : (dnfToNDT A.neg).size ≤ 3 * A.size := by
            simpa [BDKLKForm.size_neg] using dnfToNDT_size_le A.neg
          have hBsz : (dnfToNDT B.neg).size ≤ 3 * B.size := by
            simpa [BDKLKForm.size_neg] using dnfToNDT_size_le B.neg
          have hcubAB : A.size ^ 3 + B.size ^ 3 ≤ (S.size BDKLKForm.size) ^ 3 := by
            have h1 := add_pow_le (a := A.size) (b := B.size) (k := 3) (by omega)
            have h2 : A.size + B.size ≤ S.size BDKLKForm.size := by
              simp only [BDKLKForm.size] at hABsz; omega
            exact Nat.le_trans h1 (Nat.pow_le_pow_left h2 3)
          have h13 := le_cube hSp
          simp only [w3, S', TreeLNDT.size, TreeBDKLK.size, BDKLKForm.size] at hS'sz hABsz hszw1 hszw2 ⊢
          omega

/-- **Theorem 4.9 (`2-LK ≤_p LNDT`):** Every DAG `2-LK` proof translates into a polynomial-size
normal-form DAG `LNDT` proof of `seq2LKToNDT goal`. -/
theorem dag2LK_to_dagLNDT {n : Nat} {goal : BDKSeq (BDKLKForm n)}
    (π : RestrictedBDKLKProof BDKLKForm.isDepth2 goal) :
    ∃ p : LNDTProof (seq2LKToNDT goal),
      p.steps.all (fun s => s.sequent.allForm NDTForm.isNormalForm) = true ∧
      p.size ≤ 610 * π.proof.size ^ 3 := by
  have hcompile : ∀ (prev : List (BDKSeq (BDKLKForm n))) (ss : List (BDKSepLKStep n))
      (b : LNDTBuf n NDTForm.isNormalForm) (idxMap : Nat → Nat),
      bdkLKStepsValid prev ss = true →
      ss.all (fun s => s.sequent.allForm BDKLKForm.isDepth2) = true →
      (∀ i S, getElem? prev i = some S → b.seqAt (idxMap i) = some (seq2LKToNDT S)) →
      ∃ (b' : LNDTBuf n NDTForm.isNormalForm) (idxMap' : Nat → Nat),
        (∀ i S, getElem? (prev ++ ss.map BDKSepLKStep.sequent) i = some S →
          b'.seqAt (idxMap' i) = some (seq2LKToNDT S)) ∧
        b'.size ≤ b.size +
          600 * ((ss.map (fun s => s.sequent.size BDKLKForm.size)).sum) ^ 3 := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro b idxMap _ _ hmap; exact ⟨b, idxMap, by simpa using hmap, by simp⟩
    | cons s rest ih =>
        intro b idxMap hval hall hmap
        simp only [bdkLKStepsValid, List.all_cons, Bool.and_eq_true] at hval hall
        have hstep : ∃ (b1 : LNDTBuf n NDTForm.isNormalForm) (newIdx : Nat),
            (∀ i S, getElem? prev i = some S → b1.seqAt (idxMap i) = some (seq2LKToNDT S)) ∧
            b1.seqAt newIdx = some (seq2LKToNDT s.sequent) ∧
            b1.size ≤ b.size + 600 * (s.sequent.size BDKLKForm.size) ^ 3 := by
          have push1 (st : LNDTStep n)
              (hv : st.isValid (b.steps.map LNDTStep.sequent) = true)
              (hseq : st.sequent = seq2LKToNDT s.sequent) :
              ∃ (b1 : LNDTBuf n NDTForm.isNormalForm) (newIdx : Nat),
                (∀ i S, getElem? prev i = some S → b1.seqAt (idxMap i) = some (seq2LKToNDT S)) ∧
                b1.seqAt newIdx = some (seq2LKToNDT s.sequent) ∧
                b1.size ≤ b.size + 600 * (s.sequent.size BDKLKForm.size) ^ 3 := by
            have hp : st.sequent.allForm NDTForm.isNormalForm = true :=
              hseq ▸ seq2LKToNDT_isNormalForm _
            refine ⟨b.push st hv hp, b.steps.length, fun i S h => b.push_old st hv hp (hmap i S h),
              by rw [b.push_new, hseq], ?_⟩
            rw [b.push_size, hseq]
            have h1 := seq2LKToNDT_size_le s.sequent
            have hSp := s.sequent.size_pos BDKLKForm.size
            have h13 := le_cube hSp
            omega
          cases s with
          | axId p S =>
              simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
              exact push1 (.axId p (seq2LKToNDT S))
                (by simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨mem_seq2LK_ant_of_dnf hval.1.1 rfl, mem_seq2LK_suc_of_dnf hval.1.2 rfl⟩) rfl
          | axEM p S =>
              simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
              exact push1 (.axEM p (seq2LKToNDT S))
                (by simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨mem_seq2LK_suc_of_dnf hval.1.1 rfl, mem_seq2LK_suc_of_dnf hval.1.2 rfl⟩) rfl
          | axContra p S =>
              simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
              exact push1 (.axContra p (seq2LKToNDT S))
                (by simp only [LNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨mem_seq2LK_ant_of_dnf hval.1.1 rfl, mem_seq2LK_ant_of_dnf hval.1.2 rfl⟩) rfl
          | axFalse S =>
              simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hval
              exact push1 (.axFalse (seq2LKToNDT S))
                (by simp only [LNDTStep.isValid, decide_eq_true_eq]
                    exact dnfToNDT_const false ▸ mem_seq2LK_ant_of_dnf hval.1 rfl) rfl
          | axTrue S =>
              simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hval
              exact push1 (.axTrue (seq2LKToNDT S))
                (by simp only [LNDTStep.isValid, decide_eq_true_eq]
                    exact dnfToNDT_const true ▸ mem_seq2LK_suc_of_dnf hval.1 rfl) rfl
          | struct i S =>
              dsimp only [BDKSepLKStep.isValid] at hval
              cases h1 : getElem? prev i with
              | none => simp [h1] at hval
              | some S₁ =>
                  simp only [h1, Bool.and_eq_true, listSubBool_eq_true_iff] at hval
                  have hm1 := hmap i S₁ h1; dsimp only [LNDTBuf.seqAt] at hm1
                  exact push1 (.struct (idxMap i) (seq2LKToNDT S))
                    (by simp only [LNDTStep.isValid, hm1, Bool.and_eq_true, listSubBool_eq_true_iff]
                        exact ⟨seq2LK_struct_ant hval.1.1 hval.1.2,
                          seq2LK_struct_suc hval.1.1 hval.1.2⟩) rfl
          | cut i₁ i₂ A S =>
              dsimp only [BDKSepLKStep.isValid] at hval
              cases h1 : getElem? prev i₁ with
              | none => simp [h1] at hval
              | some S₁ =>
                  cases h2 : getElem? prev i₂ with
                  | none => simp [h1, h2] at hval
                  | some S₂ =>
                      simp only [h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff] at hval
                      have hm1 := hmap i₁ S₁ h1; have hm2 := hmap i₂ S₂ h2
                      dsimp only [LNDTBuf.seqAt] at hm1 hm2
                      cases hd : A.isDNF with
                      | true =>
                          exact push1 (.cut (idxMap i₁) (idxMap i₂) (dnfToNDT A) (seq2LKToNDT S))
                            (by simp only [LNDTStep.isValid, hm1, hm2, Bool.and_eq_true,
                                  listSubBool_eq_true_iff]
                                exact ⟨⟨⟨seq2LK_ant_drop_suc hd hval.1.1.1.1 hval.1.1.1.2,
                                  seq2LK_suc_cons_dnf hval.1.1.1.1 hval.1.1.1.2⟩,
                                  seq2LK_ant_cons_dnf hval.1.1.2 hval.1.2⟩,
                                  seq2LK_suc_drop_ant hd hval.1.1.2 hval.1.2⟩) rfl
                      | false =>
                          exact push1 (.cut (idxMap i₂) (idxMap i₁) (dnfToNDT A.neg) (seq2LKToNDT S))
                            (by simp only [LNDTStep.isValid, hm1, hm2, Bool.and_eq_true,
                                  listSubBool_eq_true_iff]
                                exact ⟨⟨⟨seq2LK_ant_drop_ant_neg hd hval.1.1.2 hval.1.2,
                                  seq2LK_suc_cons_neg hval.1.1.2 hval.1.2⟩,
                                  seq2LK_ant_cons_neg hval.1.1.1.1 hval.1.1.1.2⟩,
                                  seq2LK_suc_drop_suc_neg hd hval.1.1.1.1 hval.1.1.1.2⟩) rfl
          | orL i₁ i₂ A B S =>
              dsimp only [BDKSepLKStep.isValid] at hval
              cases h1 : getElem? prev i₁ with
              | none => simp [h1] at hval
              | some S₁ =>
                  cases h2 : getElem? prev i₂ with
                  | none => simp [h1, h2] at hval
                  | some S₂ =>
                      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq,
                        listSubBool_eq_true_iff] at hval
                      have hm1 := hmap i₁ S₁ h1; have hm2 := hmap i₂ S₂ h2
                      dsimp only [LNDTBuf.seqAt] at hm1 hm2
                      have hSd2 := hall.1
                      simp only [BDKSepLKStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                        List.all_eq_true] at hSd2
                      have hABd := isDNF_of_or_depth2 (hSd2.1 _ hval.1.1.1.1.1)
                      have hABd' : A.isDNF = true ∧ B.isDNF = true := by
                        simpa [BDKLKForm.isDNF, Bool.and_eq_true] using hABd
                      exact push1 (.orL (idxMap i₁) (idxMap i₂) (dnfToNDT A) (dnfToNDT B)
                          (seq2LKToNDT S))
                        (by simp only [LNDTStep.isValid, hm1, hm2, Bool.and_eq_true,
                              decide_eq_true_eq, listSubBool_eq_true_iff]
                            exact ⟨⟨⟨⟨mem_seq2LK_ant_of_dnf hval.1.1.1.1.1 hABd,
                              seq2LK_ant_cons_dnf hval.1.1.1.1.2 hval.1.1.1.2⟩,
                              seq2LK_suc_drop_ant hABd'.1 hval.1.1.1.1.2 hval.1.1.1.2⟩,
                              seq2LK_ant_cons_dnf hval.1.1.2 hval.1.2⟩,
                              seq2LK_suc_drop_ant hABd'.2 hval.1.1.2 hval.1.2⟩) rfl
          | orR i A B S =>
              dsimp only [BDKSepLKStep.isValid] at hval
              cases h1 : getElem? prev i with
              | none => simp [h1] at hval
              | some S₁ =>
                  simp only [h1, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hval
                  have hm1 := hmap i S₁ h1; dsimp only [LNDTBuf.seqAt] at hm1
                  have hSd2 := hall.1
                  simp only [BDKSepLKStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                    List.all_eq_true] at hSd2
                  have hABd := isDNF_of_or_depth2 (hSd2.2 _ hval.1.1.1)
                  have hABd' : A.isDNF = true ∧ B.isDNF = true := by
                    simpa [BDKLKForm.isDNF, Bool.and_eq_true] using hABd
                  exact push1 (.orR (idxMap i) (dnfToNDT A) (dnfToNDT B) (seq2LKToNDT S))
                    (by simp only [LNDTStep.isValid, hm1, Bool.and_eq_true, decide_eq_true_eq,
                          listSubBool_eq_true_iff]
                        exact ⟨⟨mem_seq2LK_suc_of_dnf hval.1.1.1 hABd,
                          seq2LK_ant_drop2_suc hABd'.1 hABd'.2 hval.1.1.2 hval.1.2⟩,
                          seq2LK_suc_cons2_dnf hval.1.1.2 hval.1.2⟩) rfl
          | andL i A B S =>
              dsimp only [BDKSepLKStep.isValid] at hval
              cases h1 : getElem? prev i with
              | none => simp [h1] at hval
              | some S₁ =>
                  simp only [h1, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hval
                  have hSd2 := hall.1
                  simp only [BDKSepLKStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                    List.all_eq_true] at hSd2
                  have hABd2 : (BDKLKForm.and A B).isDepth2 = true := hSd2.1 _ hval.1.1.1
                  have hABsz : (BDKLKForm.and A B).size ≤ S.size BDKLKForm.size := by
                    have := mem_sz_le_sum BDKLKForm.size hval.1.1.1; simp only [BDKSeq.size] at *; omega
                  have hS'sz := seq2LKToNDT_size_le S
                  have hS'nf := seq2LKToNDT_isNormalForm S
                  simp only [BDKSeq.allForm, Bool.and_eq_true] at hS'nf
                  have hSp := S.size_pos BDKLKForm.size
                  let S' := seq2LKToNDT S
                  cases hd : (BDKLKForm.and A B).isDNF with
                  | true =>
                      have htm : A.isTerm = true ∧ B.isTerm = true := by
                        simpa [BDKLKForm.isDNF, BDKLKForm.isTerm, Bool.and_eq_true] using hd
                      have hAd : A.isDNF = true := isDNF_of_isTerm A htm.1
                      have hBd : B.isDNF = true := isDNF_of_isTerm B htm.2
                      obtain ⟨⟨g1, hvg1, _, hseqg1, hszg1⟩, ⟨g2, hvg2, _, hseqg2, hszg2⟩, _⟩ :=
                        (depth1ToDT_gadgets A B).1 htm.1 htm.2
                      have hsp1 := g1.toTreeLNDT_spec; have hsp2 := g2.toTreeLNDT_spec
                      have hAeq : dnfToNDT A = (depth1ToDT A).toNDT := dnfToNDT_of_isTerm A htm.1
                      have hBeq : dnfToNDT B = (depth1ToDT B).toNDT := dnfToNDT_of_isTerm B htm.2
                      have hABeq : dnfToNDT (.and A B) = (depth1ToDT (.and A B)).toNDT := rfl
                      have hABmem : dnfToNDT (.and A B) ∈ S'.ant := mem_seq2LK_ant_of_dnf hval.1.1.1 hd
                      let b1 := b.pushTree g1.toTreeLNDT (hsp1.2.1 hvg1) hsp1.2.2.2.1
                      let ig1 := b1.steps.length - 1
                      have hig1 := b.pushTree_new g1.toTreeLNDT (hsp1.2.1 hvg1) hsp1.2.2.2.1
                      have hm1 := b.pushTree_old g1.toTreeLNDT (hsp1.2.1 hvg1) hsp1.2.2.2.1 (hmap i S₁ h1)
                      let st1 := LNDTStep.cut ig1 (idxMap i) (dnfToNDT A) ⟨dnfToNDT B :: S'.ant, S'.suc⟩
                      have hv1 : st1.isValid (b1.steps.map LNDTStep.sequent) = true := by
                        dsimp only [LNDTBuf.seqAt] at hm1 hig1
                        simp only [st1, ig1, b1, LNDTStep.isValid, hm1, hig1, Bool.and_eq_true,
                          listSubBool_eq_true_iff]
                        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                        · rw [hsp1.1, hseqg1, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hABeq]
                          intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ hABmem
                        · rw [hsp1.1, hseqg1, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hAeq]; sub_lk
                        · intro X hX
                          rcases mem_seq2LK_ant_elim hX with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
                          · rcases List.mem_cons.mp (hval.1.1.2 C hC) with rfl | hC'
                            · exact List.mem_cons_self
                            · rcases List.mem_cons.mp hC' with rfl | hCa
                              · exact List.mem_cons_of_mem _ List.mem_cons_self
                              · exact List.mem_cons_of_mem _
                                  (List.mem_cons_of_mem _ (mem_seq2LK_ant_of_dnf hCa hCd))
                          · exact List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ (mem_seq2LK_ant_of_neg (hval.1.2 C hC) hCd))
                        · intro Y hY
                          rcases mem_seq2LK_suc_elim hY with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
                          · exact mem_seq2LK_suc_of_dnf (hval.1.2 C hC) hCd
                          · rcases List.mem_cons.mp (hval.1.1.2 C hC) with rfl | hC'
                            · rw [hAd] at hCd; cases hCd
                            · rcases List.mem_cons.mp hC' with rfl | hCa
                              · rw [hBd] at hCd; cases hCd
                              · exact mem_seq2LK_suc_of_neg hCa hCd
                      have hp1 : st1.sequent.allForm NDTForm.isNormalForm = true := by
                        simp [st1, S', LNDTStep.sequent, BDKSeq.allForm, hS'nf.1, hS'nf.2,
                          dnfToNDT_isNormalForm B]
                      let b2 := b1.push st1 hv1 hp1
                      let ic1 := b1.steps.length
                      let b3 := b2.pushTree g2.toTreeLNDT (hsp2.2.1 hvg2) hsp2.2.2.2.1
                      let ig2 := b3.steps.length - 1
                      have hig2 := b2.pushTree_new g2.toTreeLNDT (hsp2.2.1 hvg2) hsp2.2.2.2.1
                      have hic1 := b2.pushTree_old g2.toTreeLNDT (hsp2.2.1 hvg2) hsp2.2.2.2.1
                        (b1.push_new st1 hv1 hp1)
                      let st2 := LNDTStep.cut ig2 ic1 (dnfToNDT B) S'
                      have hv2 : st2.isValid (b3.steps.map LNDTStep.sequent) = true := by
                        dsimp only [LNDTBuf.seqAt] at hig2 hic1
                        simp only [st2, ig2, ic1, b3, b2, LNDTStep.isValid, hig2, hic1,
                          Bool.and_eq_true, listSubBool_eq_true_iff]
                        refine ⟨⟨⟨?_, ?_⟩, fun _ h => h⟩, fun _ h => h⟩
                        · rw [hsp2.1, hseqg2, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hABeq]
                          intro X hX; obtain rfl := List.mem_singleton.mp hX; exact hABmem
                        · rw [hsp2.1, hseqg2, dtSeqToNDT]; simp only [List.map_cons, List.map_nil, ← hBeq]; sub_lk
                      let b4 := b3.push st2 hv2 (seq2LKToNDT_isNormalForm S)
                      refine ⟨b4, b3.steps.length,
                        fun j T hT => b3.push_old st2 hv2 _ (b2.pushTree_old _ _ _
                          (b1.push_old st1 hv1 hp1 (b.pushTree_old _ _ _ (hmap j T hT)))),
                        b3.push_new st2 hv2 _, ?_⟩
                      have hsz4 : b4.size = b.size + g1.toTreeLNDT.size +
                          st1.sequent.size NDTForm.size + g2.toTreeLNDT.size +
                          S'.size NDTForm.size := by
                        have h4 := b3.push_size st2 hv2 (seq2LKToNDT_isNormalForm S)
                        have h3 := b2.pushTree_size g2.toTreeLNDT (hsp2.2.1 hvg2) hsp2.2.2.2.1
                        have h2 := b1.push_size st1 hv1 hp1
                        have h1 := b.pushTree_size g1.toTreeLNDT (hsp1.2.1 hvg1) hsp1.2.2.2.1
                        change (b3.push st2 hv2 (seq2LKToNDT_isNormalForm S)).size = _
                        rw [h4]; dsimp only [b3]; rw [h3]; dsimp only [b2]; rw [h2]; dsimp only [b1]; rw [h1]; rfl
                      have hBsz := dnfToNDT_size_le B
                      have hAB2 : (A.size + B.size + 2) ^ 2 ≤ 4 * (S.size BDKLKForm.size) ^ 2 := by
                        simp only [BDKLKForm.size] at hABsz; nlinarith
                      have h13 := le_cube hSp; have h23 := sq_le_cube hSp
                      have hst1sz : st1.sequent.size NDTForm.size =
                          S'.size NDTForm.size + (dnfToNDT B).size := by
                        simp [st1, LNDTStep.sequent, BDKSeq.size]; omega
                      rw [hst1sz, hsp1.2.2.2.2, hsp2.2.2.2.2] at hsz4
                      dsimp only [S'] at hsz4
                      simp only [BDKSepLKStep.sequent]; simp only [BDKLKForm.size] at hABsz
                      omega
                  | false =>
                      have hcnf : A.isCNF = true ∧ B.isCNF = true := by
                        simp only [BDKLKForm.isDepth2, hd, Bool.false_or, BDKLKForm.isCNF,
                          Bool.and_eq_true] at hABd2
                        exact hABd2
                      have hflipB : ∀ (X : BDKLKForm n) (Γ Δ : List (NDTForm n))
                          (cur : LNDTBuf n NDTForm.isNormalForm) (iw : Nat) (W : BDKSeq (NDTForm n)),
                          X.isCNF = true → cur.seqAt iw = some W →
                          Γ.all NDTForm.isNormalForm = true → Δ.all NDTForm.isNormalForm = true →
                          (∀ Z ∈ W.ant, Z ∈ (if X.isDNF then [dnfToNDT X] else []) ++ Γ) →
                          (∀ Z ∈ W.suc, Z ∈ (if !X.isDNF then [dnfToNDT X.neg] else []) ++ Δ) →
                          ∃ (cur' : LNDTBuf n NDTForm.isNormalForm) (iw' : Nat),
                            (∀ j T, cur.seqAt j = some T → cur'.seqAt j = some T) ∧
                            cur'.seqAt iw' = some ⟨Γ, dnfToNDT X.neg :: Δ⟩ ∧
                            cur'.size ≤ cur.size + 220 * X.size ^ 3 + (Γ.map NDTForm.size).sum +
                              (Δ.map NDTForm.size).sum + (dnfToNDT X.neg).size + 1 := by
                        intro X Γ Δ cur iw W hXc hcur hΓ hΔ hwa hws
                        have hpG : (BDKSeq.mk Γ (dnfToNDT X.neg :: Δ)).allForm NDTForm.isNormalForm = true := by
                          simp [BDKSeq.allForm, hΓ, hΔ, dnfToNDT_isNormalForm]
                        cases hXd : X.isDNF with
                        | false =>
                            let st := LNDTStep.struct iw ⟨Γ, dnfToNDT X.neg :: Δ⟩
                            have hv : st.isValid (cur.steps.map LNDTStep.sequent) = true := by
                              dsimp only [LNDTBuf.seqAt] at hcur
                              simp only [st, LNDTStep.isValid, hcur, Bool.and_eq_true,
                                listSubBool_eq_true_iff]
                              exact ⟨by simpa [hXd] using hwa, by simpa [hXd] using hws⟩
                            exact ⟨cur.push st hv hpG, cur.steps.length,
                              fun j T hT => cur.push_old st hv hpG hT, cur.push_new st hv hpG,
                              by rw [cur.push_size st hv hpG]; simp [st, LNDTStep.sequent, BDKSeq.size]; omega⟩
                        | true =>
                            obtain ⟨_, ⟨tf, hvtf, hatf, hseqtf, hsztf⟩⟩ := treeLNDT_depth1_flip X hXd hXc
                            let cur1 := cur.pushTree tf hvtf hatf
                            let itf := cur1.steps.length - 1
                            have hitf := cur.pushTree_new tf hvtf hatf
                            have hiw1 := cur.pushTree_old tf hvtf hatf hcur
                            let st := LNDTStep.cut itf iw (dnfToNDT X) ⟨Γ, dnfToNDT X.neg :: Δ⟩
                            have hv : st.isValid (cur1.steps.map LNDTStep.sequent) = true := by
                              dsimp only [LNDTBuf.seqAt] at hitf hiw1
                              simp only [st, itf, cur1, LNDTStep.isValid, hitf, hiw1,
                                Bool.and_eq_true, listSubBool_eq_true_iff]
                              exact ⟨⟨⟨by rw [hseqtf]; sub_lk, by rw [hseqtf]; sub_lk⟩,
                                by simpa [hXd] using hwa⟩,
                                fun Z hZ => List.mem_cons_of_mem _ (by simpa [hXd] using hws Z hZ)⟩
                            refine ⟨cur1.push st hv hpG, cur1.steps.length,
                              fun j T hT => cur1.push_old st hv hpG (cur.pushTree_old tf hvtf hatf hT),
                              cur1.push_new st hv hpG, ?_⟩
                            rw [cur1.push_size st hv hpG, cur.pushTree_size tf hvtf hatf]
                            simp [st, LNDTStep.sequent, BDKSeq.size]; omega
                      let Γ1 := (if B.isDNF then [dnfToNDT B] else []) ++ S'.ant
                      let Δ1 := (if !B.isDNF then [dnfToNDT B.neg] else []) ++ S'.suc
                      have hΓ1nf : Γ1.all NDTForm.isNormalForm = true := by
                        dsimp only [Γ1, S']; split <;> simp [hS'nf.1, dnfToNDT_isNormalForm]
                      have hΔ1nf : Δ1.all NDTForm.isNormalForm = true := by
                        dsimp only [Δ1, S']; split <;> simp [hS'nf.2, dnfToNDT_isNormalForm]
                      obtain ⟨b1, iw1, hold1, hiw1, hsz1⟩ :=
                        hflipB A Γ1 Δ1 b (idxMap i) (seq2LKToNDT S₁) hcnf.1 (hmap i S₁ h1) hΓ1nf hΔ1nf
                          (fun X hX => by
                            rcases mem_seq2LK_ant_elim hX with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
                            · rcases List.mem_cons.mp (hval.1.1.2 C hC) with rfl | hC'
                              · simp [hCd]
                              · rcases List.mem_cons.mp hC' with rfl | hCa
                                · apply List.mem_append_right; simp [Γ1, hCd]
                                · apply List.mem_append_right
                                  exact List.mem_append_right _ (mem_seq2LK_ant_of_dnf hCa hCd)
                            · apply List.mem_append_right
                              exact List.mem_append_right _ (mem_seq2LK_ant_of_neg (hval.1.2 C hC) hCd))
                          (fun Y hY => by
                            rcases mem_seq2LK_suc_elim hY with ⟨C, hC, hCd, rfl⟩ | ⟨C, hC, hCd, rfl⟩
                            · apply List.mem_append_right
                              exact List.mem_append_right _ (mem_seq2LK_suc_of_dnf (hval.1.2 C hC) hCd)
                            · rcases List.mem_cons.mp (hval.1.1.2 C hC) with rfl | hC'
                              · simp [hCd]
                              · rcases List.mem_cons.mp hC' with rfl | hCa
                                · apply List.mem_append_right; simp [Δ1, hCd]
                                · apply List.mem_append_right
                                  exact List.mem_append_right _ (mem_seq2LK_suc_of_neg hCa hCd))
                      obtain ⟨b2, iw2, hold2, hiw2, hsz2⟩ :=
                        hflipB B S'.ant (dnfToNDT A.neg :: S'.suc) b1 iw1 ⟨Γ1, dnfToNDT A.neg :: Δ1⟩
                          hcnf.2 hiw1 hS'nf.1 (by simp [S', hS'nf.2, dnfToNDT_isNormalForm])
                          (fun _ h => h)
                          (fun Y hY => by
                            rcases List.mem_cons.mp hY with rfl | hY'
                            · exact List.mem_append_right _ List.mem_cons_self
                            · rcases List.mem_append.mp hY' with h1' | h2'
                              · exact List.mem_append_left _ h1'
                              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
                      let stFin := LNDTStep.orR iw2 (dnfToNDT A.neg) (dnfToNDT B.neg) S'
                      have hABneg_mem : .or (dnfToNDT A.neg) (dnfToNDT B.neg) ∈ S'.suc :=
                        mem_seq2LK_suc_of_neg hval.1.1.1 hd
                      have hvFin : stFin.isValid (b2.steps.map LNDTStep.sequent) = true := by
                        dsimp only [LNDTBuf.seqAt] at hiw2
                        simp only [stFin, LNDTStep.isValid, hiw2, Bool.and_eq_true,
                          decide_eq_true_eq, listSubBool_eq_true_iff]
                        exact ⟨⟨hABneg_mem, fun _ h => h⟩, by sub_lk⟩
                      let b3 := b2.push stFin hvFin (seq2LKToNDT_isNormalForm S)
                      refine ⟨b3, b2.steps.length,
                        fun j T hT => b2.push_old stFin hvFin _ (hold2 _ _ (hold1 _ _ (hmap j T hT))),
                        b2.push_new stFin hvFin _, ?_⟩
                      have hsz3 : b3.size = b2.size + S'.size NDTForm.size :=
                        b2.push_size stFin hvFin _
                      have hAsz : (dnfToNDT A.neg).size ≤ 3 * A.size := by
                        simpa [BDKLKForm.size_neg] using dnfToNDT_size_le A.neg
                      have hBsz1 : (dnfToNDT B).size ≤ 3 * B.size := dnfToNDT_size_le B
                      have hBsz2 : (dnfToNDT B.neg).size ≤ 3 * B.size := by
                        simpa [BDKLKForm.size_neg] using dnfToNDT_size_le B.neg
                      have hΓ1_le : (Γ1.map NDTForm.size).sum ≤ 3 * B.size + (S'.ant.map NDTForm.size).sum := by
                        dsimp only [Γ1]; split; simp; omega; simp
                      have hΔ1_le : (Δ1.map NDTForm.size).sum ≤ 3 * B.size + (S'.suc.map NDTForm.size).sum := by
                        dsimp only [Δ1]; split; simp; omega; simp
                      have hcubAB : A.size ^ 3 + B.size ^ 3 ≤ (S.size BDKLKForm.size) ^ 3 := by
                        have h1' := add_pow_le (a := A.size) (b := B.size) (k := 3) (by omega)
                        have h2' : A.size + B.size ≤ S.size BDKLKForm.size := by
                          simp only [BDKLKForm.size] at hABsz; omega
                        exact Nat.le_trans h1' (Nat.pow_le_pow_left h2' 3)
                      have h13 := le_cube hSp
                      have hS'sum : (S'.ant.map NDTForm.size).sum + (S'.suc.map NDTForm.size).sum + 1 =
                          S'.size NDTForm.size := rfl
                      simp only [List.map_cons, List.sum_cons] at hsz2
                      dsimp only [S'] at hS'sum hΓ1_le hΔ1_le hsz1 hsz2 hsz3
                      simp only [BDKSepLKStep.sequent]; simp only [BDKLKForm.size] at hABsz
                      omega
          | andR i₁ i₂ A B S =>
              dsimp only [BDKSepLKStep.isValid] at hval
              cases h1 : getElem? prev i₁ with
              | none => simp [h1] at hval
              | some S₁ =>
                  cases h2 : getElem? prev i₂ with
                  | none => simp [h1, h2] at hval
                  | some S₂ =>
                      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq,
                        listSubBool_eq_true_iff] at hval
                      have hSd2 := hall.1
                      simp only [BDKSepLKStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                        List.all_eq_true] at hSd2
                      have hABd2 : (BDKLKForm.and A B).isDepth2 = true := hSd2.2 _ hval.1.1.1.1.1
                      have hABsz : (BDKLKForm.and A B).size ≤ S.size BDKLKForm.size := by
                        have := mem_sz_le_sum BDKLKForm.size hval.1.1.1.1.1
                        simp only [BDKSeq.size] at *; omega
                      have hS'sz := seq2LKToNDT_size_le S
                      have hS'nf := seq2LKToNDT_isNormalForm S
                      simp only [BDKSeq.allForm, Bool.and_eq_true] at hS'nf
                      have hSp := S.size_pos BDKLKForm.size
                      let S' := seq2LKToNDT S
                      cases hd : (BDKLKForm.and A B).isDNF with
                      | true =>
                          have htm : A.isTerm = true ∧ B.isTerm = true := by
                            simpa [BDKLKForm.isDNF, BDKLKForm.isTerm, Bool.and_eq_true] using hd
                          have hAd : A.isDNF = true := isDNF_of_isTerm A htm.1
                          have hBd : B.isDNF = true := isDNF_of_isTerm B htm.2
                          obtain ⟨_, _, ⟨g3, hvg3, _, hseqg3, hszg3⟩⟩ :=
                            (depth1ToDT_gadgets A B).1 htm.1 htm.2
                          have hsp3 := g3.toTreeLNDT_spec
                          have hAeq : dnfToNDT A = (depth1ToDT A).toNDT := dnfToNDT_of_isTerm A htm.1
                          have hBeq : dnfToNDT B = (depth1ToDT B).toNDT := dnfToNDT_of_isTerm B htm.2
                          have hABeq : dnfToNDT (.and A B) = (depth1ToDT (.and A B)).toNDT := rfl
                          have hABmem : dnfToNDT (.and A B) ∈ S'.suc :=
                            mem_seq2LK_suc_of_dnf hval.1.1.1.1.1 hd
                          let b1 := b.pushTree g3.toTreeLNDT (hsp3.2.1 hvg3) hsp3.2.2.2.1
                          let ig3 := b1.steps.length - 1
                          have hig3 := b.pushTree_new g3.toTreeLNDT (hsp3.2.1 hvg3) hsp3.2.2.2.1
                          have hm1 := b.pushTree_old g3.toTreeLNDT (hsp3.2.1 hvg3) hsp3.2.2.2.1 (hmap i₁ S₁ h1)
                          let st1 := LNDTStep.cut (idxMap i₁) ig3 (dnfToNDT A) ⟨dnfToNDT B :: S'.ant, S'.suc⟩
                          have hv1 : st1.isValid (b1.steps.map LNDTStep.sequent) = true := by
                            dsimp only [LNDTBuf.seqAt] at hm1 hig3
                            simp only [st1, ig3, b1, LNDTStep.isValid, hm1, hig3, Bool.and_eq_true,
                              listSubBool_eq_true_iff]
                            refine ⟨⟨⟨fun _ hX => List.mem_cons_of_mem _
                                (seq2LK_ant_drop_suc hAd hval.1.1.1.1.2 hval.1.1.1.2 _ hX),
                              seq2LK_suc_cons_dnf hval.1.1.1.1.2 hval.1.1.1.2⟩, ?_⟩, ?_⟩
                            · rw [hsp3.1, hseqg3, dtSeqToNDT]; simp only [List.map_cons,
                                List.map_nil, ← hAeq, ← hBeq]; sub_lk
                            · rw [hsp3.1, hseqg3, dtSeqToNDT]; simp only [List.map_cons,
                                List.map_nil, ← hABeq]; intro Y hY
                              obtain rfl := List.mem_singleton.mp hY; exact hABmem
                          have hp1 : st1.sequent.allForm NDTForm.isNormalForm = true := by
                            simp [st1, S', LNDTStep.sequent, BDKSeq.allForm, hS'nf.1, hS'nf.2,
                              dnfToNDT_isNormalForm B]
                          let b2 := b1.push st1 hv1 hp1
                          let ic1 := b1.steps.length
                          have hic1 := b1.push_new st1 hv1 hp1
                          have hm2 := b1.push_old st1 hv1 hp1
                            (b.pushTree_old g3.toTreeLNDT (hsp3.2.1 hvg3) hsp3.2.2.2.1 (hmap i₂ S₂ h2))
                          let st2 := LNDTStep.cut (idxMap i₂) ic1 (dnfToNDT B) S'
                          have hv2 : st2.isValid (b2.steps.map LNDTStep.sequent) = true := by
                            dsimp only [LNDTBuf.seqAt] at hm2 hic1
                            simp only [st2, ic1, b2, LNDTStep.isValid, hm2, hic1, Bool.and_eq_true,
                              listSubBool_eq_true_iff]
                            exact ⟨⟨⟨seq2LK_ant_drop_suc hBd hval.1.1.2 hval.1.2,
                              seq2LK_suc_cons_dnf hval.1.1.2 hval.1.2⟩, fun _ h => h⟩, fun _ h => h⟩
                          let b3 := b2.push st2 hv2 (seq2LKToNDT_isNormalForm S)
                          refine ⟨b3, b2.steps.length,
                            fun j T hT => b2.push_old st2 hv2 _ (b1.push_old st1 hv1 hp1
                              (b.pushTree_old g3.toTreeLNDT (hsp3.2.1 hvg3) hsp3.2.2.2.1 (hmap j T hT))),
                            b2.push_new st2 hv2 _, ?_⟩
                          have hsz3 : b3.size = b.size + g3.toTreeLNDT.size +
                              st1.sequent.size NDTForm.size + S'.size NDTForm.size := by
                            have h3 := b2.push_size st2 hv2 (seq2LKToNDT_isNormalForm S)
                            have h2 := b1.push_size st1 hv1 hp1
                            have h1 := b.pushTree_size g3.toTreeLNDT (hsp3.2.1 hvg3) hsp3.2.2.2.1
                            change (b2.push st2 hv2 (seq2LKToNDT_isNormalForm S)).size = _
                            rw [h3]; dsimp only [b2]; rw [h2]; dsimp only [b1]; rw [h1]; rfl
                          have hBsz := dnfToNDT_size_le B
                          have hAB2 : (A.size + B.size + 2) ^ 2 ≤ 4 * (S.size BDKLKForm.size) ^ 2 := by
                            simp only [BDKLKForm.size] at hABsz; nlinarith
                          have h13 := le_cube hSp; have h23 := sq_le_cube hSp
                          have hst1sz : st1.sequent.size NDTForm.size =
                              S'.size NDTForm.size + (dnfToNDT B).size := by
                            simp [st1, LNDTStep.sequent, BDKSeq.size]; omega
                          rw [hst1sz, hsp3.2.2.2.2] at hsz3
                          dsimp only [S'] at hsz3
                          simp only [BDKSepLKStep.sequent]; simp only [BDKLKForm.size] at hABsz
                          omega
                      | false =>
                          have hcnf : A.isCNF = true ∧ B.isCNF = true := by
                            simp only [BDKLKForm.isDepth2, hd, Bool.false_or, BDKLKForm.isCNF,
                              Bool.and_eq_true] at hABd2
                            exact hABd2
                          have hflipB : ∀ (X : BDKLKForm n) (cur : LNDTBuf n NDTForm.isNormalForm)
                              (iw : Nat) (W : BDKSeq (NDTForm n)),
                              X.isCNF = true → cur.seqAt iw = some W →
                              (∀ Z ∈ W.ant, Z ∈ (if !X.isDNF then [dnfToNDT X.neg] else []) ++ S'.ant) →
                              (∀ Z ∈ W.suc, Z ∈ (if X.isDNF then [dnfToNDT X] else []) ++ S'.suc) →
                              ∃ (cur' : LNDTBuf n NDTForm.isNormalForm) (iw' : Nat),
                                (∀ j T, cur.seqAt j = some T → cur'.seqAt j = some T) ∧
                                cur'.seqAt iw' = some ⟨dnfToNDT X.neg :: S'.ant, S'.suc⟩ ∧
                                cur'.size ≤ cur.size + 220 * X.size ^ 3 + S'.size NDTForm.size +
                                  (dnfToNDT X.neg).size := by
                            intro X cur iw W hXc hcur hwa hws
                            have hpG : (BDKSeq.mk (dnfToNDT X.neg :: S'.ant) S'.suc).allForm
                                NDTForm.isNormalForm = true := by
                              simp [S', BDKSeq.allForm, hS'nf.1, hS'nf.2, dnfToNDT_isNormalForm]
                            cases hXd : X.isDNF with
                            | false =>
                                let st := LNDTStep.struct iw ⟨dnfToNDT X.neg :: S'.ant, S'.suc⟩
                                have hv : st.isValid (cur.steps.map LNDTStep.sequent) = true := by
                                  dsimp only [LNDTBuf.seqAt] at hcur
                                  simp only [st, LNDTStep.isValid, hcur, Bool.and_eq_true,
                                    listSubBool_eq_true_iff]
                                  exact ⟨by simpa [hXd] using hwa, by simpa [hXd] using hws⟩
                                exact ⟨cur.push st hv hpG, cur.steps.length,
                                  fun j T hT => cur.push_old st hv hpG hT, cur.push_new st hv hpG,
                                  by rw [cur.push_size st hv hpG]; simp [st, LNDTStep.sequent, BDKSeq.size]; omega⟩
                            | true =>
                                obtain ⟨⟨tf, hvtf, hatf, hseqtf, hsztf⟩, _⟩ :=
                                  treeLNDT_depth1_flip X hXd hXc
                                let cur1 := cur.pushTree tf hvtf hatf
                                let itf := cur1.steps.length - 1
                                have hitf := cur.pushTree_new tf hvtf hatf
                                have hiw1 := cur.pushTree_old tf hvtf hatf hcur
                                let st := LNDTStep.cut iw itf (dnfToNDT X)
                                  ⟨dnfToNDT X.neg :: S'.ant, S'.suc⟩
                                have hv : st.isValid (cur1.steps.map LNDTStep.sequent) = true := by
                                  dsimp only [LNDTBuf.seqAt] at hitf hiw1
                                  simp only [st, itf, cur1, LNDTStep.isValid, hitf, hiw1,
                                    Bool.and_eq_true, listSubBool_eq_true_iff]
                                  exact ⟨⟨⟨fun Z hZ => List.mem_cons_of_mem _ (by simpa [hXd] using hwa Z hZ),
                                    by simpa [hXd] using hws⟩, by rw [hseqtf]; sub_lk⟩,
                                    by rw [hseqtf]; sub_lk⟩
                                refine ⟨cur1.push st hv hpG, cur1.steps.length,
                                  fun j T hT => cur1.push_old st hv hpG (cur.pushTree_old tf hvtf hatf hT),
                                  cur1.push_new st hv hpG, ?_⟩
                                rw [cur1.push_size st hv hpG, cur.pushTree_size tf hvtf hatf]
                                simp [st, LNDTStep.sequent, BDKSeq.size]; omega
                          obtain ⟨b1, iw1, hold1, hiw1, hsz1⟩ :=
                            hflipB A b (idxMap i₁) (seq2LKToNDT S₁) hcnf.1 (hmap i₁ S₁ h1)
                              (seq2LK_andR_flip_ant hval.1.1.1.1.2 hval.1.1.1.2)
                              (seq2LK_andR_flip_suc hval.1.1.1.1.2 hval.1.1.1.2)
                          obtain ⟨b2, iw2, hold2, hiw2, hsz2⟩ :=
                            hflipB B b1 (idxMap i₂) (seq2LKToNDT S₂) hcnf.2 (hold1 _ _ (hmap i₂ S₂ h2))
                              (seq2LK_andR_flip_ant hval.1.1.2 hval.1.2)
                              (seq2LK_andR_flip_suc hval.1.1.2 hval.1.2)
                          have hiw1_2 := hold2 _ _ hiw1
                          let stFin := LNDTStep.orL iw1 iw2 (dnfToNDT A.neg) (dnfToNDT B.neg) S'
                          have hABneg_mem : .or (dnfToNDT A.neg) (dnfToNDT B.neg) ∈ S'.ant :=
                            mem_seq2LK_ant_of_neg hval.1.1.1.1.1 hd
                          have hvFin : stFin.isValid (b2.steps.map LNDTStep.sequent) = true := by
                            dsimp only [LNDTBuf.seqAt] at hiw1_2 hiw2
                            simp only [stFin, LNDTStep.isValid, hiw1_2, hiw2, Bool.and_eq_true,
                              decide_eq_true_eq, listSubBool_eq_true_iff]
                            exact ⟨⟨⟨⟨hABneg_mem, fun _ h => h⟩, fun _ h => h⟩, fun _ h => h⟩,
                              fun _ h => h⟩
                          let b3 := b2.push stFin hvFin (seq2LKToNDT_isNormalForm S)
                          refine ⟨b3, b2.steps.length,
                            fun j T hT => b2.push_old stFin hvFin _ (hold2 _ _ (hold1 _ _ (hmap j T hT))),
                            b2.push_new stFin hvFin _, ?_⟩
                          have hsz3 : b3.size = b2.size + S'.size NDTForm.size :=
                            b2.push_size stFin hvFin _
                          have hAsz : (dnfToNDT A.neg).size ≤ 3 * A.size := by
                            simpa [BDKLKForm.size_neg] using dnfToNDT_size_le A.neg
                          have hBsz : (dnfToNDT B.neg).size ≤ 3 * B.size := by
                            simpa [BDKLKForm.size_neg] using dnfToNDT_size_le B.neg
                          have hcubAB : A.size ^ 3 + B.size ^ 3 ≤ (S.size BDKLKForm.size) ^ 3 := by
                            have h1' := add_pow_le (a := A.size) (b := B.size) (k := 3) (by omega)
                            have h2' : A.size + B.size ≤ S.size BDKLKForm.size := by
                              simp only [BDKLKForm.size] at hABsz; omega
                            exact Nat.le_trans h1' (Nat.pow_le_pow_left h2' 3)
                          have h13 := le_cube hSp
                          simp only [S', BDKSepLKStep.sequent, BDKLKForm.size] at hsz3 hS'sz hABsz hsz1 hsz2 ⊢
                          omega
        obtain ⟨b1, newIdx, hold, hnew, hsz1⟩ := hstep
        let idxMap1 : Nat → Nat := fun j => if j = prev.length then newIdx else idxMap j
        have hmap1 : ∀ i S, getElem? (prev ++ [s.sequent]) i = some S →
            b1.seqAt (idxMap1 i) = some (seq2LKToNDT S) := by
          intro i S hi
          by_cases hlt : i < prev.length
          · rw [List.getElem?_append_left hlt] at hi
            dsimp only [idxMap1]; rw [ite_eq_right (by omega)]; exact hold i S hi
          · rw [List.getElem?_append_right (by omega)] at hi
            cases hsub : i - prev.length with
            | zero =>
                rw [hsub] at hi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi; dsimp only [idxMap1]; rw [ite_eq_left (by omega)]; exact hnew
            | succ k => rw [hsub] at hi; simp at hi
        obtain ⟨b', idxMap', hmap', hsz'⟩ := ih (prev ++ [s.sequent]) b1 idxMap1 hval.2 hall.2 hmap1
        refine ⟨b', idxMap', ?_, ?_⟩
        · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hmap'
        · have hpow : (s.sequent.size BDKLKForm.size) ^ 3 +
              ((rest.map (fun x => x.sequent.size BDKLKForm.size)).sum) ^ 3 ≤
              (s.sequent.size BDKLKForm.size +
                (rest.map (fun x => x.sequent.size BDKLKForm.size)).sum) ^ 3 :=
            add_pow_le (by omega)
          simp only [List.map_cons, List.sum_cons]; omega
  let b0 : LNDTBuf n NDTForm.isNormalForm := { steps := [], valid := rfl, allP := rfl }
  obtain ⟨b1, idxMap, hmap, hsz1⟩ :=
    hcompile [] π.proof.steps b0 (fun _ => 0) π.proof.valid π.allP (fun _ _ h => by simp at h)
  have hlast_get : getElem? (π.proof.steps.map BDKSepLKStep.sequent) (π.proof.steps.length - 1) =
      some goal := by
    have hpos := List.length_pos_of_ne_nil π.proof.nonempty
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
      ← List.getLast_eq_getElem π.proof.nonempty, π.proof.last_eq]
  have hm_last := hmap (π.proof.steps.length - 1) goal (by simpa using hlast_get)
  have hfinv : (LNDTStep.struct (idxMap (π.proof.steps.length - 1)) (seq2LKToNDT goal)).isValid
      (b1.steps.map LNDTStep.sequent) = true := by
    dsimp only [LNDTBuf.seqAt] at hm_last
    simp only [LNDTStep.isValid, hm_last, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun _ h => h, fun _ h => h⟩
  let b2 := b1.push (.struct (idxMap (π.proof.steps.length - 1)) (seq2LKToNDT goal))
    hfinv (seq2LKToNDT_isNormalForm goal)
  refine ⟨{ steps := b2.steps, valid := b2.valid, nonempty := by simp [b2, LNDTBuf.push],
            last_eq := by simp [b2, LNDTBuf.push, LNDTStep.sequent] }, b2.allP, ?_⟩
  have hsz2 : b2.size = b1.size + (seq2LKToNDT goal).size NDTForm.size := b1.push_size _ hfinv _
  have hgsz : goal.size BDKLKForm.size ≤ π.proof.size := by
    simpa [BDKSepLKProof.size, π.proof.last_eq] using
      mem_sz_le_sum (fun x : BDKSepLKStep n => x.sequent.size BDKLKForm.size)
        (List.getLast_mem π.proof.nonempty)
  have hS'sz := seq2LKToNDT_size_le goal
  have hPpos : 1 ≤ π.proof.size := Nat.le_trans (goal.size_pos BDKLKForm.size) hgsz
  have hb0z : b0.size = 0 := rfl
  rw [hb0z, Nat.zero_add] at hsz1
  have h13 := le_cube hPpos
  dsimp only [BDKSepLKProof.size] at hgsz hPpos h13
  change b2.size ≤ 610 * (π.proof.steps.map (fun s => s.sequent.size BDKLKForm.size)).sum ^ 3
  omega

/-- Cut-free normal-form `Tree-LNDT` CNF bridge: `[(dtDisj c).toNDT] ⟹ [dnfToNDT (clauseToBDKLK c)]`. -/
theorem treeLNDT_dtDisj_to_clause {n : Nat} :
    ∀ c : Clause n,
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨[(dtDisj c).toNDT], [dnfToNDT (clauseToBDKLK c)]⟩ ∧
        t.size ≤ 20 * (c.length + 1) ^ 2
  | [] =>
      ⟨.axFalse ⟨[.const false], [.const false]⟩, by simp [TreeLNDT.isValid],
       by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT], rfl,
       by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]⟩
  | [p] =>
      ⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeLNDT.isValid],
       by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT], rfl,
       by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]⟩
  | p :: q :: ps => by
      obtain ⟨tih, hvih, haih, hseqih, hszih⟩ := treeLNDT_dtDisj_to_clause (q :: ps)
      let Fq := dnfToNDT (clauseToBDKLK (q :: ps))
      let Fp := NDTForm.or (.atom p) Fq
      have hFp_eq : Fp = dnfToNDT (clauseToBDKLK (p :: q :: ps)) := rfl
      have hFpnf : Fp.isNormalForm = true := hFp_eq ▸ dnfToNDT_isNormalForm _
      have hDqnf : (dtDisj (q :: ps)).toNDT.isNormalForm = true :=
        NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT _)
      have hDpnf : (dtDisj (p :: q :: ps)).toNDT.isNormalForm = true :=
        NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT _)
      let tL := TreeLNDT.orR tih (.atom p) Fq ⟨[(dtDisj (q :: ps)).toNDT], [.atom p, Fp]⟩
      let tR := TreeLNDT.orR (.axId p ⟨[.atom p], [.atom p]⟩) (.atom p) Fq ⟨[.atom p], [Fp]⟩
      let t := TreeLNDT.decL tL tR (dtDisj (q :: ps)).toNDT (.atom p) p
        ⟨[(dtDisj (p :: q :: ps)).toNDT], [Fp]⟩
      have hvtL : tL.isValid = true := TreeLNDT.isValid_orR hvih (List.mem_cons_of_mem _ List.mem_cons_self)
        (by rw [hseqih]; sub_lk) (by rw [hseqih]; sub_lk)
      have hvtR : tR.isValid = true := TreeLNDT.isValid_orR (by simp [TreeLNDT.isValid])
        List.mem_cons_self (by sub_lk) (by sub_lk)
      refine ⟨t, TreeLNDT.isValid_decL hvtL hvtR List.mem_cons_self
          (by sub_lk) (by sub_lk) (by sub_lk) (by sub_lk),
        by simp [t, tL, tR, TreeLNDT.allForm, haih, BDKSeq.allForm, hDpnf, hDqnf, hFpnf,
          NDTForm.isNormalForm, NDTForm.isDT], rfl, ?_⟩
      have hDpsz : (dtDisj (p :: q :: ps)).size ≤ 2 * (ps.length + 2) + 1 := by
        have := dtDisj_size_le (p :: q :: ps); simp only [List.length_cons] at this; omega
      have hDqsz : (dtDisj (q :: ps)).size ≤ 2 * (ps.length + 1) + 1 := by
        have := dtDisj_size_le (q :: ps); simp only [List.length_cons] at this; omega
      have hFpsz : Fp.size ≤ 6 * (ps.length + 2) + 3 := by
        have h1 := dnfToNDT_size_le (clauseToBDKLK (p :: q :: ps))
        have h2 := size_clauseToBDKLK_le (p :: q :: ps)
        simp only [List.length_cons] at h2; rw [hFp_eq]; omega
      simp only [t, tL, tR, TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, DTForm.size_toNDT, NDTForm.size, List.length_cons, Nat.add_zero] at hszih ⊢
      nlinarith

/-! ## Section 3: `CNFProofSystem` Packaging & Theorem 4.9 Master Theorems -/

/-- DAG-like `2-LK` packaged as a sound `CNFProofSystem`. -/
def lk2CNFSystem : CNFProofSystem where
  Proof := fun cnf => RestrictedBDKLKProof BDKLKForm.isDepth2 (cnfLKSeq cnf)
  size := fun π => π.proof.size
  sound := fun π => unsat_of_cnfLKSeq_valid (bdkLK_sound π.proof)

/-- Tree-like `Tree-2-LK` packaged as a sound `CNFProofSystem`. -/
def treeLK2CNFSystem : CNFProofSystem where
  Proof := fun cnf => RestrictedTreeBDKLK BDKLKForm.isDepth2 (cnfLKSeq cnf)
  size := fun π => π.tree.size
  sound := fun π => unsat_of_cnfLKSeq_valid (by rw [← π.sequent_eq]; exact π.tree.sound π.valid)

private theorem cnfLKSeq_isDepth2 {n : Nat} (cnf : CNF n) :
    (cnfLKSeq cnf).allForm BDKLKForm.isDepth2 = true := by
  have h := cnfLKSeq_isDepth1 cnf
  simp only [cnfLKSeq, BDKSeq.allForm, List.all_nil, Bool.and_true, List.all_eq_true] at h ⊢
  intro F hF; exact BDKLKForm.isDepth2_of_isDepth1 F (h F hF)

private theorem tree2LK_cutList {n : Nat} {B : Nat} :
    ∀ (Ds Γ : List (BDKLKForm n)) (t₂ : TreeBDKLK n),
      t₂.isValid = true → t₂.allForm BDKLKForm.isDepth2 = true →
      Γ.all BDKLKForm.isDepth2 = true → (∀ D ∈ Ds, D.isDepth2 = true) →
      t₂.sequent = ⟨Ds ++ Γ, []⟩ →
      (∀ D ∈ Ds, ∃ F ∈ Γ, ∃ g : TreeBDKLK n, g.isValid = true ∧
        g.allForm BDKLKForm.isDepth2 = true ∧ g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) →
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.allForm BDKLKForm.isDepth2 = true ∧
        t.sequent = ⟨Γ, []⟩ ∧
        t.size ≤ t₂.size + Ds.length * (B + (Ds.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + 1)
  | [], _, t₂, hv, ha, _, _, hseq, _ => ⟨t₂, hv, ha, hseq, by simp⟩
  | D :: Ds, Γ, t₂, hv, ha, hΓ, hDs, hseq, hbr => by
      obtain ⟨F, hF, g, hvg, hag, hseqg, hszg⟩ := hbr D List.mem_cons_self
      let t₁ := TreeBDKLK.cut g t₂ D ⟨Ds ++ Γ, []⟩
      have hv₁ : t₁.isValid = true := TreeBDKLK.isValid_cut hvg hv
        (by rw [hseqg]; intro X hX; obtain rfl := List.mem_singleton.mp hX
            exact List.mem_append_right _ hF)
        (by rw [hseqg]; sub_lk) (by rw [hseq]; intro _ h; exact h) (by rw [hseq]; intro _ h; exact h)
      have ha₁ : t₁.allForm BDKLKForm.isDepth2 = true := by
        simp only [t₁, TreeBDKLK.allForm, hag, ha, BDKSeq.allForm, List.all_append, List.all_nil,
          hΓ, Bool.true_and, Bool.and_true, List.all_eq_true]
        intro X hX; exact hDs X (List.mem_cons_of_mem _ hX)
      obtain ⟨t, hvt, hat, hseqt, hszt⟩ := tree2LK_cutList Ds Γ t₁ hv₁ ha₁ hΓ
        (fun X hX => hDs X (List.mem_cons_of_mem _ hX)) rfl
        (fun X hX => hbr X (List.mem_cons_of_mem _ hX))
      refine ⟨t, hvt, hat, hseqt, ?_⟩
      simp only [t₁, TreeBDKLK.size, BDKSeq.size, List.map_append, List.sum_append, List.map_nil,
        List.sum_nil, List.map_cons, List.sum_cons, List.length_cons, Nat.add_zero] at hszt ⊢
      have hmul : Ds.length * (B + (Ds.map BDKLKForm.size).sum + (Γ.map BDKLKForm.size).sum + 1) ≤
          Ds.length * (B + (D.size + (Ds.map BDKLKForm.size).sum) + (Γ.map BDKLKForm.size).sum + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (Ds.length + 1) * (B + (D.size + (Ds.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + 1) =
          Ds.length * (B + (D.size + (Ds.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + 1) +
          (B + (D.size + (Ds.map BDKLKForm.size).sum) + (Γ.map BDKLKForm.size).sum + 1) := by ring
      omega

private theorem lk2Buf_cutList {n : Nat} {B : Nat} :
    ∀ (Ds Γ : List (BDKLKForm n)) (b : LKBuf n BDKLKForm.isDepth2) (idx : Nat),
      Γ.all BDKLKForm.isDepth2 = true → (∀ D ∈ Ds, D.isDepth2 = true) →
      b.seqAt idx = some ⟨Ds ++ Γ, []⟩ →
      (∀ D ∈ Ds, ∃ F ∈ Γ, ∃ g : TreeBDKLK n, g.isValid = true ∧
        g.allForm BDKLKForm.isDepth2 = true ∧ g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) →
      ∃ (b' : LKBuf n BDKLKForm.isDepth2) (idx' : Nat),
        b'.seqAt idx' = some ⟨Γ, []⟩ ∧
        b'.size ≤ b.size + Ds.length * (B + (Ds.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + 1)
  | [], _, b, idx, _, _, hseq, _ => ⟨b, idx, hseq, by simp⟩
  | D :: Ds, Γ, b, idx, hΓ, hDs, hseq, hbr => by
      obtain ⟨F, hF, g, hvg, hag, hseqg, hszg⟩ := hbr D List.mem_cons_self
      let b1 := b.pushTree g hvg hag
      let ig := b1.steps.length - 1
      have hig := b.pushTree_new g hvg hag
      have hidx := b.pushTree_old g hvg hag hseq
      let st := BDKSepLKStep.cut ig idx D ⟨Ds ++ Γ, []⟩
      have hv : st.isValid (b1.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [LKBuf.seqAt] at hig hidx
        simp only [st, ig, b1, BDKSepLKStep.isValid, hig, hidx, Bool.and_eq_true,
          listSubBool_eq_true_iff]
        refine ⟨⟨⟨?_, ?_⟩, fun _ h => h⟩, fun _ h => h⟩
        · rw [hseqg]; intro X hX; obtain rfl := List.mem_singleton.mp hX
          exact List.mem_append_right _ hF
        · rw [hseqg]; sub_lk
      have hp : st.sequent.allForm BDKLKForm.isDepth2 = true := by
        simp only [st, BDKSepLKStep.sequent, BDKSeq.allForm, List.all_append, List.all_nil,
          hΓ, Bool.and_true, List.all_eq_true]
        intro X hX; exact hDs X (List.mem_cons_of_mem _ hX)
      let b2 := b1.push st hv hp
      obtain ⟨b', idx', hseq', hsz'⟩ := lk2Buf_cutList Ds Γ b2 b1.steps.length hΓ
        (fun X hX => hDs X (List.mem_cons_of_mem _ hX)) (b1.push_new st hv hp)
        (fun X hX => hbr X (List.mem_cons_of_mem _ hX))
      refine ⟨b', idx', hseq', ?_⟩
      have hsz2 : b2.size = b.size + g.size + st.sequent.size BDKLKForm.size := by
        simp only [b2, b1, LKBuf.push_size, LKBuf.pushTree_size]
      simp only [st, BDKSepLKStep.sequent, BDKSeq.size, List.map_append, List.sum_append,
        List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_zero] at hsz2 hsz' ⊢
      have hmul : Ds.length * (B + (Ds.map BDKLKForm.size).sum + (Γ.map BDKLKForm.size).sum + 1) ≤
          Ds.length * (B + (D.size + (Ds.map BDKLKForm.size).sum) + (Γ.map BDKLKForm.size).sum + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (Ds.length + 1) * (B + (D.size + (Ds.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + 1) =
          Ds.length * (B + (D.size + (Ds.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + 1) +
          (B + (D.size + (Ds.map BDKLKForm.size).sum) + (Γ.map BDKLKForm.size).sum + 1) := by ring
      omega

private theorem treeLNDT_cutList {n : Nat} {B : Nat} :
    ∀ (Ds Γ : List (NDTForm n)) (t₂ : TreeLNDT n),
      t₂.isValid = true → t₂.allForm NDTForm.isNormalForm = true →
      Γ.all NDTForm.isNormalForm = true → (∀ D ∈ Ds, D.isNormalForm = true) →
      t₂.sequent = ⟨Ds ++ Γ, []⟩ →
      (∀ D ∈ Ds, ∃ F ∈ Γ, ∃ g : TreeLNDT n, g.isValid = true ∧
        g.allForm NDTForm.isNormalForm = true ∧ g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) →
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨Γ, []⟩ ∧
        t.size ≤ t₂.size + Ds.length * (B + (Ds.map NDTForm.size).sum +
          (Γ.map NDTForm.size).sum + 1)
  | [], _, t₂, hv, ha, _, _, hseq, _ => ⟨t₂, hv, ha, hseq, by simp⟩
  | D :: Ds, Γ, t₂, hv, ha, hΓ, hDs, hseq, hbr => by
      obtain ⟨F, hF, g, hvg, hag, hseqg, hszg⟩ := hbr D List.mem_cons_self
      let t₁ := TreeLNDT.cut g t₂ D ⟨Ds ++ Γ, []⟩
      have hv₁ : t₁.isValid = true := TreeLNDT.isValid_cut hvg hv
        (by rw [hseqg]; intro X hX; obtain rfl := List.mem_singleton.mp hX
            exact List.mem_append_right _ hF)
        (by rw [hseqg]; sub_lk) (by rw [hseq]; intro _ h; exact h) (by rw [hseq]; intro _ h; exact h)
      have ha₁ : t₁.allForm NDTForm.isNormalForm = true := by
        simp only [t₁, TreeLNDT.allForm, hag, ha, BDKSeq.allForm, List.all_append, List.all_nil,
          hΓ, Bool.true_and, Bool.and_true, List.all_eq_true]
        intro X hX; exact hDs X (List.mem_cons_of_mem _ hX)
      obtain ⟨t, hvt, hat, hseqt, hszt⟩ := treeLNDT_cutList Ds Γ t₁ hv₁ ha₁ hΓ
        (fun X hX => hDs X (List.mem_cons_of_mem _ hX)) rfl
        (fun X hX => hbr X (List.mem_cons_of_mem _ hX))
      refine ⟨t, hvt, hat, hseqt, ?_⟩
      simp only [t₁, TreeLNDT.size, BDKSeq.size, List.map_append, List.sum_append, List.map_nil,
        List.sum_nil, List.map_cons, List.sum_cons, List.length_cons, Nat.add_zero] at hszt ⊢
      have hmul : Ds.length * (B + (Ds.map NDTForm.size).sum + (Γ.map NDTForm.size).sum + 1) ≤
          Ds.length * (B + (D.size + (Ds.map NDTForm.size).sum) + (Γ.map NDTForm.size).sum + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (Ds.length + 1) * (B + (D.size + (Ds.map NDTForm.size).sum) +
            (Γ.map NDTForm.size).sum + 1) =
          Ds.length * (B + (D.size + (Ds.map NDTForm.size).sum) +
            (Γ.map NDTForm.size).sum + 1) +
          (B + (D.size + (Ds.map NDTForm.size).sum) + (Γ.map NDTForm.size).sum + 1) := by ring
      omega

private theorem lndtBuf_cutList {n : Nat} {B : Nat} :
    ∀ (Ds Γ : List (NDTForm n)) (b : LNDTBuf n NDTForm.isNormalForm) (idx : Nat),
      Γ.all NDTForm.isNormalForm = true → (∀ D ∈ Ds, D.isNormalForm = true) →
      b.seqAt idx = some ⟨Ds ++ Γ, []⟩ →
      (∀ D ∈ Ds, ∃ F ∈ Γ, ∃ g : TreeLNDT n, g.isValid = true ∧
        g.allForm NDTForm.isNormalForm = true ∧ g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) →
      ∃ (b' : LNDTBuf n NDTForm.isNormalForm) (idx' : Nat),
        b'.seqAt idx' = some ⟨Γ, []⟩ ∧
        b'.size ≤ b.size + Ds.length * (B + (Ds.map NDTForm.size).sum +
          (Γ.map NDTForm.size).sum + 1)
  | [], _, b, idx, _, _, hseq, _ => ⟨b, idx, hseq, by simp⟩
  | D :: Ds, Γ, b, idx, hΓ, hDs, hseq, hbr => by
      obtain ⟨F, hF, g, hvg, hag, hseqg, hszg⟩ := hbr D List.mem_cons_self
      let b1 := b.pushTree g hvg hag
      let ig := b1.steps.length - 1
      have hig := b.pushTree_new g hvg hag
      have hidx := b.pushTree_old g hvg hag hseq
      let st := LNDTStep.cut ig idx D ⟨Ds ++ Γ, []⟩
      have hv : st.isValid (b1.steps.map LNDTStep.sequent) = true := by
        dsimp only [LNDTBuf.seqAt] at hig hidx
        simp only [st, ig, b1, LNDTStep.isValid, hig, hidx, Bool.and_eq_true,
          listSubBool_eq_true_iff]
        refine ⟨⟨⟨?_, ?_⟩, fun _ h => h⟩, fun _ h => h⟩
        · rw [hseqg]; intro X hX; obtain rfl := List.mem_singleton.mp hX
          exact List.mem_append_right _ hF
        · rw [hseqg]; sub_lk
      have hp : st.sequent.allForm NDTForm.isNormalForm = true := by
        simp only [st, LNDTStep.sequent, BDKSeq.allForm, List.all_append, List.all_nil,
          hΓ, Bool.and_true, List.all_eq_true]
        intro X hX; exact hDs X (List.mem_cons_of_mem _ hX)
      let b2 := b1.push st hv hp
      obtain ⟨b', idx', hseq', hsz'⟩ := lndtBuf_cutList Ds Γ b2 b1.steps.length hΓ
        (fun X hX => hDs X (List.mem_cons_of_mem _ hX)) (b1.push_new st hv hp)
        (fun X hX => hbr X (List.mem_cons_of_mem _ hX))
      refine ⟨b', idx', hseq', ?_⟩
      have hsz2 : b2.size = b.size + g.size + st.sequent.size NDTForm.size := by
        simp only [b2, b1, LNDTBuf.push_size, LNDTBuf.pushTree_size]
      simp only [st, LNDTStep.sequent, BDKSeq.size, List.map_append, List.sum_append,
        List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_zero] at hsz2 hsz' ⊢
      have hmul : Ds.length * (B + (Ds.map NDTForm.size).sum + (Γ.map NDTForm.size).sum + 1) ≤
          Ds.length * (B + (D.size + (Ds.map NDTForm.size).sum) + (Γ.map NDTForm.size).sum + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (Ds.length + 1) * (B + (D.size + (Ds.map NDTForm.size).sum) +
            (Γ.map NDTForm.size).sum + 1) =
          Ds.length * (B + (D.size + (Ds.map NDTForm.size).sum) +
            (Γ.map NDTForm.size).sum + 1) +
          (B + (D.size + (Ds.map NDTForm.size).sum) + (Γ.map NDTForm.size).sum + 1) := by ring
      omega

private theorem cnf_length_le_cnfSize {n : Nat} : ∀ cnf : CNF n, cnf.length ≤ cnfSize cnf
  | [] => Nat.zero_le _
  | c :: cs => by
      have ih := cnf_length_le_cnfSize cs
      simp only [List.length_cons, cnfSize]; omega

private theorem seq2LKToNDT_cnfLKSeq {n : Nat} (cnf : CNF n) :
    seq2LKToNDT (cnfLKSeq cnf) = ⟨cnf.map (fun c => dnfToNDT (clauseToBDKLK c)), []⟩ := by
  have hall : (cnf.map clauseToBDKLK).filter BDKLKForm.isDNF = cnf.map clauseToBDKLK :=
    List.filter_eq_self.mpr (fun F hF => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact isDNF_of_isClause _ (isClause_clauseToBDKLK c))
  have hnone : (cnf.map clauseToBDKLK).filter (fun A => !A.isDNF) = [] :=
    List.filter_eq_nil_iff.mpr (fun F hF => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF
      simp [isDNF_of_isClause _ (isClause_clauseToBDKLK c)])
  simp [seq2LKToNDT, cnfLKSeq, hall, hnone, List.map_map, Function.comp_def]

private theorem cnf_lk2_bridge_gadget {n : Nat} (cnf : CNF n) :
    ∀ D ∈ (seqNDTToDNF (cnfNDTSeq cnf)).ant,
      ∃ G ∈ cnf.map clauseToBDKLK, ∃ g : TreeBDKLK n,
        g.isValid = true ∧ g.allForm BDKLKForm.isDepth2 = true ∧
        g.sequent = ⟨[G], [D]⟩ ∧ g.size ≤ 10000 * (cnfSize cnf + 1) ^ 5 := by
  intro D hD
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
  obtain ⟨D0, hD0, rfl⟩ := List.mem_map.mp hA
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hD0
  obtain ⟨g, hvg, hag, hseqg, hszg⟩ := tree2LK_clause_to_dtDisj c
  have hclen : c.length + 1 ≤ cnfSize cnf + 1 := by have := length_lt_cnfSize hc; omega
  have hpow := Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hclen 5)
  exact ⟨clauseToBDKLK c, List.mem_map_of_mem hc, g, hvg, hag,
    by rw [hseqg, ndtNFToDNF_toNDT], by omega⟩

private theorem cnf_lk2_bridge_arith {n : Nat} (cnf : CNF n) {S : Nat}
    (hS : cnfSize cnf + 2 ≤ S) :
    let Ds := (seqNDTToDNF (cnfNDTSeq cnf)).ant
    let Γ := cnf.map clauseToBDKLK
    Ds.length * (10000 * (cnfSize cnf + 1) ^ 5 + (Ds.map BDKLKForm.size).sum +
      (Γ.map BDKLKForm.size).sum + 1) +
    ((Ds.map BDKLKForm.size).sum + (Γ.map BDKLKForm.size).sum + 1) +
    (cnfLKSeq cnf).size BDKLKForm.size ≤ 15000 * S ^ 30 := by
  intro Ds Γ
  have hSpos : 2 ≤ S := by omega
  have hDs_len : Ds.length ≤ S := by
    have := cnf_length_le_cnfSize cnf
    simp only [Ds, seqNDTToDNF, cnfNDTSeq, dtSeqToNDT, cnfDTSeq, List.length_map]; omega
  have hDs_sum : (Ds.map BDKLKForm.size).sum ≤ 36 * S ^ 2 := by
    have h1 := seqNDTToDNF_size_le (cnfNDTSeq cnf)
    have h2 : (cnfNDTSeq cnf).size NDTForm.size ≤ 3 * S := by
      have := cnfDTSeq_size_le cnf; rw [cnfNDTSeq, dtSeqToNDT_size]; omega
    have h3 : (seqNDTToDNF (cnfNDTSeq cnf)).size BDKLKForm.size ≤ 36 * S ^ 2 := by
      have := Nat.pow_le_pow_left h2 2; nlinarith
    simp only [Ds, BDKSeq.size] at h3 ⊢; omega
  have hΓ_sum : (Γ.map BDKLKForm.size).sum ≤ 3 * S := by
    have := cnfLKSeq_size_le cnf; simp only [Γ, cnfLKSeq, BDKSeq.size] at this ⊢; omega
  have hcsz : (cnfLKSeq cnf).size BDKLKForm.size ≤ 3 * S := by have := cnfLKSeq_size_le cnf; omega
  have hS5 : (cnfSize cnf + 1) ^ 5 ≤ S ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hS25 : S ^ 2 ≤ S ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hS15 : S ≤ S ^ 5 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ S by omega) (by decide : 1 ≤ 5)
  have hmul : Ds.length * (10000 * (cnfSize cnf + 1) ^ 5 + (Ds.map BDKLKForm.size).sum +
      (Γ.map BDKLKForm.size).sum + 1) ≤ S * (10040 * S ^ 5) := Nat.mul_le_mul hDs_len (by omega)
  have hS6 : S * (10040 * S ^ 5) = 10040 * S ^ 6 := by ring
  have h630 : S ^ 6 ≤ S ^ 30 := Nat.pow_le_pow_right (by omega) (by decide)
  have h530 : S ^ 5 ≤ S ^ 30 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

private theorem cnf_lndt_bridge_gadget {n : Nat} (cnf : CNF n) :
    ∀ D ∈ cnf.map (fun c => dnfToNDT (clauseToBDKLK c)),
      ∃ G ∈ (cnfNDTSeq cnf).ant, ∃ g : TreeLNDT n,
        g.isValid = true ∧ g.allForm NDTForm.isNormalForm = true ∧
        g.sequent = ⟨[G], [D]⟩ ∧ g.size ≤ 20 * (cnfSize cnf + 1) ^ 2 := by
  intro D hD
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hD
  obtain ⟨g, hvg, hag, hseqg, hszg⟩ := treeLNDT_dtDisj_to_clause c
  have hclen : c.length + 1 ≤ cnfSize cnf + 1 := by have := length_lt_cnfSize hc; omega
  have hsq := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hclen 2)
  exact ⟨(dtDisj c).toNDT, List.mem_map_of_mem (List.mem_map_of_mem hc), g, hvg, hag, hseqg, by omega⟩

private theorem cnf_lndt_bridge_arith {n : Nat} (cnf : CNF n) {S : Nat}
    (hS : cnfSize cnf + 2 ≤ S) :
    let Ds := cnf.map (fun c => dnfToNDT (clauseToBDKLK c))
    let Γ := (cnfNDTSeq cnf).ant
    Ds.length * (20 * (cnfSize cnf + 1) ^ 2 + (Ds.map NDTForm.size).sum +
      (Γ.map NDTForm.size).sum + 1) +
    ((Ds.map NDTForm.size).sum + (Γ.map NDTForm.size).sum + 1) +
    (cnfNDTSeq cnf).size NDTForm.size ≤ 90 * S ^ 3 := by
  intro Ds Γ
  have hSpos : 2 ≤ S := by omega
  have hDs_len : Ds.length ≤ S := by have := cnf_length_le_cnfSize cnf; simp [Ds]; omega
  have hDs_sum : (Ds.map NDTForm.size).sum ≤ 9 * S := by
    have h1 := seq2LKToNDT_size_le (cnfLKSeq cnf); rw [seq2LKToNDT_cnfLKSeq] at h1
    have h2 := cnfLKSeq_size_le cnf
    simp only [Ds, BDKSeq.size, List.map_nil, List.sum_nil, Nat.add_zero] at h1 ⊢
    simp only [BDKSeq.size] at h2; omega
  have hΓ_sum : (Γ.map NDTForm.size).sum ≤ 3 * S := by
    have h1 := cnfDTSeq_size_le cnf
    have h2 : (cnfNDTSeq cnf).size NDTForm.size = (cnfDTSeq cnf).size DTForm.size := dtSeqToNDT_size _
    simp only [Γ, BDKSeq.size] at h2 ⊢; simp only [BDKSeq.size] at h1; omega
  have hcsz : (cnfNDTSeq cnf).size NDTForm.size ≤ 3 * S := by
    have := cnfDTSeq_size_le cnf; rw [cnfNDTSeq, dtSeqToNDT_size]; omega
  have hS2 : (cnfSize cnf + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmul : Ds.length * (20 * (cnfSize cnf + 1) ^ 2 + (Ds.map NDTForm.size).sum +
      (Γ.map NDTForm.size).sum + 1) ≤ S * (33 * S ^ 2) := Nat.mul_le_mul hDs_len (by nlinarith)
  nlinarith

/-- **Theorem 4.9(a) (`CNFProofSystem` form, Buss–Das–Knop 2020): `LNDT ≤_p 2-LK`.** -/
theorem lk2_p_simulates_lndt : PSimulates lk2CNFSystem lndtCNFSystem := by
  refine ⟨410 * 2000 ^ 5 + 15000, 30, fun {n cnf} π => ?_⟩
  obtain ⟨pNF, hNF, hszNF⟩ := dagLNDT_to_NF π (dtSeqToNDT_isNormalForm (cnfDTSeq cnf))
  obtain ⟨p2, hsz2⟩ := dagLNDT_nf_to_dag2LK pNF hNF
  let b0 : LKBuf n BDKLKForm.isDepth2 :=
    { steps := p2.proof.steps, valid := p2.proof.valid, allP := p2.allP }
  have hlast0 : b0.seqAt (b0.steps.length - 1) = some (seqNDTToDNF (cnfNDTSeq cnf)) := by
    have hpos := List.length_pos_of_ne_nil p2.proof.nonempty
    dsimp only [LKBuf.seqAt, b0]
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
      ← List.getLast_eq_getElem p2.proof.nonempty, p2.proof.last_eq]
  let Ds := (seqNDTToDNF (cnfNDTSeq cnf)).ant; let Γ := cnf.map clauseToBDKLK
  have hΓd2 : Γ.all BDKLKForm.isDepth2 = true := by
    simpa [cnfLKSeq, BDKSeq.allForm, Γ] using cnfLKSeq_isDepth2 cnf
  have hDsd2 : ∀ D ∈ Ds, D.isDepth2 = true := by
    intro D hD; obtain ⟨A, _, rfl⟩ := List.mem_map.mp hD; exact ndtNFToDNF_isDepth2 A
  have hweakv : (BDKSepLKStep.struct (b0.steps.length - 1) ⟨Ds ++ Γ, []⟩).isValid
      (b0.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at hlast0
    simp only [BDKSepLKStep.isValid, hlast0, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun D hD => List.mem_append_left _ hD, by simp [seqNDTToDNF, cnfNDTSeq, dtSeqToNDT, cnfDTSeq]⟩
  have hweakp : (BDKSeq.mk (Ds ++ Γ) []).allForm BDKLKForm.isDepth2 = true := by
    simp only [BDKSeq.allForm, List.all_append, List.all_nil, hΓd2, Bool.and_true, List.all_eq_true]
    exact hDsd2
  let b1 := b0.push (.struct (b0.steps.length - 1) ⟨Ds ++ Γ, []⟩) hweakv hweakp
  obtain ⟨b2, idx2, hseq2, hsz2'⟩ :=
    lk2Buf_cutList (B := 10000 * (cnfSize cnf + 1) ^ 5) Ds Γ b1 b0.steps.length hΓd2 hDsd2
      (b0.push_new _ hweakv hweakp) (cnf_lk2_bridge_gadget cnf)
  have hfinv : (BDKSepLKStep.struct idx2 (cnfLKSeq cnf)).isValid
      (b2.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at hseq2
    simp only [BDKSepLKStep.isValid, hseq2, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun _ h => h, fun _ h => h⟩
  let b3 := b2.push (.struct idx2 (cnfLKSeq cnf)) hfinv (cnfLKSeq_isDepth2 cnf)
  refine ⟨⟨{ steps := b3.steps, valid := b3.valid, nonempty := by simp [b3, LKBuf.push],
             last_eq := by simp [b3, LKBuf.push, BDKSepLKStep.sequent] }, b3.allP⟩, ?_⟩
  dsimp only [lk2CNFSystem, lndtCNFSystem]
  set S := π.size + cnfSize cnf + n + 2
  have hp2_le : b0.size ≤ 410 * 2000 ^ 5 * S ^ 30 := by
    have h1 : pNF.size ≤ 2000 * S ^ 6 :=
      Nat.le_trans hszNF (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left (by omega) 6))
    calc p2.proof.size ≤ 410 * pNF.size ^ 5 := hsz2
      _ ≤ 410 * (2000 * S ^ 6) ^ 5 := Nat.mul_le_mul_left 410 (Nat.pow_le_pow_left h1 5)
      _ = 410 * 2000 ^ 5 * S ^ 30 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  have hb1 : b1.size = b0.size + ((Ds.map BDKLKForm.size).sum + (Γ.map BDKLKForm.size).sum + 1) := by
    have := b0.push_size (.struct (b0.steps.length - 1) ⟨Ds ++ Γ, []⟩) hweakv hweakp
    simpa [b1, BDKSepLKStep.sequent, BDKSeq.size] using this
  have hb3 : b3.size = b2.size + (cnfLKSeq cnf).size BDKLKForm.size := b2.push_size _ hfinv _
  have hbr := cnf_lk2_bridge_arith cnf (S := S) (by omega)
  have hdist : (410 * 2000 ^ 5 + 15000) * S ^ 30 = 410 * 2000 ^ 5 * S ^ 30 + 15000 * S ^ 30 := by
    rw [Nat.add_mul]
  change b3.size ≤ (410 * 2000 ^ 5 + 15000) * S ^ 30; dsimp only [Ds, Γ] at hbr hb1 hsz2'; omega

/-- **Theorem 4.9(b) (`CNFProofSystem` form, Buss–Das–Knop 2020): `Tree-LNDT ≤_p Tree-2-LK`.** -/
theorem treeLK2_p_simulates_treeLNDT : PSimulates treeLK2CNFSystem treeLNDTCNFSystem := by
  refine ⟨400 * 1600 ^ 5 + 15000, 30, fun {n cnf} π => ?_⟩
  obtain ⟨uNF, hvuNF, hauNF, hsequNF, hszuNF⟩ :=
    treeLNDT_to_NF π.tree π.valid (by rw [π.sequent_eq]; exact dtSeqToNDT_isNormalForm _)
  obtain ⟨u2, hvu2, hau2, hsequ2, hszu2⟩ := treeLNDT_nf_to_tree2LK uNF hvuNF hauNF
  let Ds := (seqNDTToDNF (cnfNDTSeq cnf)).ant; let Γ := cnf.map clauseToBDKLK
  have hΓd2 : Γ.all BDKLKForm.isDepth2 = true := by
    simpa [cnfLKSeq, BDKSeq.allForm, Γ] using cnfLKSeq_isDepth2 cnf
  have hDsd2 : ∀ D ∈ Ds, D.isDepth2 = true := by
    intro D hD; obtain ⟨A, _, rfl⟩ := List.mem_map.mp hD; exact ndtNFToDNF_isDepth2 A
  let u3 := TreeBDKLK.struct u2 ⟨Ds ++ Γ, []⟩
  have hvu3 : u3.isValid = true := TreeBDKLK.isValid_struct hvu2
    (by rw [hsequ2, hsequNF, π.sequent_eq]; intro D hD; exact List.mem_append_left _ hD)
    (by rw [hsequ2, hsequNF, π.sequent_eq]; simp [seqNDTToDNF, cnfNDTSeq, dtSeqToNDT, cnfDTSeq])
  have hau3 : u3.allForm BDKLKForm.isDepth2 = true := by
    simp only [u3, TreeBDKLK.allForm, hau2, BDKSeq.allForm, List.all_append, List.all_nil, hΓd2,
      Bool.true_and, Bool.and_true, List.all_eq_true]
    exact hDsd2
  obtain ⟨u4, hvu4, hau4, hsequ4, hszu4⟩ :=
    tree2LK_cutList (B := 10000 * (cnfSize cnf + 1) ^ 5) Ds Γ u3 hvu3 hau3 hΓd2 hDsd2 rfl
      (cnf_lk2_bridge_gadget cnf)
  refine ⟨⟨u4, hvu4, hau4, hsequ4⟩, ?_⟩
  dsimp only [treeLK2CNFSystem, treeLNDTCNFSystem]
  set S := π.tree.size + cnfSize cnf + n + 2
  have hu2_le : u2.size ≤ 400 * 1600 ^ 5 * S ^ 30 := by
    have h1 : uNF.size ≤ 1600 * S ^ 6 :=
      Nat.le_trans hszuNF (Nat.mul_le_mul_left 1600 (Nat.pow_le_pow_left (by omega) 6))
    calc u2.size ≤ 400 * uNF.size ^ 5 := hszu2
      _ ≤ 400 * (1600 * S ^ 6) ^ 5 := Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left h1 5)
      _ = 400 * 1600 ^ 5 * S ^ 30 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  have hbr := cnf_lk2_bridge_arith cnf (S := S) (by omega)
  have hdist : (400 * 1600 ^ 5 + 15000) * S ^ 30 = 400 * 1600 ^ 5 * S ^ 30 + 15000 * S ^ 30 := by
    rw [Nat.add_mul]
  simp only [u3, TreeBDKLK.size, BDKSeq.size, List.map_append, List.sum_append, List.map_nil,
    List.sum_nil, Nat.add_zero] at hszu4
  dsimp only [Ds, Γ] at hbr hszu4; omega

/-- **Theorem 4.9(c) (`CNFProofSystem` form, Buss–Das–Knop 2020): `2-LK ≤_p LNDT`.** -/
theorem lndt_p_simulates_lk2 : PSimulates lndtCNFSystem lk2CNFSystem := by
  refine ⟨700, 3, fun {n cnf} π => ?_⟩
  obtain ⟨p1, hp1nf, hsz1⟩ := dag2LK_to_dagLNDT π
  let b0 : LNDTBuf n NDTForm.isNormalForm :=
    { steps := p1.steps, valid := p1.valid, allP := hp1nf }
  have hlast0 : b0.seqAt (b0.steps.length - 1) = some (seq2LKToNDT (cnfLKSeq cnf)) := by
    have hpos := List.length_pos_of_ne_nil p1.nonempty
    dsimp only [LNDTBuf.seqAt, b0]
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
      ← List.getLast_eq_getElem p1.nonempty, p1.last_eq]
  let Ds := cnf.map (fun c => dnfToNDT (clauseToBDKLK c)); let Γ := (cnfNDTSeq cnf).ant
  have hΓnf : Γ.all NDTForm.isNormalForm = true := by
    have := dtSeqToNDT_isNormalForm (cnfDTSeq cnf)
    simpa [cnfNDTSeq, dtSeqToNDT, cnfDTSeq, BDKSeq.allForm, Γ] using this
  have hDsnf : ∀ D ∈ Ds, D.isNormalForm = true := by
    intro D hD; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hD; exact dnfToNDT_isNormalForm _
  have hweakv : (LNDTStep.struct (b0.steps.length - 1) ⟨Ds ++ Γ, []⟩).isValid
      (b0.steps.map LNDTStep.sequent) = true := by
    dsimp only [LNDTBuf.seqAt] at hlast0; rw [seq2LKToNDT_cnfLKSeq] at hlast0
    simp only [LNDTStep.isValid, hlast0, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun D hD => List.mem_append_left _ hD, fun _ h => by cases h⟩
  have hweakp : (BDKSeq.mk (Ds ++ Γ) []).allForm NDTForm.isNormalForm = true := by
    simp only [BDKSeq.allForm, List.all_append, List.all_nil, hΓnf, Bool.and_true, List.all_eq_true]
    exact hDsnf
  let b1 := b0.push (.struct (b0.steps.length - 1) ⟨Ds ++ Γ, []⟩) hweakv hweakp
  obtain ⟨b2, idx2, hseq2, hsz2⟩ :=
    lndtBuf_cutList (B := 20 * (cnfSize cnf + 1) ^ 2) Ds Γ b1 b0.steps.length hΓnf hDsnf
      (b0.push_new _ hweakv hweakp) (cnf_lndt_bridge_gadget cnf)
  have hfinv : (LNDTStep.struct idx2 (cnfNDTSeq cnf)).isValid
      (b2.steps.map LNDTStep.sequent) = true := by
    dsimp only [LNDTBuf.seqAt] at hseq2
    simp only [LNDTStep.isValid, hseq2, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun _ h => h, fun _ h => h⟩
  let b3 := b2.push (.struct idx2 (cnfNDTSeq cnf)) hfinv (dtSeqToNDT_isNormalForm _)
  refine ⟨{ steps := b3.steps, valid := b3.valid, nonempty := by simp [b3, LNDTBuf.push],
            last_eq := by simp [b3, LNDTBuf.push, LNDTStep.sequent] }, ?_⟩
  dsimp only [lndtCNFSystem, lk2CNFSystem]
  set S := π.proof.size + cnfSize cnf + n + 2
  have hp1_le : b0.size ≤ 610 * S ^ 3 :=
    Nat.le_trans hsz1 (Nat.mul_le_mul_left 610 (Nat.pow_le_pow_left (by omega) 3))
  have hb1 : b1.size = b0.size + ((Ds.map NDTForm.size).sum + (Γ.map NDTForm.size).sum + 1) := by
    have := b0.push_size (.struct (b0.steps.length - 1) ⟨Ds ++ Γ, []⟩) hweakv hweakp
    simpa [b1, LNDTStep.sequent, BDKSeq.size] using this
  have hb3 : b3.size = b2.size + (cnfNDTSeq cnf).size NDTForm.size := b2.push_size _ hfinv _
  have hbr := cnf_lndt_bridge_arith cnf (S := S) (by omega)
  change b3.size ≤ 700 * S ^ 3; dsimp only [Ds, Γ] at hbr hb1 hsz2; omega

/-- **Theorem 4.9(d) (`CNFProofSystem` form, Buss–Das–Knop 2020): `Tree-2-LK ≤_p Tree-LNDT`.** -/
theorem treeLNDT_p_simulates_treeLK2 : PSimulates treeLNDTCNFSystem treeLK2CNFSystem := by
  refine ⟨700, 3, fun {n cnf} π => ?_⟩
  obtain ⟨u1, hvu1, hau1, hsequ1, hszu1⟩ := tree2LK_to_treeLNDT π.tree π.valid π.allP
  let Ds := cnf.map (fun c => dnfToNDT (clauseToBDKLK c)); let Γ := (cnfNDTSeq cnf).ant
  have hΓnf : Γ.all NDTForm.isNormalForm = true := by
    have := dtSeqToNDT_isNormalForm (cnfDTSeq cnf)
    simpa [cnfNDTSeq, dtSeqToNDT, cnfDTSeq, BDKSeq.allForm, Γ] using this
  have hDsnf : ∀ D ∈ Ds, D.isNormalForm = true := by
    intro D hD; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hD; exact dnfToNDT_isNormalForm _
  let u2 := TreeLNDT.struct u1 ⟨Ds ++ Γ, []⟩
  have hvu2 : u2.isValid = true := TreeLNDT.isValid_struct hvu1
    (by rw [hsequ1, π.sequent_eq, seq2LKToNDT_cnfLKSeq]; intro D hD; exact List.mem_append_left _ hD)
    (by rw [hsequ1, π.sequent_eq, seq2LKToNDT_cnfLKSeq]; intro _ h; cases h)
  have hau2 : u2.allForm NDTForm.isNormalForm = true := by
    simp only [u2, TreeLNDT.allForm, hau1, BDKSeq.allForm, List.all_append, List.all_nil, hΓnf,
      Bool.true_and, Bool.and_true, List.all_eq_true]
    exact hDsnf
  obtain ⟨u3, hvu3, hau3, hsequ3, hszu3⟩ :=
    treeLNDT_cutList (B := 20 * (cnfSize cnf + 1) ^ 2) Ds Γ u2 hvu2 hau2 hΓnf hDsnf rfl
      (cnf_lndt_bridge_gadget cnf)
  refine ⟨⟨u3, hvu3, hsequ3⟩, ?_⟩
  dsimp only [treeLNDTCNFSystem, treeLK2CNFSystem]
  set S := π.tree.size + cnfSize cnf + n + 2
  have hu1_le : u1.size ≤ 600 * S ^ 3 :=
    Nat.le_trans hszu1 (Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left (by omega) 3))
  have hbr := cnf_lndt_bridge_arith cnf (S := S) (by omega)
  simp only [u2, TreeLNDT.size, BDKSeq.size, List.map_append, List.sum_append, List.map_nil,
    List.sum_nil, Nat.add_zero] at hszu3
  dsimp only [Ds, Γ] at hbr hszu3; omega

end PNP.BDK20Depth2LKSimTheorem
