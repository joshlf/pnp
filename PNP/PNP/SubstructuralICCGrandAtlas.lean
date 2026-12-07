/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.DualLightAffineFPEquiv
import PNP.DualLightAffineNormalization
import PNP.DualLightAffineUnstratSep
import PNP.LightLinearLogicFPEquiv
import PNP.SoftLinearLogicFPEquiv
import PNP.BoundedLinearLogicFPEquiv
import PNP.ElementaryLinearLogicEquiv
import PNP.HofmannLFPLCharacterization
import PNP.BellantoniCookFPCharacterization

/-!
# Substructural Implicit Computational Complexity Grand Atlas

This module synthesizes all polynomial-time and elementary-time characterizations across the
substructural, linear, ramified, and bounded-arithmetic ICC lineages formalized in the repository:

1. **Concrete `ELL2 \ FP` Separation (`Section 1`):**
   Constructs an explicit 15-state 3-symbol `BinaryMachine.Program` (`doubleTapeProg`) computing
   `fun w => List.replicate (2 ^ w.length) true` within `iterExp 2 (|w| + 4)` transitions, proving
   `bmElementaryFn_expReplicate` and `not_bmPolyTimeFn_expReplicate` via physical right-tape growth
   bounds (`2 ^ n` vs any polynomial `1 + n + c * (n + 1) ^ d`).
2. **Five-Way & Six-Way `FP` Equivalence and Grand ICC Atlas (`Section 2`):**
   - `five_way_linear_logic_fp_equiv`: equivalence of `DLAL`, Girard `LLL2`, Lafont `SLL2`,
     Girard–Scedrov–Scott `BLL2`, and Hofmann `LFPL₁` with `BMPolyTimeFn`.
   - `six_way_icc_fp_equiv`: extends the equivalence to Bellantoni–Cook safe recursion `BC`
     (alongside Leivant ramified recurrence and `PV1` from upstream modules).
   - `dlal_strictly_below_ell2`: `InDLALComputable F → ELLComputable F` together with explicit
     separation `∃ F, ELLComputable F ∧ ¬ InDLALComputable F`.
   - `substructural_icc_grand_atlas`: unified master synthesis across `DLAL`, `LLL2`, `SLL2`,
     `BLL2`, `ELL2`, `LFPL`, `BC`, and `PV1`/`S¹₂`.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

open PNP.BinaryMachine
open PNP.ClockedSearch
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Concrete `ELL2` vs `FP` Separation via `doubleTapeProg` -/

/-- Explicit 15-state `BinaryMachine` transducer computing `w ↦ List.replicate (2 ^ |w|) true`
in elementary time `iterExp 2 (|w| + 4)`. -/
def doubleTapeProg : BinaryMachine.Program :=
  [ [(1, 2), (0, 2), (0, 4)]
  , [(2, 5), (2, 5), (2, 5)]
  , [(3, 1), (3, 1), (3, 1)]
  , [(4, 1), (4, 1), (4, 1)]
  , [(10, 2), (5, 1), (10, 2)]
  , [(6, 2), (5, 1), (5, 1)]
  , [(7, 3), (7, 3), (7, 3)]
  , [(8, 2), (8, 2), (8, 2)]
  , [(9, 2), (8, 2), (8, 2)]
  , [(14, 1), (9, 2), (12, 4)]
  , [(11, 2), (11, 2), (11, 2)]
  , [(0, 0), (0, 0), (0, 0)]
  , [(13, 4), (12, 2), (12, 2)]
  , [(9, 2), (13, 1), (13, 1)]
  , [(2, 2), (14, 5), (14, 1)]
  ]

/-- Transitivity of `ClockedSearch.Executes`. -/
theorem executes_trans {C : Type} {st : ClockedSearch.Step C} {a b c : C} {t₁ t₂ : Nat}
    (h₁ : Executes st a t₁ b) (h₂ : Executes st b t₂ c) :
    Executes st a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ =>
      simpa using h₂
  | @next x y z m hs _ ih =>
      simpa [Nat.succ_add] using Executes.next hs (ih h₂)

/-- Phase 0 of `doubleTapeProg` scans right across `xs`, overwriting every bit with `some false`
and stopping on the trailing blank. -/
theorem doubleTapeProg_q0 (xs : Word) (pref : List BinaryMachine.Symbol) :
    ∃ t ≤ 2 * xs.length,
      Executes (BinaryMachine.step doubleTapeProg)
        (0, pref, (xs.map some).head?.getD none, (xs.map some).tail) t
        (0, List.replicate xs.length (some false) ++ pref, none, []) := by
  induction xs generalizing pref with
  | nil => exact ⟨0, by simp, .refl _⟩
  | cons b bs ih =>
      cases b with
      | false =>
          have hs : BinaryMachine.step doubleTapeProg
              (0, pref, some false, bs.map some) =
              some (0, some false :: pref, (bs.map some).head?.getD none, (bs.map some).tail) := by
            cases bs <;> rfl
          obtain ⟨t, ht, hex⟩ := ih (some false :: pref)
          refine ⟨t + 1, by simp; omega, .next hs ?_⟩
          simpa [List.replicate_succ', List.append_assoc] using hex
      | true =>
          have hs1 : BinaryMachine.step doubleTapeProg (0, pref, some true, bs.map some) =
              some (0, pref, some false, bs.map some) := rfl
          have hs2 : BinaryMachine.step doubleTapeProg
              (0, pref, some false, bs.map some) =
              some (0, some false :: pref, (bs.map some).head?.getD none, (bs.map some).tail) := by
            cases bs <;> rfl
          obtain ⟨t, ht, hex⟩ := ih (some false :: pref)
          refine ⟨t + 2, by simp; omega, .next hs1 (.next hs2 ?_)⟩
          simpa [List.replicate_succ', List.append_assoc] using hex

/-- State 5 of `doubleTapeProg` scans left across `a` `some false` cells onto the leftmost blank,
moving them onto `R`. -/
theorem doubleTapeProg_q5_scanLeft (a b padL : Nat) (R_tail : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step doubleTapeProg)
      (5, List.replicate a (some false) ++ List.replicate padL none, some false,
        List.replicate b (some false) ++ none :: R_tail) (a + 1)
      (5, List.replicate (padL - 1) none, none,
        List.replicate (a + 1 + b) (some false) ++ none :: R_tail) := by
  induction a generalizing b with
  | zero =>
      cases padL with
      | zero =>
          have hs : BinaryMachine.step doubleTapeProg
              (5, [], some false, List.replicate b (some false) ++ none :: R_tail) =
              some (5, [], none, some false :: (List.replicate b (some false) ++ none :: R_tail)) := rfl
          have hR : List.replicate (0 + 1 + b) (some false) ++ none :: R_tail =
              some false :: (List.replicate b (some false) ++ none :: R_tail) := by
            rw [Nat.zero_add, Nat.add_comm 1 b, List.replicate_succ, List.cons_append]
          rw [hR]
          exact .next hs (.refl _)
      | succ p =>
          have hs : BinaryMachine.step doubleTapeProg
              (5, none :: List.replicate p none, some false,
                List.replicate b (some false) ++ none :: R_tail) =
              some (5, List.replicate p none, none,
                some false :: (List.replicate b (some false) ++ none :: R_tail)) := rfl
          have hL : List.replicate (p + 1 - 1) (none : BinaryMachine.Symbol) = List.replicate p none := by
            simp
          have hR : List.replicate (0 + 1 + b) (some false) ++ none :: R_tail =
              some false :: (List.replicate b (some false) ++ none :: R_tail) := by
            rw [Nat.zero_add, Nat.add_comm 1 b, List.replicate_succ, List.cons_append]
          rw [hL, hR]
          exact .next hs (.refl _)
  | succ a ih =>
      have hs : BinaryMachine.step doubleTapeProg
          (5, some false :: (List.replicate a (some false) ++ List.replicate padL none), some false,
            List.replicate b (some false) ++ none :: R_tail) =
          some (5, List.replicate a (some false) ++ List.replicate padL none, some false,
            some false :: (List.replicate b (some false) ++ none :: R_tail)) := rfl
      have ih' := ih (b + 1)
      have hrep : List.replicate (b + 1) (some false) ++ none :: R_tail =
          some false :: (List.replicate b (some false) ++ none :: R_tail) := by
        simp [List.replicate_succ]
      rw [hrep] at ih'
      rw [List.replicate_succ, List.cons_append, show a + 1 + 1 + b = a + 1 + (b + 1) by omega]
      exact .next hs ih'

/-- Helper head symbol for `k` copies of `some false` followed by `h_end`. -/
private def headSym (k : Nat) (h_end : BinaryMachine.Symbol) : BinaryMachine.Symbol :=
  match k with
  | 0 => h_end
  | _ + 1 => some false

/-- Helper tail list for `k` copies of `some false` followed by `h_end :: R_tail`. -/
private def tailSyms (k : Nat) (h_end : BinaryMachine.Symbol)
    (R_tail : List BinaryMachine.Symbol) : List BinaryMachine.Symbol :=
  match k with
  | 0 => R_tail
  | k' + 1 => List.replicate k' (some false) ++ h_end :: R_tail

/-- State 8 of `doubleTapeProg` scans right across `a` `some false` cells back to the separator `none`. -/
theorem doubleTapeProg_q8_scanRight (a b : Nat) (pref R_tail : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step doubleTapeProg)
      (8, List.replicate b (some false) ++ pref, headSym a none, tailSyms a none R_tail) a
      (8, List.replicate (a + b) (some false) ++ pref, none, R_tail) := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add]
      exact .refl _
  | succ a ih =>
      have hs : BinaryMachine.step doubleTapeProg
          (8, List.replicate b (some false) ++ pref, some false,
            List.replicate a (some false) ++ none :: R_tail) =
          some (8, some false :: (List.replicate b (some false) ++ pref),
            headSym a none, tailSyms a none R_tail) := by
        cases a <;> rfl
      have ih' := ih (b + 1)
      have hrep : List.replicate (b + 1) (some false) ++ pref =
          some false :: (List.replicate b (some false) ++ pref) := by
        simp [List.replicate_succ]
      rw [hrep] at ih'
      rw [show a + 1 + b = a + (b + 1) by omega]
      exact .next hs ih'

/-- Generic right-walk in state 12 over any non-blank list `mid` ending on `none`. -/
theorem doubleTapeProg_q12_right (pref mid : List BinaryMachine.Symbol)
    (hnb : ∀ s ∈ mid, s = some false ∨ s = some true)
    (s0 : BinaryMachine.Symbol) (hs0 : s0 = some false ∨ s0 = some true) (padR : Nat) :
    Executes (BinaryMachine.step doubleTapeProg)
      (12, pref, s0, mid ++ List.replicate padR none) (mid.length + 1)
      (12, mid.reverse ++ s0 :: pref, none, List.replicate (padR - 1) none) := by
  induction mid generalizing pref s0 with
  | nil =>
      cases padR with
      | zero =>
          have hs : BinaryMachine.step doubleTapeProg (12, pref, s0, []) =
              some (12, s0 :: pref, none, []) := by
            rcases hs0 with rfl | rfl <;> rfl
          simpa using .next hs (.refl _)
      | succ p =>
          have hs : BinaryMachine.step doubleTapeProg (12, pref, s0, none :: List.replicate p none) =
              some (12, s0 :: pref, none, List.replicate p none) := by
            rcases hs0 with rfl | rfl <;> rfl
          simpa [List.replicate_succ] using .next hs (.refl _)
  | cons x mid ih =>
      have hx : x = some false ∨ x = some true := hnb x (by simp)
      have hs : BinaryMachine.step doubleTapeProg
          (12, pref, s0, x :: (mid ++ List.replicate padR none)) =
          some (12, s0 :: pref, x, mid ++ List.replicate padR none) := by
        rcases hs0 with rfl | rfl <;> rfl
      have ih' := ih (s0 :: pref) (fun s hs => hnb s (by simp [hs])) x hx
      simpa [List.reverse_cons, List.append_assoc] using .next hs ih'

/-- Generic left-walk in state 13 over any non-blank list `leftMid` stopping at `none :: L_rest`. -/
theorem doubleTapeProg_q13_left (leftMid L_rest : List BinaryMachine.Symbol)
    (hnb : ∀ s ∈ leftMid, s = some false ∨ s = some true)
    (s0 : BinaryMachine.Symbol) (hs0 : s0 = some false ∨ s0 = some true)
    (R_tail : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step doubleTapeProg)
      (13, leftMid ++ none :: L_rest, s0, R_tail) (leftMid.length + 1)
      (13, L_rest, none, leftMid.reverse ++ s0 :: R_tail) := by
  induction leftMid generalizing R_tail s0 with
  | nil =>
      have hs : BinaryMachine.step doubleTapeProg (13, none :: L_rest, s0, R_tail) =
          some (13, L_rest, none, s0 :: R_tail) := by
        rcases hs0 with rfl | rfl <;> rfl
      simpa using .next hs (.refl _)
  | cons x leftMid ih =>
      have hx : x = some false ∨ x = some true := hnb x (by simp)
      have hs : BinaryMachine.step doubleTapeProg
          (13, x :: (leftMid ++ none :: L_rest), s0, R_tail) =
          some (13, leftMid ++ none :: L_rest, x, s0 :: R_tail) := by
        rcases hs0 with rfl | rfl <;> rfl
      have ih' := ih (fun s hs => hnb s (by simp [hs])) x hx (s0 :: R_tail)
      simpa [List.reverse_cons, List.append_assoc] using .next hs ih'

/-- State 9 skips `k` `some false` symbols moving right. -/
theorem doubleTapeProg_q9_skipF (k : Nat) (pref : List BinaryMachine.Symbol)
    (h_end : BinaryMachine.Symbol) (R_tail : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step doubleTapeProg)
      (9, pref, headSym k h_end, tailSyms k h_end R_tail) k
      (9, List.replicate k (some false) ++ pref, h_end, R_tail) := by
  induction k generalizing pref with
  | zero => exact .refl _
  | succ k ih =>
      have hs : BinaryMachine.step doubleTapeProg
          (9, pref, some false, List.replicate k (some false) ++ h_end :: R_tail) =
          some (9, some false :: pref, headSym k h_end, tailSyms k h_end R_tail) := by
        cases k <;> rfl
      have ih' := ih (some false :: pref)
      rw [List.replicate_succ']
      simpa [List.append_assoc] using .next hs ih'

/-- State 9 skips `k + 1` `some false` symbols ending on `none` (even when `padR = 0`). -/
theorem doubleTapeProg_q9_skipF_blank (k : Nat) (pref : List BinaryMachine.Symbol) (padR : Nat) :
    Executes (BinaryMachine.step doubleTapeProg)
      (9, pref, some false, List.replicate k (some false) ++ List.replicate padR none) (k + 1)
      (9, List.replicate (k + 1) (some false) ++ pref, none, List.replicate (padR - 1) none) := by
  induction k generalizing pref with
  | zero =>
      cases padR with
      | zero =>
          have hs : BinaryMachine.step doubleTapeProg (9, pref, some false, []) =
              some (9, some false :: pref, none, []) := rfl
          simpa using .next hs (.refl _)
      | succ p =>
          have hs : BinaryMachine.step doubleTapeProg
              (9, pref, some false, none :: List.replicate p none) =
              some (9, some false :: pref, none, List.replicate p none) := rfl
          simpa [List.replicate_succ] using .next hs (.refl _)
  | succ k ih =>
      have hs : BinaryMachine.step doubleTapeProg
          (9, pref, some false,
            some false :: (List.replicate k (some false) ++ List.replicate padR none)) =
          some (9, some false :: pref, some false,
            List.replicate k (some false) ++ List.replicate padR none) := rfl
      have ih' := ih (some false :: pref)
      have hLgoal :
          List.replicate (k + 1) (some false) ++ some false :: pref =
          List.replicate (k + 1 + 1) (some false) ++ pref := by
        conv_rhs => rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [← hLgoal, List.replicate_succ, List.cons_append]
      exact .next hs ih'

/-- Head symbol of `[F]^i ++ [T]^j ++ [F]^i`. -/
private def headFT (i j : Nat) : BinaryMachine.Symbol :=
  match i with
  | 0 => match j with | 0 => none | _ + 1 => some true
  | _ + 1 => some false

/-- Tail cells of `[F]^i ++ [T]^j ++ [F]^i ++ [none]^padR`. -/
private def tailFT (i j padR : Nat) : List BinaryMachine.Symbol :=
  match i with
  | 0 => match j with
    | 0 => List.replicate padR none
    | j' + 1 => List.replicate j' (some true) ++ List.replicate padR none
  | i' + 1 =>
      List.replicate i' (some false) ++ List.replicate j (some true) ++
        List.replicate (i' + 1) (some false) ++ List.replicate padR none

/-- `headFT i j :: tailFT i j padR` equals `[F]^i ++ [T]^j ++ [F]^i ++ [none]^padR` when `1 ≤ i`. -/
private theorem headFT_cons_tailFT (i j padR : Nat) (hi : 1 ≤ i) :
    headFT i j :: tailFT i j padR =
      List.replicate i (some false) ++ List.replicate j (some true) ++
        List.replicate i (some false) ++ List.replicate padR none := by
  cases i with
  | zero => omega
  | succ i' => cases j <;> simp [headFT, tailFT, List.replicate_succ, List.append_assoc]

/-- One full doubling step in the inner loop `9 → 12 → 13 → 9`: marks the leftmost `some true`
as `some false` and appends one `some false` at the right end. -/
theorem doubleTapeProg_doubleStep (i j padR : Nat) (hj : 1 ≤ j) (L_sep : List BinaryMachine.Symbol) :
    ∃ t ≤ 3 * i + 2 * j + 4, ∃ padR' : Nat,
      Executes (BinaryMachine.step doubleTapeProg)
        (9, List.replicate i (some false) ++ none :: L_sep, some true,
          List.replicate (j - 1) (some true) ++ List.replicate i (some false) ++
            List.replicate padR none) t
        (9, none :: L_sep, headFT (i + 1) (j - 1), tailFT (i + 1) (j - 1) padR') := by
  let mid := List.replicate (j - 1) (some true) ++ List.replicate i (some false)
  have hR0 : List.replicate (j - 1) (some true) ++ List.replicate i (some false) ++
      List.replicate padR none = mid ++ List.replicate padR none := by
    simp [mid, List.append_assoc]
  have hs9 : BinaryMachine.step doubleTapeProg
      (9, List.replicate i (some false) ++ none :: L_sep, some true,
        mid ++ List.replicate padR none) =
      some (12, List.replicate i (some false) ++ none :: L_sep, some false,
        mid ++ List.replicate padR none) := rfl
  have hnb_mid : ∀ s ∈ mid, s = some false ∨ s = some true := by
    intro s hs
    simp only [mid, List.mem_append, List.mem_replicate] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hq12 := doubleTapeProg_q12_right (List.replicate i (some false) ++ none :: L_sep) mid
    hnb_mid (some false) (Or.inl rfl) padR
  have hs12_13 : BinaryMachine.step doubleTapeProg
      (12, mid.reverse ++ some false :: (List.replicate i (some false) ++ none :: L_sep),
        none, List.replicate (padR - 1) none) =
      some (13, mid.reverse ++ some false :: (List.replicate i (some false) ++ none :: L_sep),
        some false, List.replicate (padR - 1) none) := rfl
  let leftMid := mid.reverse ++ some false :: List.replicate i (some false)
  have hL13 : mid.reverse ++ some false :: (List.replicate i (some false) ++ none :: L_sep) =
      leftMid ++ none :: L_sep := by
    simp [leftMid, List.append_assoc]
  rw [hL13] at hq12 hs12_13
  have hnb_left : ∀ s ∈ leftMid, s = some false ∨ s = some true := by
    intro s hs
    simp only [leftMid, List.mem_append, List.mem_cons, List.mem_reverse, List.mem_replicate] at hs
    rcases hs with hs1 | rfl | ⟨_, rfl⟩
    · exact hnb_mid s hs1
    · exact Or.inl rfl
    · exact Or.inl rfl
  have hq13 := doubleTapeProg_q13_left leftMid L_sep hnb_left (some false) (Or.inl rfl)
    (List.replicate (padR - 1) none)
  have hlen_mid : mid.length = (j - 1) + i := by simp [mid]
  have hlen_left : leftMid.length = (j - 1) + 2 * i + 1 := by
    simp only [leftMid, List.length_append, List.length_reverse, List.length_cons,
      List.length_replicate, hlen_mid]
    omega
  have hrev_eq : leftMid.reverse ++ some false :: List.replicate (padR - 1) none =
      headFT (i + 1) (j - 1) :: tailFT (i + 1) (j - 1) (padR - 1) := by
    rw [headFT_cons_tailFT (i + 1) (j - 1) (padR - 1) (by omega)]
    simp only [leftMid, mid, List.reverse_append, List.reverse_cons,
      List.reverse_replicate, List.append_assoc, List.replicate_succ']
    rfl
  have hs13_9 : BinaryMachine.step doubleTapeProg
      (13, L_sep, none, leftMid.reverse ++ some false :: List.replicate (padR - 1) none) =
      some (9, none :: L_sep, headFT (i + 1) (j - 1), tailFT (i + 1) (j - 1) (padR - 1)) := by
    rw [hrev_eq]
    rfl
  rw [hR0]
  refine ⟨_, ?_, padR - 1, executes_trans (.next hs9 hq12)
    (executes_trans (.next hs12_13 hq13) (.next hs13_9 (.refl _)))⟩
  omega

/-- Inner loop of `doubleTapeProg`: turns `j` remaining `some true`s (after `i` `some false`s)
into `2 * (i + j)` `some false`s in `≤ j * (4 * (i + j) + 6) + 2 * (i + j) + 1` transitions. -/
theorem doubleTapeProg_doubleLoop (j : Nat) :
    ∀ (i padR : Nat) (L_sep : List BinaryMachine.Symbol),
      ∃ t ≤ j * (4 * (i + j) + 6) + 2 * (i + j) + 1, ∃ padR' : Nat,
        Executes (BinaryMachine.step doubleTapeProg)
          (9, none :: L_sep, headFT i j, tailFT i j padR) t
          (9, List.replicate (2 * (i + j)) (some false) ++ none :: L_sep, none,
            List.replicate padR' none) := by
  induction j with
  | zero =>
      intro i padR L_sep
      cases i with
      | zero => exact ⟨0, by omega, padR, .refl _⟩
      | succ i' =>
          have hskip := doubleTapeProg_q9_skipF_blank (2 * i' + 1) (none :: L_sep) padR
          have htail : tailFT (i' + 1) 0 padR =
              List.replicate (2 * i' + 1) (some false) ++ List.replicate padR none := by
            simp only [tailFT, List.replicate_zero, List.append_nil, List.append_assoc]
            rw [← List.append_assoc, ← List.replicate_add, show i' + (i' + 1) = 2 * i' + 1 by omega]
          have hL : List.replicate (2 * i' + 1 + 1) (some false) =
              List.replicate (2 * (i' + 1 + 0)) (some false) := rfl
          refine ⟨2 * i' + 1 + 1, by omega, padR - 1, ?_⟩
          rw [htail]
          simpa [headFT, hL] using hskip
  | succ j ih =>
      intro i padR L_sep
      have hskip := doubleTapeProg_q9_skipF i (none :: L_sep) (some true)
        (List.replicate j (some true) ++ List.replicate i (some false) ++ List.replicate padR none)
      have hhead : headFT i (j + 1) = headSym i (some true) := by
        cases i <;> rfl
      have htail : tailFT i (j + 1) padR = tailSyms i (some true)
          (List.replicate j (some true) ++ List.replicate i (some false) ++
            List.replicate padR none) := by
        cases i <;> simp [tailFT, tailSyms, List.replicate_succ, List.append_assoc]
      have hstep := doubleTapeProg_doubleStep i (j + 1) padR (by omega) L_sep
      rcases hstep with ⟨t1, ht1, padR1, h1⟩
      rcases ih (i + 1) padR1 L_sep with ⟨t2, ht2, padR2, h2⟩
      have hk_eq : 2 * (i + 1 + j) = 2 * (i + (j + 1)) := by omega
      rw [hk_eq] at h2
      refine ⟨i + t1 + t2, ?_, padR2, ?_⟩
      · have hbound : i + (3 * i + 2 * (j + 1) + 4) +
            (j * (4 * (i + 1 + j) + 6) + 2 * (i + 1 + j) + 1) ≤
            (j + 1) * (4 * (i + (j + 1)) + 6) + 2 * (i + (j + 1)) + 1 := by
          nlinarith
        exact le_trans (by omega) hbound
      · rw [hhead, htail, Nat.add_assoc]
        exact executes_trans hskip (executes_trans h1 h2)

/-- State 14 restores `k + 1` `some false` cells back to `some true` walking left until `none :: L_sep`. -/
theorem doubleTapeProg_q14_restore (k : Nat) (L_sep : List BinaryMachine.Symbol)
    (R_done : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step doubleTapeProg)
      (14, List.replicate k (some false) ++ none :: L_sep, some false, R_done) (2 * k + 2)
      (14, L_sep, none, List.replicate (k + 1) (some true) ++ R_done) := by
  induction k generalizing R_done with
  | zero =>
      have hs1 : BinaryMachine.step doubleTapeProg (14, none :: L_sep, some false, R_done) =
          some (14, none :: L_sep, some true, R_done) := rfl
      have hs2 : BinaryMachine.step doubleTapeProg (14, none :: L_sep, some true, R_done) =
          some (14, L_sep, none, some true :: R_done) := rfl
      simpa using .next hs1 (.next hs2 (.refl _))
  | succ k ih =>
      have hs1 : BinaryMachine.step doubleTapeProg
          (14, some false :: (List.replicate k (some false) ++ none :: L_sep), some false, R_done) =
          some (14, some false :: (List.replicate k (some false) ++ none :: L_sep),
            some true, R_done) := rfl
      have hs2 : BinaryMachine.step doubleTapeProg
          (14, some false :: (List.replicate k (some false) ++ none :: L_sep), some true, R_done) =
          some (14, List.replicate k (some false) ++ none :: L_sep, some false,
            some true :: R_done) := rfl
      have ih' := ih (some true :: R_done)
      have hs_eq : (2 * k + 2) + 2 = 2 * (k + 1) + 2 := by omega
      have hR_eq : List.replicate (k + 1) (some true) ++ some true :: R_done =
          List.replicate (k + 1 + 1) (some true) ++ R_done := by
        conv_rhs => rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [← hs_eq, ← hR_eq, List.replicate_succ, List.cons_append]
      exact .next hs1 (.next hs2 ih')

/-- `readTapePrefix` extracts `K` `true` bits from `K` `some true` cells followed by blanks. -/
private theorem readTapePrefix_replicate_true (K padR : Nat) :
    readTapePrefix (List.replicate K (some true) ++ List.replicate padR none) =
      List.replicate K true := by
  induction K with
  | zero => cases padR <;> simp [readTapePrefix, List.replicate_succ]
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      simp [readTapePrefix, ih, List.replicate_succ]

/-- Outer loop of `doubleTapeProg` iterating `m` remaining rounds from `K` `some true`s to
halting state `11` with `K * 2 ^ m` `some true`s under the tape head. -/
theorem doubleTapeProg_outer (m : Nat) :
    ∀ (K padL padR : Nat), 1 ≤ K →
      ∃ t ≤ (m + 1) * (4 * (K * 2 ^ m) ^ 2 + 16 * (K * 2 ^ m) + 4 * m + 16) + 8,
        ∃ final,
          Executes (BinaryMachine.step doubleTapeProg)
            (2, none :: (List.replicate m (some false) ++ List.replicate padL none),
              some true, List.replicate (K - 1) (some true) ++ List.replicate padR none) t final ∧
          haltWordOutput doubleTapeProg final = some (List.replicate (K * 2 ^ m) true) := by
  induction m with
  | zero =>
      intro K padL padR hK
      have hKrep : List.replicate K (some true) =
          some true :: List.replicate (K - 1) (some true) := by
        cases K with | zero => omega | succ k => simp [List.replicate_succ]
      have hrep : some true :: (List.replicate (K - 1) (some true) ++ List.replicate padR none) =
          List.replicate K (some true) ++ List.replicate padR none := by
        rw [hKrep, List.cons_append]
      have hs23 : BinaryMachine.step doubleTapeProg
          (2, none :: List.replicate padL none, some true,
            List.replicate (K - 1) (some true) ++ List.replicate padR none) =
          some (3, List.replicate padL none, none,
            List.replicate K (some true) ++ List.replicate padR none) := by
        rw [← hrep]
        rfl
      have hs34 : BinaryMachine.step doubleTapeProg
          (3, List.replicate padL none, none,
            List.replicate K (some true) ++ List.replicate padR none) =
          some (4, List.replicate (padL - 1) none, none,
            none :: (List.replicate K (some true) ++ List.replicate padR none)) := by
        cases padL with
        | zero => rfl
        | succ p => rw [List.replicate_succ]; rfl
      have hs410 : BinaryMachine.step doubleTapeProg
          (4, List.replicate (padL - 1) none, none,
            none :: (List.replicate K (some true) ++ List.replicate padR none)) =
          some (10, none :: List.replicate (padL - 1) none, none,
            List.replicate K (some true) ++ List.replicate padR none) := rfl
      have hs1011 : BinaryMachine.step doubleTapeProg
          (10, none :: List.replicate (padL - 1) none, none,
            List.replicate K (some true) ++ List.replicate padR none) =
          some (11, none :: none :: List.replicate (padL - 1) none, some true,
            List.replicate (K - 1) (some true) ++ List.replicate padR none) := by
        rw [hKrep]; rfl
      refine ⟨4, by omega, _, .next hs23 (.next hs34 (.next hs410 (.next hs1011 (.refl _)))), ?_⟩
      have hhalt : isHaltConfig doubleTapeProg
          (11, none :: none :: List.replicate (padL - 1) none, some true,
            List.replicate (K - 1) (some true) ++ List.replicate padR none) = true := rfl
      have hword : tapeWord (none :: none :: List.replicate (padL - 1) none, some true,
          List.replicate (K - 1) (some true) ++ List.replicate padR none) =
          List.replicate (K * 2 ^ 0) true := by
        simp only [tapeWord, Nat.pow_zero, Nat.mul_one]
        rw [← List.cons_append, ← hKrep, readTapePrefix_replicate_true]
      simp [haltWordOutput, hhalt, hword]
  | succ m ih =>
      intro K padL padR hK
      have hKrep : List.replicate K (some true) =
          some true :: List.replicate (K - 1) (some true) := by
        cases K with | zero => omega | succ k => simp [List.replicate_succ]
      have hs23 : BinaryMachine.step doubleTapeProg
          (2, none :: (List.replicate (m + 1) (some false) ++ List.replicate padL none), some true,
            List.replicate (K - 1) (some true) ++ List.replicate padR none) =
          some (3, List.replicate (m + 1) (some false) ++ List.replicate padL none, none,
            List.replicate K (some true) ++ List.replicate padR none) := by
        rw [hKrep]; rfl
      have hs34 : BinaryMachine.step doubleTapeProg
          (3, List.replicate (m + 1) (some false) ++ List.replicate padL none, none,
            List.replicate K (some true) ++ List.replicate padR none) =
          some (4, List.replicate m (some false) ++ List.replicate padL none, some false,
            none :: (List.replicate K (some true) ++ List.replicate padR none)) := by
        rw [List.replicate_succ, List.cons_append]; rfl
      have h45 : Executes (BinaryMachine.step doubleTapeProg)
          (4, List.replicate m (some false) ++ List.replicate padL none, some false,
            none :: (List.replicate K (some true) ++ List.replicate padR none)) (m + 1)
          (5, List.replicate (padL - 1) none, none,
            List.replicate (m + 1) (some false) ++ none ::
              (List.replicate K (some true) ++ List.replicate padR none)) := by
        cases m with
        | zero =>
            cases padL with
            | zero =>
                have hs : BinaryMachine.step doubleTapeProg
                    (4, [], some false,
                      none :: (List.replicate K (some true) ++ List.replicate padR none)) =
                    some (5, [], none, some false :: none ::
                      (List.replicate K (some true) ++ List.replicate padR none)) := rfl
                exact .next hs (.refl _)
            | succ p =>
                have hs : BinaryMachine.step doubleTapeProg
                    (4, none :: List.replicate p none, some false,
                      none :: (List.replicate K (some true) ++ List.replicate padR none)) =
                    some (5, List.replicate p none, none, some false :: none ::
                      (List.replicate K (some true) ++ List.replicate padR none)) := rfl
                simpa [List.replicate_succ] using .next hs (.refl _)
        | succ m' =>
            have hs : BinaryMachine.step doubleTapeProg
                (4, some false :: (List.replicate m' (some false) ++ List.replicate padL none), some false,
                  none :: (List.replicate K (some true) ++ List.replicate padR none)) =
                some (5, List.replicate m' (some false) ++ List.replicate padL none, some false,
                  some false :: none :: (List.replicate K (some true) ++ List.replicate padR none)) := rfl
            have hq := doubleTapeProg_q5_scanLeft m' 1 padL
              (List.replicate K (some true) ++ List.replicate padR none)
            simpa [List.replicate_succ, List.cons_append, show m' + 1 + 1 = m' + 2 by omega] using
              .next hs hq
      have hs56 : BinaryMachine.step doubleTapeProg
          (5, List.replicate (padL - 1) none, none,
            List.replicate (m + 1) (some false) ++ none ::
              (List.replicate K (some true) ++ List.replicate padR none)) =
          some (6, none :: List.replicate (padL - 1) none, some false,
            List.replicate m (some false) ++ none ::
              (List.replicate K (some true) ++ List.replicate padR none)) := by
        rw [List.replicate_succ, List.cons_append]; rfl
      have hs67 : BinaryMachine.step doubleTapeProg
          (6, none :: List.replicate (padL - 1) none, some false,
            List.replicate m (some false) ++ none ::
              (List.replicate K (some true) ++ List.replicate padR none)) =
          some (7, none :: List.replicate (padL - 1) none, none,
            List.replicate m (some false) ++ none ::
              (List.replicate K (some true) ++ List.replicate padR none)) := rfl
      have hs78 : BinaryMachine.step doubleTapeProg
          (7, none :: List.replicate (padL - 1) none, none,
            List.replicate m (some false) ++ none ::
              (List.replicate K (some true) ++ List.replicate padR none)) =
          some (8, none :: none :: List.replicate (padL - 1) none,
            headSym m none,
            tailSyms m none (List.replicate K (some true) ++ List.replicate padR none)) := by
        cases m <;> rfl
      let pref8 : List BinaryMachine.Symbol := none :: none :: List.replicate (padL - 1) none
      have hq8 := doubleTapeProg_q8_scanRight m 0 pref8
        (List.replicate K (some true) ++ List.replicate padR none)
      have hs89 : BinaryMachine.step doubleTapeProg
          (8, List.replicate m (some false) ++ pref8, none,
            List.replicate K (some true) ++ List.replicate padR none) =
          some (9, none :: (List.replicate m (some false) ++ pref8), some true,
            List.replicate (K - 1) (some true) ++ List.replicate padR none) := by
        rw [hKrep]; rfl
      let L_sep : List BinaryMachine.Symbol := List.replicate m (some false) ++ pref8
      have hloop := doubleTapeProg_doubleLoop K 0 padR L_sep
      rcases hloop with ⟨t_loop, ht_loop, padR1, hex_loop⟩
      simp only [Nat.zero_add] at hex_loop ht_loop
      have hs914 : BinaryMachine.step doubleTapeProg
          (9, List.replicate (2 * K) (some false) ++ none :: L_sep, none,
            List.replicate padR1 none) =
          some (14, List.replicate (2 * K - 1) (some false) ++ none :: L_sep, some false,
            none :: List.replicate padR1 none) := by
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * K ≠ 0)
        have h2k : List.replicate (2 * K) (some false) =
            some false :: List.replicate (2 * K - 1) (some false) := by
          rw [hk2, Nat.succ_sub_one, List.replicate_succ]
        rw [h2k, List.cons_append]; rfl
      have hq14 := doubleTapeProg_q14_restore (2 * K - 1) L_sep (none :: List.replicate padR1 none)
      have hs142 : BinaryMachine.step doubleTapeProg
          (14, L_sep, none, List.replicate (2 * K - 1 + 1) (some true) ++ none :: List.replicate padR1 none) =
          some (2, none :: L_sep, some true,
            List.replicate (2 * K - 1) (some true) ++ none :: List.replicate padR1 none) := by
        rw [List.replicate_succ, List.cons_append]; rfl
      have hL_sep_eq : none :: L_sep =
          none :: (List.replicate m (some false) ++ List.replicate (padL - 1 + 2) none) := by
        simp only [L_sep, pref8, List.replicate_succ]
      have hpad_tail : (none : BinaryMachine.Symbol) :: List.replicate padR1 none =
          List.replicate (padR1 + 1) none := by
        simp [List.replicate_succ]
      have hih := ih (2 * K) (padL - 1 + 2) (padR1 + 1) (by omega)
      rcases hih with ⟨t_rest, ht_rest, final, hex_rest, hhalt⟩
      have hex_loop' : Executes (BinaryMachine.step doubleTapeProg)
          (9, none :: L_sep, some true, List.replicate (K - 1) (some true) ++ List.replicate padR none)
          t_loop (9, List.replicate (2 * K) (some false) ++ none :: L_sep, none,
            List.replicate padR1 none) := by
        have hhd : headFT 0 K = some true := by
          cases K with | zero => omega | succ k => rfl
        have htl : tailFT 0 K padR = List.replicate (K - 1) (some true) ++ List.replicate padR none := by
          cases K with | zero => omega | succ k => simp [tailFT]
        simpa [hhd, htl] using hex_loop
      have ha := executes_trans (.next hs23 (.next hs34 h45))
        (.next hs56 (.next hs67 (.next hs78 (by simpa using hq8))))
      have hb := executes_trans (.next hs89 hex_loop')
        (.next hs914 (executes_trans hq14 (.next hs142 (.refl _))))
      have hc := executes_trans ha hb
      have hex_pref : Executes (BinaryMachine.step doubleTapeProg)
          (2, none :: (List.replicate (m + 1) (some false) ++ List.replicate padL none), some true,
            List.replicate (K - 1) (some true) ++ List.replicate padR none)
          (7 + m + m + 1 + t_loop + (2 * (2 * K - 1) + 2) + 1)
          (2, none :: L_sep, some true,
            List.replicate (2 * K - 1) (some true) ++ none :: List.replicate padR1 none) := by
        rw [show 7 + m + m + 1 + t_loop + (2 * (2 * K - 1) + 2) + 1 =
            (m + 1 + 1 + 1 + (m + 1 + 1 + 1)) +
              (t_loop + 1 + (2 * (2 * K - 1) + 2 + (0 + 1) + 1)) by omega]
        exact hc
      have hpre_bound :
          7 + m + m + 1 + t_loop + (2 * (2 * K - 1) + 2) + 1 ≤
            4 * (K * 2 ^ (m + 1)) ^ 2 + 16 * (K * 2 ^ (m + 1)) + 4 * (m + 1) + 16 := by
        have ht_loop' : t_loop ≤ 4 * (K * K) + 8 * K + 1 := by
          calc t_loop ≤ K * (4 * K + 6) + 2 * K + 1 := ht_loop
            _ = 4 * (K * K) + 8 * K + 1 := by ring
        have hsub : 2 * (2 * K - 1) ≤ 4 * K := by omega
        have hK_le : K ≤ K * 2 ^ (m + 1) := by
          have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
          exact Nat.le_mul_of_pos_right K hp
        have hsq : K * K ≤ (K * 2 ^ (m + 1)) ^ 2 := by
          rw [Nat.pow_two]; nlinarith
        omega
      have hex_rest' : Executes (BinaryMachine.step doubleTapeProg)
          (2, none :: L_sep, some true,
            List.replicate (2 * K - 1) (some true) ++ none :: List.replicate padR1 none) t_rest final := by
        simpa [hL_sep_eq, hpad_tail] using hex_rest
      have hmul_pow : (2 * K) * 2 ^ m = K * 2 ^ (m + 1) := by
        rw [Nat.pow_succ]; ring
      rw [hmul_pow] at ht_rest hhalt
      have htot_bound :
          (7 + m + m + 1 + t_loop + (2 * (2 * K - 1) + 2) + 1) + t_rest ≤
            (m + 2) * (4 * (K * 2 ^ (m + 1)) ^ 2 + 16 * (K * 2 ^ (m + 1)) + 4 * (m + 1) + 16) + 8 := by
        nlinarith
      exact ⟨_, htot_bound, final, executes_trans hex_pref hex_rest', hhalt⟩

/-- `fun w => List.replicate (2 ^ w.length) true` is Kalmár elementary-time computable
(`BMElementaryFn`) via `doubleTapeProg` at tower height `2` and shift `5`. -/
theorem bmElementaryFn_expReplicate :
    PNP.ElementaryLinearLogic.BMElementaryFn (fun w : Word => List.replicate (2 ^ w.length) true) := by
  refine ⟨⟨doubleTapeProg, 2, 5, fun w => ?_⟩⟩
  obtain ⟨t0, ht0, h0⟩ := doubleTapeProg_q0 w []
  have hs01 : BinaryMachine.step doubleTapeProg
      (0, List.replicate w.length (some false), none, []) =
      some (1, none :: List.replicate w.length (some false), none, []) := rfl
  have hs12 : BinaryMachine.step doubleTapeProg
      (1, none :: List.replicate w.length (some false), none, []) =
      some (2, none :: List.replicate w.length (some false), some true, []) := rfl
  obtain ⟨t1, ht1, final, hex1, hhalt⟩ := doubleTapeProg_outer w.length 1 0 0 (by omega)
  simp only [Nat.one_mul, Nat.sub_self, List.replicate_zero, List.append_nil] at hex1 ht1 hhalt
  have h0' : Executes (BinaryMachine.step doubleTapeProg) (BinaryMachine.initial w) t0
      (0, List.replicate w.length (some false), none, []) := by
    rw [List.append_nil] at h0
    simpa [BinaryMachine.initial] using h0
  have htot := executes_trans h0' (.next hs01 (.next hs12 hex1))
  have hbudget : t0 + (t1 + 2) ≤ PNP.ElementaryLinearLogic.iterExp 2 (w.length + 5) := by
    have hp_n : w.length ≤ 2 ^ w.length := Nat.le_of_lt Nat.lt_two_pow_self
    have hpow2 : 2 ^ w.length ≥ 1 := Nat.one_le_pow _ _ (by decide)
    have hle1 : t0 + (t1 + 2) ≤ 2 ^ (4 * w.length + 12) := by
      have hp1 : w.length + 1 ≤ 2 ^ (w.length + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have h4 : (2 ^ w.length) ^ 2 = 2 ^ (2 * w.length) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have ha : (w.length + 1) * (4 * (2 ^ w.length) ^ 2 + 16 * 2 ^ w.length + 4 * w.length + 16) ≤
          2 ^ (w.length + 1) * (32 * 2 ^ (2 * w.length) + 16 * 2 ^ w.length) := by
        rw [h4]
        have hm : 4 * w.length + 16 ≤ 28 * 2 ^ (2 * w.length) := by
          have : w.length ≤ 2 ^ (2 * w.length) := le_trans hp_n
            (Nat.pow_le_pow_right (by decide) (by omega))
          have : 1 ≤ 2 ^ (2 * w.length) := Nat.one_le_pow _ _ (by decide)
          omega
        nlinarith
      have hb : 2 ^ (w.length + 1) * (32 * 2 ^ (2 * w.length) + 16 * 2 ^ w.length) ≤
          2 ^ (4 * w.length + 11) := by
        have h32 : 32 * 2 ^ (2 * w.length) + 16 * 2 ^ w.length ≤ 64 * 2 ^ (2 * w.length) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show w.length ≤ 2 * w.length by omega)
          omega
        have h64 : (64 : Nat) = 2 ^ 6 := by decide
        calc 2 ^ (w.length + 1) * (32 * 2 ^ (2 * w.length) + 16 * 2 ^ w.length)
            ≤ 2 ^ (w.length + 1) * (64 * 2 ^ (2 * w.length)) := Nat.mul_le_mul_left _ h32
          _ = 2 ^ (w.length + 1) * (2 ^ 6 * 2 ^ (2 * w.length)) := by rw [h64]
          _ = 2 ^ (w.length + 1 + 6 + 2 * w.length) := by
              rw [← Nat.pow_add 2 6 (2 * w.length),
                ← Nat.pow_add 2 (w.length + 1) (6 + 2 * w.length)]
              congr 1; omega
          _ ≤ 2 ^ (4 * w.length + 11) := Nat.pow_le_pow_right (by decide) (by omega)
      have hab : (w.length + 1) * (4 * (2 ^ w.length) ^ 2 + 16 * 2 ^ w.length + 4 * w.length + 16) ≤
          2 ^ (4 * w.length + 11) := le_trans ha hb
      have hc : 2 * w.length + 12 ≤ 2 ^ (4 * w.length + 11) := by
        have hlin : 2 * w.length + 12 ≤ 2 ^ (2 * w.length + 11) := by
          have := Nat.lt_two_pow_self (n := 2 * w.length + 11)
          omega
        exact le_trans hlin (Nat.pow_le_pow_right (by decide) (by omega))
      calc t0 + (t1 + 2)
          ≤ 2 * w.length + ((w.length + 1) * (4 * (2 ^ w.length) ^ 2 + 16 * 2 ^ w.length +
              4 * w.length + 16) + 8) + 2 := by omega
        _ ≤ 2 ^ (4 * w.length + 11) + 2 ^ (4 * w.length + 11) := by linarith
        _ = 2 ^ (4 * w.length + 12) := by
            rw [show 2 ^ (4 * w.length + 12) = 2 ^ (4 * w.length + 11) * 2 from
              Nat.pow_succ 2 (4 * w.length + 11)]
            omega
    have hpow_top : 4 * w.length + 12 ≤ 2 ^ (w.length + 5) := by
      have hpow32 : 2 ^ (w.length + 5) = 32 * 2 ^ w.length := by
        rw [Nat.pow_add]; ring
      omega
    have heq2 : PNP.ElementaryLinearLogic.iterExp 2 (w.length + 5) =
        2 ^ (2 ^ (w.length + 5)) := rfl
    rw [heq2]
    exact le_trans hle1 (Nat.pow_le_pow_right (by decide) hpow_top)
  exact (evalTransducer_spec doubleTapeProg w _ _).mpr ⟨_, hbudget, final, htot, hhalt⟩

/-- Right half-tape length grows by at most `1` on every single `BinaryMachine.step`. -/
theorem binaryMachine_step_right_len_le {p : BinaryMachine.Program} {c c' : BinaryMachine.Config}
    (hs : BinaryMachine.step p c = some c') :
    c'.2.2.2.length ≤ c.2.2.2.length + 1 := by
  rcases c with ⟨q, ⟨L, h, R⟩⟩
  simp only [BinaryMachine.step] at hs
  cases hl : BinaryMachine.lookup p q h with
  | none => simp [hl] at hs
  | some ins =>
      simp only [hl, Option.bind_some] at hs
      split at hs
      · cases ha : BinaryMachine.action ins.2 (L, h, R) with
        | none => simp [ha] at hs
        | some t' =>
            simp only [ha, Option.map_some, Option.some.injEq] at hs
            subst hs
            simp only [BinaryMachine.action] at ha
            repeat'
              (split at ha
               · simp only [Option.some.injEq] at ha
                 subst ha
                 simp [BinaryMachine.left, BinaryMachine.right, BinaryMachine.write]
                 try omega)
            simp at ha
      · simp at hs

/-- Multi-step execution `Executes (step p) c t final` grows `final.2.2.2.length` by at most `t`. -/
theorem binaryMachine_executes_right_len_le {p : BinaryMachine.Program}
    {c final : BinaryMachine.Config} {t : Nat}
    (hex : Executes (BinaryMachine.step p) c t final) :
    final.2.2.2.length ≤ c.2.2.2.length + t := by
  induction hex with
  | refl _ => simp
  | @next a b z m hs _ ih =>
      have h1 := binaryMachine_step_right_len_le hs
      omega

/-- `readTapePrefix xs` never exceeds `xs.length`. -/
theorem readTapePrefix_length_le (xs : List BinaryMachine.Symbol) :
    (readTapePrefix xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [readTapePrefix]
  | cons s rest ih =>
      cases s with
      | none => simp [readTapePrefix]
      | some b => simp [readTapePrefix]; omega

/-- Quadratic `x * x < 2 ^ x` for all `x ≥ 5`. -/
theorem sq_lt_two_pow {x : Nat} (hx : 5 ≤ x) : x * x < 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hlin : 2 * k + 1 ≤ k * k := by nlinarith
      rw [Nat.pow_succ]
      nlinarith

/-- For any polynomial `1 + n + c * (n + 1) ^ d`, some `n` satisfies `1 + n + c * (n + 1) ^ d < 2 ^ n`. -/
theorem two_pow_exceeds_poly (c d : Nat) :
    ∃ n : Nat, 1 + n + c * (n + 1) ^ d < 2 ^ n := by
  let m := c + d + 5
  let n := 2 ^ m
  refine ⟨n, ?_⟩
  have hn_ge1 : 1 ≤ n := Nat.one_le_pow m 2 (by decide)
  have hc_le : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have h1n_le : 1 + n ≤ 2 ^ (m + 1) := by
    have h2m : 1 ≤ 2 ^ m := hn_ge1
    rw [show n = 2 ^ m from rfl, show 2 ^ (m + 1) = 2 ^ m * 2 from Nat.pow_succ 2 m]
    omega
  have hpow_d : (n + 1) ^ d ≤ 2 ^ (d * (m + 1)) := by
    have hn1 : n + 1 ≤ 2 ^ (m + 1) := by omega
    calc (n + 1) ^ d ≤ (2 ^ (m + 1)) ^ d := Nat.pow_le_pow_left hn1 d
      _ = 2 ^ ((m + 1) * d) := (Nat.pow_mul 2 (m + 1) d).symm
      _ = 2 ^ (d * (m + 1)) := by rw [Nat.mul_comm]
  have hmul : c * (n + 1) ^ d ≤ 2 ^ (c + d * (m + 1)) := by
    calc c * (n + 1) ^ d ≤ 2 ^ c * 2 ^ (d * (m + 1)) := Nat.mul_le_mul hc_le hpow_d
      _ = 2 ^ (c + d * (m + 1)) := (Nat.pow_add 2 c (d * (m + 1))).symm
  let E := c + d * (m + 1) + m + 2
  have hsum : 1 + n + c * (n + 1) ^ d ≤ 2 ^ E := by
    have h1 : 1 + n ≤ 2 ^ (E - 1) :=
      le_trans h1n_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : c * (n + 1) ^ d ≤ 2 ^ (E - 1) :=
      le_trans hmul (Nat.pow_le_pow_right (by decide) (by omega))
    have hE : E = (E - 1) + 1 := by omega
    rw [hE, Nat.pow_succ]
    omega
  have hm_sq : E < m * m := by
    dsimp only [E, m]
    nlinarith
  have hlt_n : E < n := lt_trans hm_sq (sq_lt_two_pow (by omega))
  exact lt_of_le_of_lt hsum (Nat.pow_lt_pow_right (by decide) hlt_n)

/-- `fun w => List.replicate (2 ^ w.length) true` is NOT in `BMPolyTimeFn`, because every
polynomial-time clocked `BinaryMachine` transducer outputs words of length `≤ 1 + |w| + c * (|w| + 1) ^ d`. -/
theorem not_bmPolyTimeFn_expReplicate :
    ¬ BMPolyTimeFn (fun w : Word => List.replicate (2 ^ w.length) true) := by
  rintro ⟨⟨p, c, d, hspec⟩⟩
  obtain ⟨n, hn⟩ := two_pow_exceeds_poly c d
  let w := List.replicate n true
  obtain ⟨t, ht, final, hex, hhalt⟩ :=
    (evalTransducer_spec p w (c * (w.length + 1) ^ d) (List.replicate (2 ^ w.length) true)).mp (hspec w)
  have hlen_R := binaryMachine_executes_right_len_le hex
  have hlen_init : (BinaryMachine.initial w).2.2.2.length ≤ w.length := by
    simp [BinaryMachine.initial]
  have hword : tapeWord final.2 = List.replicate (2 ^ w.length) true := by
    simp only [haltWordOutput] at hhalt
    split at hhalt
    · exact Option.some.inj hhalt
    · simp at hhalt
  have hlen_out : (List.replicate (2 ^ w.length) true).length ≤ 1 + final.2.2.2.length := by
    rw [← hword]
    exact le_trans (readTapePrefix_length_le _) (by simp)
  have hw_len : w.length = n := List.length_replicate
  simp only [List.length_replicate, hw_len] at hlen_out hlen_init ht
  omega

/-! ## Section 2: Five-Way & Six-Way `FP` Equivalences and Substructural ICC Grand Atlas -/

/-- **Five-Way Substructural Linear Logic `FP` Equivalence:**
`DLAL`, Girard `LLL2`, Lafont `SLL2`, Girard–Scedrov–Scott `BLL2`, and Hofmann `LFPL₁` (with
polynomial diamonds) characterize the exact same class of polynomial-time `BinaryMachine`
transducer word functions (`BMPolyTimeFn`). -/
theorem five_way_linear_logic_fp_equiv (F : Word → Word) :
    (InDLALComputable F ↔ BMPolyTimeFn F) ∧
    (PNP.LightLinearLogic.InLLLComputable F ↔ BMPolyTimeFn F) ∧
    (PNP.SoftLinearLogic.InSLLComputable F ↔ BMPolyTimeFn F) ∧
    (PNP.BoundedLinearLogic.InBLLComputable F ↔ BMPolyTimeFn F) ∧
    (PNP.HofmannLFPLCharacterization.LFPL1WithPolyDiamonds F ↔ BMPolyTimeFn F) :=
  ⟨dlal_iff_bm_polytime F,
    PNP.LightLinearLogic.girard_light_linear_logic_iff_fp F,
    PNP.SoftLinearLogic.lafont_soft_linear_logic_iff_fp F,
    PNP.BoundedLinearLogic.girard_scedrov_scott_bll_iff_fp F,
    (PNP.HofmannLFPLCharacterization.bmPolyTimeFn_iff_lfpl1_with_poly_diamonds F).symm⟩

/-- **Six-Way Implicit Computational Complexity `FP` Equivalence:**
extends `five_way_linear_logic_fp_equiv` with Bellantoni–Cook safe recursion `BC` (and hence also
`PV1` and Leivant ramified recurrence). -/
theorem six_way_icc_fp_equiv (F : Word → Word) :
    (InDLALComputable F ↔ BMPolyTimeFn F) ∧
    (PNP.LightLinearLogic.InLLLComputable F ↔ BMPolyTimeFn F) ∧
    (PNP.SoftLinearLogic.InSLLComputable F ↔ BMPolyTimeFn F) ∧
    (PNP.BoundedLinearLogic.InBLLComputable F ↔ BMPolyTimeFn F) ∧
    (PNP.HofmannLFPLCharacterization.LFPL1WithPolyDiamonds F ↔ BMPolyTimeFn F) ∧
    (PNP.BellantoniCookFPCharacterization.InBCFunc F ↔ BMPolyTimeFn F) :=
  ⟨dlal_iff_bm_polytime F,
    PNP.LightLinearLogic.girard_light_linear_logic_iff_fp F,
    PNP.SoftLinearLogic.lafont_soft_linear_logic_iff_fp F,
    PNP.BoundedLinearLogic.girard_scedrov_scott_bll_iff_fp F,
    (PNP.HofmannLFPLCharacterization.bmPolyTimeFn_iff_lfpl1_with_poly_diamonds F).symm,
    (PNP.BellantoniCookFPCharacterization.bellantoni_cook_fp_equivalence F).2.2⟩

/-- **Strict Separation `DLAL ⊊ ELL2` (`FP ⊊ ELEMENTARY`):**
every `DLAL`-computable word function is `ELL2`-computable, while `w ↦ replicate (2 ^ |w|) true`
lies in `ELLComputable` yet outside `InDLALComputable`. -/
theorem dlal_strictly_below_ell2 :
    (∀ F : Word → Word, InDLALComputable F → PNP.ElementaryLinearLogic.ELLComputable F) ∧
    (∃ F : Word → Word, PNP.ElementaryLinearLogic.ELLComputable F ∧ ¬ InDLALComputable F) := by
  refine ⟨fun F hF => ?_, ?_⟩
  · exact (PNP.ElementaryLinearLogic.ellComputable_iff_bmElementaryFn F).mpr
      (PNP.ElementaryLinearLogic.bmPolyTimeFn_implies_bmElementaryFn
        ((dlal_iff_bm_polytime F).mp hF))
  · refine ⟨fun w : Word => List.replicate (2 ^ w.length) true,
      (PNP.ElementaryLinearLogic.ellComputable_iff_bmElementaryFn _).mpr bmElementaryFn_expReplicate,
      fun hD => not_bmPolyTimeFn_expReplicate ((dlal_iff_bm_polytime _).mp hD)⟩

/-- **Substructural Implicit Computational Complexity Grand Atlas:**
unifies the six-way `FP` equivalences (`DLAL`, `LLL2`, `SLL2`, `BLL2`, `LFPL₁`, `BC`), DLAL
confluence, polynomial normalization, and fixed-depth vs unstratified `2^n` blowup, strict
containment `DLAL ⊊ ELL2 ⊊ LL` (`FP ⊊ ELEMENTARY ⊊ Tower`), Girard `LLL2` / Lafont `SLL2` /
`BLL2` syntheses, Hofmann higher-order `LFPL` `2^{|w|}` separation, and Bellantoni–Cook /
Leivant / `PV1` bounded-arithmetic synthesis. -/
theorem substructural_icc_grand_atlas :
    -- 1. Six-way ICC equivalence (`DLAL = LLL2 = SLL2 = BLL2 = LFPL₁ = BC = FP`)
    (∀ F : Word → Word,
      (InDLALComputable F ↔ BMPolyTimeFn F) ∧
      (PNP.LightLinearLogic.InLLLComputable F ↔ BMPolyTimeFn F) ∧
      (PNP.SoftLinearLogic.InSLLComputable F ↔ BMPolyTimeFn F) ∧
      (PNP.BoundedLinearLogic.InBLLComputable F ↔ BMPolyTimeFn F) ∧
      (PNP.HofmannLFPLCharacterization.LFPL1WithPolyDiamonds F ↔ BMPolyTimeFn F) ∧
      (PNP.BellantoniCookFPCharacterization.InBCFunc F ↔ BMPolyTimeFn F)) ∧
    -- 2. Strict containment `DLAL ⊊ ELL2`
    ((∀ F : Word → Word, InDLALComputable F → PNP.ElementaryLinearLogic.ELLComputable F) ∧
      (∃ F : Word → Word, PNP.ElementaryLinearLogic.ELLComputable F ∧ ¬ InDLALComputable F)) ∧
    -- 3. `DLAL` synthesis: confluence, unique normal forms, polynomial normalization, and
    --    fixed-depth vs unstratified exponential separation
    (((∀ F : Word → Word, InDLALComputable F ↔ BMPolyTimeFn F) ∧
        (∀ F : Word → Word, BMPolyTimeFn F →
          ∃ p c d,
            HasDLALType [] [] (bmProgramDLAL p c d) (WordDLAL.imp (WordDLALAt (2 * d + 6))) ∧
            ∀ w,
              DLALSteps ((bmProgramDLAL p c d).appImp none (encodeDLALWord w))
                (paraWordDLAL (2 * d + 6) (F w)) ∧
              IsDLALNormal (paraWordDLAL (2 * d + 6) (F w)) ∧
              decodeDLALWord (paraWordDLAL (2 * d + 6) (F w)) = F w)) ∧
      (∀ {Γ : ImpCtx} {Δ : LinCtx} {t t₁ t₂ : DLALTerm} {A : DLALType},
        HasDLALType Γ Δ t A → DLALSteps t t₁ → DLALSteps t t₂ →
        ∃ u, DLALSteps t₁ u ∧ DLALSteps t₂ u) ∧
      (∀ {Γ : ImpCtx} {Δ : LinCtx} {t nf₁ nf₂ : DLALTerm} {A : DLALType},
        HasDLALType Γ Δ t A → DLALSteps t nf₁ → IsDLALNormal nf₁ →
        DLALSteps t nf₂ → IsDLALNormal nf₂ → nf₁ = nf₂) ∧
      (∀ {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType},
        HasDLALType Γ Δ t A →
        ∃ nf n, DLALStepsN t n nf ∧ IsDLALNormal nf ∧
          HasDLALType Γ Δ nf A ∧ n ≤ (fullSize t + 2) ^ (2 ^ (boxDepth t + 1))) ∧
      (¬ ∃ t : DLALTerm,
        HasDLALType [] [] t ((DLALType.tvar 0).para.lolli (DLALType.tvar 0)).forallTy) ∧
      (∀ d : Nat,
        (∀ {t : DLALTerm} {A : DLALType},
          HasDLALType [] [] t A → boxDepth t ≤ d →
          ∃ nf n, DLALStepsN t n nf ∧ IsDLALNormal nf ∧
            n ≤ (fullSize t + 2) ^ (2 ^ (d + 1))) ∧
        (∀ n : Nat,
          ∃ t, UnstratTerm.inferTy? [] t = some .bit ∧ t.size ≤ 8 * n + 5 ∧
            (∃ m, UnstratStepsN t m .tt) ∧
            ∀ m u, UnstratStepsN t m u → IsUnstratNormal u → u = .tt ∧ 2 ^ n ≤ m))) ∧
    -- 4. Upstream syntheses (`LLL2`, `SLL2`, `BLL2`, `ELL2/S¹₂/Tower`, `LFPL`, `BC/PV1/RamifiedRec`)
    ((∀ F : PNP.LightLinearLogic.LLLWord → PNP.LightLinearLogic.LLLWord,
        PNP.LightLinearLogic.InLLLComputable F ↔ BMPolyTimeFn F) ∧
      (∀ F : PNP.SoftLinearLogic.SLLWord → PNP.SoftLinearLogic.SLLWord,
        PNP.SoftLinearLogic.InSLLComputable F ↔ BMPolyTimeFn F) ∧
      (∀ F : PNP.SoftLinearLogic.SLLWord → PNP.SoftLinearLogic.SLLWord,
        PNP.BoundedLinearLogic.InBLLComputable F ↔ BMPolyTimeFn F) ∧
      (∀ f : Word → Word,
        PNP.ElementaryLinearLogic.ELLComputable f ↔ PNP.ElementaryLinearLogic.BMElementaryFn f)) ∧
    -- 5. Higher-order `LFPL` and `ELL2` `Tower(n)` separations + `BC/PV1` bounded arithmetic
    ((PNP.HofmannLFPLCore.HasLFPLType .higherOrder [.affine .word]
        PNP.HofmannLFPLCharacterization.expCounterWordLFPL .word ∧
        (∀ c d : Nat, ∃ w : Word, ∀ steps : Nat,
          PNP.HofmannLFPLCore.EvalLFPL [.word w]
            PNP.HofmannLFPLCharacterization.expCounterWordLFPL (.word []) steps →
          c * (w.length + 1) ^ d < steps)) ∧
      (∀ d : Nat, ∃ N : Nat, ∀ n ≥ N,
        let t := PNP.ElementaryLinearLogic.LLTerm.app
          PNP.ElementaryLinearLogic.towerLL (PNP.ElementaryLinearLogic.churchNatLL n)
        let nf := PNP.ElementaryLinearLogic.churchNatLL
          (PNP.StatmanOrevkovNonelementarySpeedup.tower n)
        PNP.ElementaryLinearLogic.LLHasType [] [] t PNP.ElementaryLinearLogic.natLLTy ∧
        PNP.ElementaryLinearLogic.LLSteps t nf ∧
        PNP.ElementaryLinearLogic.IsLLNormal nf ∧
        PNP.ElementaryLinearLogic.iterExp d
          ((PNP.ElementaryLinearLogic.llSize t + 4) ^ 3) <
          PNP.ElementaryLinearLogic.llSize nf) ∧
      (∀ F : Word → Word,
        (PNP.BellantoniCookFPCharacterization.InBCFunc F ↔
          PNP.BellantoniCookFPCharacterization.InPV1Func F) ∧
        (PNP.BellantoniCookFPCharacterization.InPV1Func F ↔ BMPolyTimeFn F))) := by
  refine ⟨six_way_icc_fp_equiv, dlal_strictly_below_ell2, ?_, ?_, ?_⟩
  · exact ⟨dlal_fp_synthesis,
      fun ht h1 h2 => dlal_confluent ht h1 h2,
      fun ht h1 hn1 h2 hn2 => dlal_unique_nf ht h1 hn1 h2 hn2,
      fun ht => dlal_poly_normalization ht,
      dlal_dereliction_uninhabited,
      dlal_fixed_depth_vs_unstratified⟩
  · exact ⟨PNP.LightLinearLogic.girard_light_linear_logic_iff_fp,
      PNP.SoftLinearLogic.lafont_soft_linear_logic_iff_fp,
      PNP.BoundedLinearLogic.girard_scedrov_scott_bll_iff_fp,
      PNP.ElementaryLinearLogic.ellComputable_iff_bmElementaryFn⟩
  · refine ⟨?_, ?_, fun F => ?_⟩
    · exact ⟨PNP.HofmannLFPLCharacterization.hofmann_lfpl_grand_synthesis.2.2.1.1,
        PNP.HofmannLFPLCharacterization.hofmann_lfpl_grand_synthesis.2.2.1.2.2⟩
    · intro d
      exact (PNP.ElementaryLinearLogic.ell_bounded_arith_three_regimes_synthesis.2.2 d).2
    · exact ⟨(PNP.BellantoniCookFPCharacterization.bellantoni_cook_fp_equivalence F).1,
        (PNP.BellantoniCookFPCharacterization.bellantoni_cook_fp_equivalence F).2.1⟩

end PNP.DualLightAffineLogic
