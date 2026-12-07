/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Lutz90CircuitAndOrthogonalityCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lutz (1990) Sharpness Contrasts and Pure `by decide` Executable Witnesses

This module proves three sharpness contrasts showing why every structural hypothesis in the
Lutz (1990) resource-bounded category and measure framework is essential, together with five
concrete pure `by decide` executable witnesses on finite prefixes, pure-`ℚ` martingales,
`SPARSE` slices, `M_zero` vs. `M_one` blocks, and mixed-radix `B_2` circuits.

## Contents

1. **Sharpness Contrast 1 — Classical Nonuniformity Collapse:**
   - `IsClassicallyMeager`, `IsClassicallyMeasureZero`: dropping the resource-computability
     constraints (`InFamilyClass` / `InMartingaleClass`) collapses EVERY countable set of Cantor
     sequences—and explicitly `{ A | InE A }` and `{ A | InEXP A }` (via an injective Gödel
     encoding of `ResExpr`)—to classically meager and classically measure zero, contrasting
     directly with `lutz90_e_not_p_meager`, `lutz90_e_not_p_measure_zero`,
     `lutz90_exp_not_p2_meager`, and `lutz90_exp_not_p2_measure_zero`.
2. **Sharpness Contrast 2 — Strict Prefix Extension Essentiality (`lutz90_strict_extension_essential`):**
   - Allowing non-strict identity constructors `h i w = w` stalls the diagonal sequence
     `diagPrefix h k` identically at `[]`.
   - Dropping `PrefixExtends w (h w)` collapses the non-meager cylinder `Cylinder [false]`
     under the constant `p`-computable function `h _ = [true]`, whereas `¬ IsNowhereDense .p (Cylinder [false])`.
3. **Sharpness Contrast 3 — Finite-Modification Invariance:**
   - Flipping any finite set of bit positions `S : List Nat` (`xorFinset S`) is a `p`-computable
     involution that preserves `IsMeager Δ` and `IsMeasureZero Δ` for every `Δ ∈ {p, p2, pspace}`.
4. **Pure `by decide` Executable Witnesses (5 Witnesses):**
   - 3-stage Baire / Banach–Mazur diagonal extension avoiding 3 cylinder traps;
   - Pure-`ℚ` martingale conservation on all 7 prefixes of length `≤ 2`;
   - Exact `SPARSE` slice `n = 3` density defeat (`8 > 3`);
   - Exact `M_zero` vs. `M_one` block separation on `Fin 8`;
   - Exact mixed-radix `B_2` XOR circuit round-trip on all 4 pairs in `Bool × Bool`.
-/

set_option autoImplicit false

namespace PNP.Lutz90SharpnessAndWitnessTheorem

open PNP.Lutz90ResourceCategoryAndBanachCore
open PNP.Lutz90CategoryVsMeasureAndCircuitCore
open PNP.Lutz90CircuitAndOrthogonalityCore

/-! ## Section 1: Sharpness Contrast 1 — Classical Nonuniformity Collapse -/

/-- Classical (nonuniform) Baire meagerness in `{0,1}^ω`: drops `InFamilyClass Δ h`. -/
def IsClassicallyMeager (X : Set CantorSeq) : Prop :=
  ∃ (h : Nat → Prefix → Prefix) (Xseq : Nat → Set CantorSeq),
    (∀ i w, StrictPrefixExtends w (h i w)) ∧
    (∀ A ∈ X, ∃ i : Nat, A ∈ Xseq i) ∧
    (∀ i : Nat, Avoids (h i) (Xseq i))

/-- Classical (nonuniform) Lebesgue measure zero in `{0,1}^ω`: drops `InMartingaleClass Δ d.d`. -/
def IsClassicallyMeasureZero (X : Set CantorSeq) : Prop :=
  ∃ d : Martingale, ∀ A ∈ X, Succeeds d.d A

/-- Explicit countability predicate on subsets of Cantor space `{0,1}^ω`. -/
def IsCountableSeqSet (X : Set CantorSeq) : Prop :=
  ∃ f : Nat → CantorSeq, ∀ A ∈ X, ∃ i : Nat, A = f i

/-- **Sharpness Contrast 1A (`lutz90_nonuniform_every_countable_meager`):**
Without resource bounds on constructors, every countable set of Cantor sequences is classically
meager. -/
theorem lutz90_nonuniform_every_countable_meager {X : Set CantorSeq}
    (hX : IsCountableSeqSet X) : IsClassicallyMeager X := by
  rcases hX with ⟨f, hf⟩
  refine ⟨fun i w => w ++ [!(f i w.length)], fun i => {f i}, ?_, ?_, ?_⟩
  · intro i w
    exact ⟨⟨[!(f i w.length)], rfl⟩, by simp⟩
  · intro A hA
    rcases hf A hA with ⟨i, rfl⟩
    exact ⟨i, Set.mem_singleton _⟩
  · intro i w A hA hExt
    have hEq : A = f i := Set.mem_singleton_iff.mp hA
    have hlt : w.length < (w ++ [!(f i w.length)]).length := by simp
    have hbit := hExt w.length hlt
    rw [List.getElem_append_right (le_refl _)] at hbit
    simp only [Nat.sub_self, List.getElem_singleton, hEq] at hbit
    cases h : f i w.length <;> simp [h] at hbit

/-- Exact point-prediction martingale numerator for `f k` starting at bit index `k`. -/
private def pointComp (f : Nat → CantorSeq) (k : Nat) (w : Prefix) : Nat :=
  if w.length ≤ k then 1
  else if (List.range (w.length - k)).all (fun j => w.getD (k + j) false == f k (k + j)) then
    2 ^ (w.length - k)
  else 0

/-- Helper: `pointComp` is inactive (`= 1`) while `w.length ≤ k`. -/
private theorem pointComp_inact (f : Nat → CantorSeq) (k : Nat) (w : Prefix) (hw : w.length ≤ k) :
    pointComp f k w = 1 := by
  dsimp only [pointComp]; simp only [hw, ↓reduceIte]

/-- Helper: `List.all` on `List.range (r + 1)` splits off the final index `r`. -/
private theorem all_range_succ (p : Nat → Bool) (r : Nat) :
    (List.range (r + 1)).all p = ((List.range r).all p && p r) := by
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

/-- Helper: exact conservation of `pointComp f k`. -/
private theorem pointComp_cons (f : Nat → CantorSeq) (k : Nat) (w : Prefix) :
    2 * pointComp f k w = pointComp f k (w ++ [false]) + pointComp f k (w ++ [true]) := by
  by_cases hlt : w.length < k
  · have h0 := pointComp_inact f k w (by omega)
    have h1 := pointComp_inact f k (w ++ [false]) (by simp; omega)
    have h2 := pointComp_inact f k (w ++ [true]) (by simp; omega)
    omega
  · set r := w.length - k
    have hstep : ∀ b : Bool,
        pointComp f k (w ++ [b]) =
          if b = f k w.length then 2 * pointComp f k w else 0 := by
      intro b
      have hlen : (w ++ [b]).length = w.length + 1 := by simp
      have hnotle : ¬ (w ++ [b]).length ≤ k := by omega
      have hsub : (w ++ [b]).length - k = r + 1 := by omega
      dsimp only [pointComp]
      simp only [hnotle, ↓reduceIte, hsub, all_range_succ]
      have hlast : (w ++ [b]).getD (k + r) false = b := by
        rw [show k + r = w.length by omega, List.getD_eq_getElem _ _ (by simp),
          List.getElem_append_right (le_refl _)]; simp
      have hpre : (List.range r).all (fun j => (w ++ [b]).getD (k + j) false == f k (k + j)) =
          (List.range r).all (fun j => w.getD (k + j) false == f k (k + j)) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun j => imp_congr_right fun hj => ?_
        have hltj : k + j < w.length := by have := List.mem_range.mp hj; omega
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hltj,
          List.getElem_append_left hltj]
      rw [hpre, hlast, show k + r = w.length by omega]
      by_cases hwk : w.length ≤ k
      · have hr0 : r = 0 := by omega
        simp only [hwk, ↓reduceIte, hr0, List.range_zero, List.all_nil, Bool.true_and, Nat.zero_add,
          Nat.pow_one, Nat.mul_one]
        cases b <;> cases f k w.length <;> decide
      · simp only [hwk, ↓reduceIte]
        have hr_eq : w.length - k = r := rfl
        rw [hr_eq]
        cases ha : (List.range r).all (fun j => w.getD (k + j) false == f k (k + j)) <;>
          cases b <;> cases f k w.length <;> simp [Nat.pow_succ, Nat.mul_comm]
    rw [hstep false, hstep true]
    cases f k w.length <;> simp

/-- **Sharpness Contrast 1B (`lutz90_nonuniform_every_countable_measure_zero`):**
Without resource bounds on martingales, every countable set of Cantor sequences has classical
measure zero. -/
theorem lutz90_nonuniform_every_countable_measure_zero {X : Set CantorSeq}
    (hX : IsCountableSeqSet X) : IsClassicallyMeasureZero X := by
  rcases hX with ⟨f, hf⟩
  let d : Martingale := mkTruncSumMartingale (pointComp f) (pointComp_cons f) (pointComp_inact f)
  refine ⟨d, fun A hA M => ?_⟩
  rcases hf A hA with ⟨k, rfl⟩
  set m := 2 * k + 1 + M
  refine ⟨m, ?_⟩
  have hge := truncSumMart_ge_component (pointComp f) (w := charPrefix (f k) m) (k := k)
    (by rw [charPrefix_length]; omega)
  have hpc : pointComp f k (charPrefix (f k) m) = 2 ^ (k + 1 + M) := by
    dsimp only [pointComp]
    have hlen : (charPrefix (f k) m).length = m := charPrefix_length (f k) m
    have hnotle : ¬ m ≤ k := by omega
    have hall : (List.range (m - k)).all
        (fun j => (charPrefix (f k) m).getD (k + j) false == f k (k + j)) = true := by
      rw [List.all_eq_true]
      intro j hj
      have hlt : k + j < (charPrefix (f k) m).length := by
        have := List.mem_range.mp hj; rw [hlen]; omega
      rw [List.getD_eq_getElem _ _ hlt, charPrefix_getElem, beq_self_eq_true]
    simp only [hlen, hnotle, ↓reduceIte, hall]
    rw [show m - k = k + 1 + M by omega]
  rw [hpc] at hge
  have hpos : (0 : Rat) < (2 : Rat) ^ (k + 1) := by positivity
  have hdom : M * 2 ^ (k + 1) ≤ 2 ^ (k + 1 + M) := by
    have hM : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
    calc M * 2 ^ (k + 1) ≤ 2 ^ M * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hM
      _ = 2 ^ (k + 1 + M) := by rw [← Nat.pow_add]; congr 1; omega
  have hMrat : (M : Rat) ≤ ((2 ^ (k + 1 + M) : Nat) : Rat) / (2 : Rat) ^ (k + 1) := by
    rw [le_div_iff₀ hpos]; exact_mod_cast hdom
  exact le_trans hMrat hge

/-- Helper: injective Cantor-pair tagging used to encode `ResExpr` into `Nat`. -/
private def tagPair (t p : Nat) : Nat := Nat.pair t p

private theorem tagPair_inj {t1 p1 t2 p2 : Nat} (h : tagPair t1 p1 = tagPair t2 p2) :
    t1 = t2 ∧ p1 = p2 := by
  have h1 := congrArg Nat.unpair h
  simp only [tagPair, Nat.unpair_pair, Prod.mk.injEq] at h1
  exact h1

/-- Helper: injective encoding of `Rat` into `Nat`. -/
private def encodeRat (q : Rat) : Nat :=
  Nat.pair (if q.num < 0 then 1 else 0) (Nat.pair q.num.natAbs q.den)

private theorem encodeRat_injective : Function.Injective encodeRat := by
  intro q1 q2 h
  rcases tagPair_inj h with ⟨hsgn, hrest⟩
  rcases tagPair_inj hrest with ⟨habs, hden⟩
  have hnum : q1.num = q2.num := by
    by_cases h1 : q1.num < 0 <;> by_cases h2 : q2.num < 0
    · omega
    · simp [h1, h2] at hsgn
    · simp [h1, h2] at hsgn
    · omega
  exact Rat.ext hnum hden

/-- Injective Gödel encoding `encodeResExpr : ResExpr → Nat`. -/
def encodeResExpr : ResExpr → Nat
  | .var idx => tagPair 0 idx
  | .constNat n => tagPair 1 n
  | .constBool b => tagPair 2 (if b then 1 else 0)
  | .constBits w => tagPair 3 (wordToNat w)
  | .constRat q => tagPair 4 (encodeRat q)
  | .mkPair a b => tagPair 5 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .fst e => tagPair 6 (encodeResExpr e)
  | .snd e => tagPair 7 (encodeResExpr e)
  | .add a b => tagPair 8 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .sub a b => tagPair 9 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .mul a b => tagPair 10 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .div a b => tagPair 11 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .mod a b => tagPair 12 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .log2 a => tagPair 13 (encodeResExpr a)
  | .pow a b => tagPair 14 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .eqNat a b => tagPair 15 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .leNat a b => tagPair 16 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .ltNat a b => tagPair 17 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .unpairFst a => tagPair 18 (encodeResExpr a)
  | .unpairSnd a => tagPair 19 (encodeResExpr a)
  | .notBool a => tagPair 20 (encodeResExpr a)
  | .andBool a b => tagPair 21 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .orBool a b => tagPair 22 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .eqBool a b => tagPair 23 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .bitsLen w => tagPair 24 (encodeResExpr w)
  | .bitAt w i => tagPair 25 (Nat.pair (encodeResExpr w) (encodeResExpr i))
  | .appendBit w b => tagPair 26 (Nat.pair (encodeResExpr w) (encodeResExpr b))
  | .appendRep w n b => tagPair 27 (Nat.pair (encodeResExpr w) (Nat.pair (encodeResExpr n) (encodeResExpr b)))
  | .isPrefix u v => tagPair 28 (Nat.pair (encodeResExpr u) (encodeResExpr v))
  | .natToWordE n => tagPair 29 (encodeResExpr n)
  | .wordToNatE w => tagPair 30 (encodeResExpr w)
  | .playLastE c => tagPair 31 (encodeResExpr c)
  | .playLenE c => tagPair 32 (encodeResExpr c)
  | .ratDivNat num den => tagPair 33 (Nat.pair (encodeResExpr num) (encodeResExpr den))
  | .ratAdd a b => tagPair 34 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .ratLe a b => tagPair 35 (Nat.pair (encodeResExpr a) (encodeResExpr b))
  | .tmEval c x fl => tagPair 36 (Nat.pair (encodeResExpr c) (Nat.pair (encodeResExpr x) (encodeResExpr fl)))
  | .letIn r b => tagPair 37 (Nat.pair (encodeResExpr r) (encodeResExpr b))
  | .ite c t e => tagPair 38 (Nat.pair (encodeResExpr c) (Nat.pair (encodeResExpr t) (encodeResExpr e)))
  | .loop n i b => tagPair 39 (Nat.pair (encodeResExpr n) (Nat.pair (encodeResExpr i) (encodeResExpr b)))
  | .whileLenLe b l i bd =>
      tagPair 40 (Nat.pair (encodeResExpr b)
        (Nat.pair (encodeResExpr l) (Nat.pair (encodeResExpr i) (encodeResExpr bd))))

/-- Injectivity of `encodeResExpr`. -/
theorem encodeResExpr_injective : Function.Injective encodeResExpr := by
  intro e1
  induction e1 with
  | var i1 => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
              subst hp; rfl
  | constNat n1 => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                   subst hp; rfl
  | constBool b1 => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                    rename_i b2; cases b1 <;> cases b2 <;> simp at hp <;> rfl
  | constBits w1 => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                    rw [wordToNat_injective hp]
  | constRat q1 => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                   rw [encodeRat_injective hp]
  | fst a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                rw [ih hp]
  | snd a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                rw [ih hp]
  | log2 a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                 rw [ih hp]
  | unpairFst a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                      rw [ih hp]
  | unpairSnd a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                      rw [ih hp]
  | notBool a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                    rw [ih hp]
  | bitsLen a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                    rw [ih hp]
  | natToWordE a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                       rw [ih hp]
  | wordToNatE a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                       rw [ih hp]
  | playLastE a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                      rw [ih hp]
  | playLenE a ih => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                     rw [ih hp]
  | mkPair a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                          rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | add a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                       rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | sub a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                       rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | mul a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                       rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | div a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                       rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | mod a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                       rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | pow a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                       rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | eqNat a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                         rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | leNat a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                         rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | ltNat a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                         rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | andBool a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                           rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | orBool a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                          rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | eqBool a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                          rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | bitAt a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                         rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | appendBit a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                             rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | isPrefix a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                            rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | ratDivNat a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                             rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | ratAdd a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                          rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | ratLe a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                         rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | letIn a b iha ihb => intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
                         rcases tagPair_inj hp with ⟨h1, h2⟩; rw [iha h1, ihb h2]
  | appendRep a b c iha ihb ihc =>
      intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
      rcases tagPair_inj hp with ⟨h1, h23⟩; rcases tagPair_inj h23 with ⟨h2, h3⟩
      rw [iha h1, ihb h2, ihc h3]
  | tmEval a b c iha ihb ihc =>
      intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
      rcases tagPair_inj hp with ⟨h1, h23⟩; rcases tagPair_inj h23 with ⟨h2, h3⟩
      rw [iha h1, ihb h2, ihc h3]
  | ite a b c iha ihb ihc =>
      intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
      rcases tagPair_inj hp with ⟨h1, h23⟩; rcases tagPair_inj h23 with ⟨h2, h3⟩
      rw [iha h1, ihb h2, ihc h3]
  | loop a b c iha ihb ihc =>
      intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
      rcases tagPair_inj hp with ⟨h1, h23⟩; rcases tagPair_inj h23 with ⟨h2, h3⟩
      rw [iha h1, ihb h2, ihc h3]
  | whileLenLe a b c d iha ihb ihc ihd =>
      intro e2 h; cases e2 <;> rcases tagPair_inj h with ⟨ht, hp⟩ <;> try (exfalso; omega)
      rcases tagPair_inj hp with ⟨h1, h234⟩; rcases tagPair_inj h234 with ⟨h2, h34⟩
      rcases tagPair_inj h34 with ⟨h3, h4⟩
      rw [iha h1, ihb h2, ihc h3, ihd h4]

/-- Every set of Cantor sequences decided by `ResExpr` programs is countable. -/
private theorem countable_of_resExpr_decided {X : Set CantorSeq}
    (hX : ∀ A ∈ X, ∃ prog : ResExpr, ∀ x : Word, evalVal prog [Val.bits x] = Val.bool (langOfSeq A x)) :
    IsCountableSeqSet X := by
  classical
  let f : Nat → CantorSeq := fun n m =>
    if h : ∃ e : ResExpr, encodeResExpr e = n then
      (evalVal (Classical.choose h) [Val.bits (natToWord m)]).asBool
    else false
  refine ⟨f, fun A hA => ?_⟩
  rcases hX A hA with ⟨prog, hprog⟩
  refine ⟨encodeResExpr prog, ?_⟩
  funext m
  have hex : ∃ e : ResExpr, encodeResExpr e = encodeResExpr prog := ⟨prog, rfl⟩
  dsimp only [f]
  simp only [hex, ↓reduceDIte]
  have heq : Classical.choose hex = prog := encodeResExpr_injective (Classical.choose_spec hex)
  rw [heq, hprog (natToWord m)]
  simp [langOfSeq, wordToNat_natToWord, Val.asBool]

/-- **Sharpness Contrast 1 (`lutz90_e_and_exp_classically_meager_and_measure_zero`):**
Classically (without resource bounds), both `E` and `EXP` collapse to meager and measure zero—in
sharp contrast with the resource-bounded non-triviality theorems `lutz90_e_not_p_meager`,
`lutz90_e_not_p_measure_zero`, `lutz90_exp_not_p2_meager`, and `lutz90_exp_not_p2_measure_zero`. -/
theorem lutz90_e_and_exp_classically_meager_and_measure_zero :
    (IsClassicallyMeager { A | InE A } ∧ IsClassicallyMeasureZero { A | InE A }) ∧
    (IsClassicallyMeager { A | InEXP A } ∧ IsClassicallyMeasureZero { A | InEXP A }) ∧
    (¬ IsMeager .p { A | InE A } ∧ ¬ IsMeasureZero .p { A | InE A }) ∧
    (¬ IsMeager .p2 { A | InEXP A } ∧ ¬ IsMeasureZero .p2 { A | InEXP A }) := by
  have hE_cnt : IsCountableSeqSet { A | InE A } :=
    countable_of_resExpr_decided (fun A ⟨prog, _, _, hp⟩ => ⟨prog, fun x => (hp x).1⟩)
  have hEXP_cnt : IsCountableSeqSet { A | InEXP A } :=
    countable_of_resExpr_decided (fun A ⟨prog, _, _, hp⟩ => ⟨prog, fun x => (hp x).1⟩)
  exact ⟨⟨lutz90_nonuniform_every_countable_meager hE_cnt,
      lutz90_nonuniform_every_countable_measure_zero hE_cnt⟩,
    ⟨lutz90_nonuniform_every_countable_meager hEXP_cnt,
      lutz90_nonuniform_every_countable_measure_zero hEXP_cnt⟩,
    ⟨lutz90_e_not_p_meager, lutz90_e_not_p_measure_zero⟩,
    ⟨lutz90_exp_not_p2_meager, lutz90_exp_not_p2_measure_zero⟩⟩

/-! ## Section 2: Sharpness Contrast 2 — Strict Prefix Extension Essentiality -/

/-- **Sharpness Contrast 2 (`lutz90_strict_extension_essential`):**
Both halves of `StrictPrefixExtends w (h w)` are essential:
1. Weak identity constructors (`h i w = w`, dropping strict length growth) stall `diagPrefix h k`
   at `[]` for every `k`.
2. Dropping `PrefixExtends w (h w)` lets the constant `p`-computable function `h _ = [true]`
   avoid `Cylinder [false]` everywhere, whereas `Cylinder [false]` is NOT `p`-nowhere dense
   (in fact not avoided by any extending constructor). -/
theorem lutz90_strict_extension_essential :
    (∀ k : Nat, diagPrefix (fun _ w => w) k = []) ∧
    (∃ h : Prefix → Prefix,
      InConstructorClass .p h ∧ Avoids h (Cylinder [false])) ∧
    ¬ IsNowhereDense .p (Cylinder [false]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [diagPrefix] using ih
  · refine ⟨fun _ => [true], ⟨.constBits [true], 8, 1, fun w => ?_⟩, ?_⟩
    · have hb : Bounded (.constBits [true]) [Val.bits w] (.bits [true])
          (8 * (w.length + 1) ^ 1) (8 * (w.length + 1) ^ 1) :=
        (Bounded.constBits [true] [Val.bits w]).mono
          (by simp; omega)
          (by simp [Val.envBitSize, Val.bitSize]; omega)
      exact ⟨hb.1, hb.2.1, hb.2.2⟩
    · intro w A hA hExt
      have h0 := hA 0 (by simp)
      have h1 := hExt 0 (by simp)
      simp at h0 h1
      rw [h0] at h1
      cases h1
  · rintro ⟨h, _, havoid⟩
    have hpre : PrefixExtends [false] (h.fn [false]) := (h.strict_extends [false]).1
    rcases hpre with ⟨sfx, hsfx⟩
    let A : CantorSeq := fun m => (h.fn [false]).getD m false
    have hExt_h : Extends (h.fn [false]) A := by
      intro i hi
      dsimp only [A]
      exact List.getD_eq_getElem (h.fn [false]) false hi
    have hExt_f : A ∈ Cylinder [false] := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      have hlt : 0 < (h.fn [false]).length := by rw [← hsfx]; simp
      have h0 : (h.fn [false]).getD 0 true = false := by
        rw [← hsfx]; rfl
      rw [List.getD_eq_getElem _ _ hlt] at h0
      have hA0 := hExt_h 0 hlt
      rw [h0] at hA0
      exact hA0
    exact havoid [false] A hExt_f hExt_h

/-! ## Section 3: Sharpness Contrast 3 — Finite-Modification Invariance -/

/-- Flip the bits of Cantor sequence `A` at every position listed in `S`. -/
def xorFinset (S : List Nat) (A : CantorSeq) : CantorSeq :=
  fun m => if m ∈ S then !A m else A m

/-- Image of a set `X ⊆ {0,1}^ω` under flipping the finite set of positions `S`. -/
def xorFinsetSet (S : List Nat) (X : Set CantorSeq) : Set CantorSeq :=
  xorFinset S '' X

/-- Flip the bits of finite prefix `w` at every position listed in `S`. -/
def xorPrefix (S : List Nat) (w : Prefix) : Prefix :=
  (List.range w.length).map (fun m => if m ∈ S then !w.getD m false else w.getD m false)

/-- `xorFinset S` is an involution on Cantor space. -/
theorem xorFinset_involution (S : List Nat) (A : CantorSeq) :
    xorFinset S (xorFinset S A) = A := by
  funext m; dsimp only [xorFinset]; split_ifs <;> simp

/-- `xorPrefix S` preserves prefix length. -/
theorem xorPrefix_length (S : List Nat) (w : Prefix) :
    (xorPrefix S w).length = w.length := by
  simp [xorPrefix]

/-- Helper: elementwise formula for `xorPrefix S w`. -/
private theorem xorPrefix_getD (S : List Nat) (w : Prefix) (i : Nat) (hi : i < w.length) :
    (xorPrefix S w).getD i false = if i ∈ S then !w.getD i false else w.getD i false := by
  have hi' : i < (xorPrefix S w).length := by rw [xorPrefix_length]; exact hi
  rw [List.getD_eq_getElem _ _ hi']
  simp [xorPrefix]

/-- `xorPrefix S` is an involution on finite prefixes. -/
theorem xorPrefix_involution (S : List Nat) (w : Prefix) :
    xorPrefix S (xorPrefix S w) = w := by
  apply List.ext_getElem
  · simp [xorPrefix]
  · intro i h1 h2
    have hlt : i < (xorPrefix S w).length := by simpa [xorPrefix_length] using h2
    have h1' : (xorPrefix S (xorPrefix S w)).getD i false =
        if i ∈ S then !(xorPrefix S w).getD i false else (xorPrefix S w).getD i false :=
      xorPrefix_getD S (xorPrefix S w) i hlt
    rw [List.getD_eq_getElem _ _ h1, xorPrefix_getD S w i h2, List.getD_eq_getElem _ _ h2] at h1'
    rw [h1']
    split_ifs <;> simp

/-- `xorPrefix S` commutes with appending a single bit. -/
theorem xorPrefix_snoc (S : List Nat) (w : Prefix) (b : Bool) :
    xorPrefix S (w ++ [b]) = xorPrefix S w ++ [if w.length ∈ S then !b else b] := by
  apply List.ext_getElem
  · simp [xorPrefix]
  · intro i h1 h2
    conv_lhs => simp only [xorPrefix, List.length_append, List.length_singleton, List.getElem_map,
      List.getElem_range]
    by_cases hi : i < w.length
    · rw [List.getElem_append_left (by rw [xorPrefix_length]; exact hi)]
      simp only [xorPrefix, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
        List.getElem_append_left hi]
    · have heq : i = w.length := by simp [xorPrefix_length] at h2; omega
      subst heq
      rw [List.getElem_append_right (by rw [xorPrefix_length])]
      simp only [xorPrefix_length, Nat.sub_self, List.getElem_singleton]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
      simp

/-- `xorPrefix S` preserves `StrictPrefixExtends`. -/
private theorem xorPrefix_strict_mono (S : List Nat) {w v : Prefix}
    (h : StrictPrefixExtends w v) :
    StrictPrefixExtends (xorPrefix S w) (xorPrefix S v) := by
  rcases h with ⟨⟨sfx, hsfx⟩, hlen⟩
  refine ⟨⟨(List.range sfx.length).map (fun j =>
      if w.length + j ∈ S then !sfx.getD j false else sfx.getD j false), ?_⟩,
    by rw [xorPrefix_length, xorPrefix_length]; exact hlen⟩
  apply List.ext_getElem
  · simp [xorPrefix, ← hsfx]
  · intro i h1 h2
    conv_rhs => simp only [xorPrefix, List.getElem_map, List.getElem_range]
    by_cases hi : i < w.length
    · rw [List.getElem_append_left (by rw [xorPrefix_length]; exact hi)]
      simp only [xorPrefix, List.getElem_map, List.getElem_range]
      have hiv : i < v.length := by rw [← hsfx]; simp; omega
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hiv]
      have hvw : v[i] = w[i] := by subst hsfx; rw [List.getElem_append_left hi]
      rw [hvw]
    · rw [List.getElem_append_right (by rw [xorPrefix_length]; omega)]
      simp only [xorPrefix_length, List.getElem_map, List.getElem_range]
      have hiv : i < v.length := by simpa [xorPrefix_length] using h2
      have his : i - w.length < sfx.length := by rw [← hsfx, List.length_append] at hiv; omega
      have hadd : w.length + (i - w.length) = i := by omega
      rw [hadd, List.getD_eq_getElem _ _ his, List.getD_eq_getElem _ _ hiv]
      have hvs : v[i] = sfx[i - w.length] := by
        subst hsfx; rw [List.getElem_append_right (by omega)]
      rw [hvs]

/-- Prefix extension intertwines with `xorPrefix S` and `xorFinset S`. -/
private theorem extends_xorPrefix_iff (S : List Nat) (w : Prefix) (A : CantorSeq) :
    Extends (xorPrefix S w) A ↔ Extends w (xorFinset S A) := by
  constructor
  · intro h i hi
    have hi' : i < (xorPrefix S w).length := by rw [xorPrefix_length]; exact hi
    have hbit := h i hi'
    simp only [xorPrefix, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi] at hbit
    dsimp only [xorFinset]
    split_ifs at hbit ⊢
    · rw [hbit, Bool.not_not]
    · exact hbit
  · intro h i hi
    have hi' : i < w.length := by simpa [xorPrefix_length] using hi
    have hbit := h i hi'
    dsimp only [xorFinset] at hbit
    simp only [xorPrefix, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi']
    split_ifs at hbit ⊢
    · rw [← hbit, Bool.not_not]
    · exact hbit

/-- `charPrefix` intertwines with `xorFinset S` and `xorPrefix S`. -/
private theorem charPrefix_xorFinset (S : List Nat) (A : CantorSeq) (m : Nat) :
    charPrefix (xorFinset S A) m = xorPrefix S (charPrefix A m) := by
  apply List.ext_getElem
  · simp [charPrefix_length, xorPrefix_length]
  · intro i h1 h2
    rw [charPrefix_getElem]
    simp only [xorPrefix, charPrefix_length, List.getElem_map, List.getElem_range]
    have him : i < (charPrefix A m).length := by rw [charPrefix_length]; simpa [charPrefix_length] using h1
    rw [List.getD_eq_getElem _ _ him, charPrefix_getElem]
    rfl

/-- `ResExpr` checking membership of `var 0` in the finite list `S : List Nat`. -/
private def memListProg : List Nat → ResExpr
  | [] => .constBool false
  | s :: ss => .orBool (.eqNat (.var 0) (.constNat s)) (memListProg ss)

/-- Maximum bit-size plus 8 across all elements of `S : List Nat`. -/
private def listBitSum : List Nat → Nat
  | [] => 1
  | s :: ss => 2 * s.size + 8 + listBitSum ss

/-- Helper: `Bounded` specification for `memListProg S`. -/
private theorem memListProg_bounded (S : List Nat) (j : Nat) (rest : List Val) :
    Bounded (memListProg S) (Val.nat j :: rest) (.bool (decide (j ∈ S)))
      ((S.length + 1) * (4 * j.size + 8 + listBitSum S))
      (Val.envBitSize rest + j.size + listBitSum S + 4 * S.length + 6) := by
  induction S with
  | nil =>
    exact (Bounded.constBool false (Val.nat j :: rest)).mono
      (by simp [listBitSum])
      (by simp [Val.envBitSize, Val.bitSize, listBitSum]; omega)
  | cons s ss ih =>
    let env := Val.nat j :: rest
    have henv : Val.envBitSize env = j.size + 1 + Val.envBitSize rest := by
      simp [env, Val.envBitSize, Val.bitSize]
    have heq := Bounded.eqNat (Bounded.var (env := env) (k := 0) (v := .nat j) rfl)
      (Bounded.constNat s env)
    have hor := Bounded.orBool heq ih
    have hval : ((j == s) || decide (j ∈ ss)) = decide (j ∈ s :: ss) := by
      cases h : (j == s) <;> simp_all [List.mem_cons]
    rw [hval] at hor
    refine hor.mono ?_ ?_
    · simp only [List.length_cons, listBitSum, Val.bitSize]
      have h1 : (ss.length + 1) * (4 * j.size + 8 + listBitSum ss) ≤
          (ss.length + 1) * (4 * j.size + 8 + (2 * s.size + 8 + listBitSum ss)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (ss.length + 1 + 1) * (4 * j.size + 8 + (2 * s.size + 8 + listBitSum ss)) =
          (ss.length + 1) * (4 * j.size + 8 + (2 * s.size + 8 + listBitSum ss)) +
          (4 * j.size + 8 + (2 * s.size + 8 + listBitSum ss)) := by ring
      omega
    · simp only [List.length_cons, listBitSum, Val.bitSize, henv]
      omega

/-- `ResExpr` computing `xorPrefix S` of the prefix at `var wI`. -/
private def xorPrefixProg (S : List Nat) (wI : Nat) : ResExpr :=
  .loop (.bitsLen (.var wI)) (.constBits [])
    (.appendBit (.var 1)
      (.ite (memListProg S)
        (.notBool (.bitAt (.var (wI + 2)) (.var 0)))
        (.bitAt (.var (wI + 2)) (.var 0))))

/-- Helper: `Bounded` specification for `xorPrefixProg S wI`. -/
private theorem xorPrefixProg_bounded (S : List Nat) (wI : Nat) (w : Prefix) (env : List Val)
    (hw : env.getD wI (.nat 0) = .bits w) :
    let C := 8 * (S.length + 1) * (listBitSum S + 4) + 32
    Bounded (xorPrefixProg S wI) env (.bits (xorPrefix S w))
      (C * (w.length + 1) ^ 2) (Val.envBitSize env + 4 * w.length + C) := by
  intro C
  set K := w.length + 1
  have hK_pos : 1 ≤ K := Nat.succ_pos w.length
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos
  have h12 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
  have hC_ge : 32 ≤ C := by dsimp only [C]; omega
  have hlenB : Bounded (.bitsLen (.var wI)) env (.nat w.length) (2 * K + 2)
      (Val.envBitSize env + K + 4) :=
    (Bounded.bitsLen (Bounded.var (env := env) (k := wI) (v := .bits w) hw)).mono
      (by have : w.length.size ≤ w.length := nat_size_le_self _; simp only [Val.bitSize]; omega)
      (by have : w.length.size ≤ w.length := nat_size_le_self _; simp only [Val.bitSize]; omega)
  have hiB : Bounded (.constBits []) env (.bits []) 2 (Val.envBitSize env + 4) :=
    (Bounded.constBits [] env).mono (by decide) (by simp)
  set Tstep := (S.length + 1) * (4 * K + 8 + listBitSum S) + 8 * K + 16
  set Sstep := Val.envBitSize env + 3 * w.length + listBitSum S + 4 * S.length + 24
  have hloop := Bounded.loop (α := Prefix) Val.bits
    (fun j acc => acc ++ [if j ∈ S then !w.getD j false else w.getD j false])
    (fun j acc => acc.length = j) Tstep Sstep hlenB hiB rfl (by omega)
    (by simp only [Val.bitSize, List.length_nil]; omega) (fun j acc hj hacc => by
      have hj_sz : j.size ≤ K := Nat.le_trans (nat_size_le_self j) (by omega)
      let envJ := Val.nat j :: Val.bits acc :: env
      have henv_rest : Val.envBitSize (Val.bits acc :: env) = acc.length + 1 + Val.envBitSize env := by
        simp [Val.envBitSize, Val.bitSize]
      have henvJ : Val.envBitSize envJ ≤ Val.envBitSize env + 2 * K + 2 := by
        simp only [envJ, Val.envBitSize, Val.bitSize]; omega
      have hmem := (memListProg_bounded S j (Val.bits acc :: env)).mono
        (by exact Nat.mul_le_mul_left _ (by omega) :
          _ ≤ (S.length + 1) * (4 * K + 8 + listBitSum S))
        (by rw [henv_rest]; omega : _ ≤ Val.envBitSize env + 2 * w.length + listBitSum S + 4 * S.length + 14)
      have hba : Bounded (.bitAt (.var (wI + 2)) (.var 0)) envJ (.bool (w.getD j false))
          (4 * K + 4) (Val.envBitSize env + 2 * K + 8) :=
        (Bounded.bitAt (Bounded.var (env := envJ) (k := wI + 2) (v := .bits w) hw)
          (Bounded.var (env := envJ) (k := 0) (v := .nat j) rfl)).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      have hite : Bounded (.ite (memListProg S) (.notBool (.bitAt (.var (wI + 2)) (.var 0)))
          (.bitAt (.var (wI + 2)) (.var 0))) envJ
          (.bool (if j ∈ S then !w.getD j false else w.getD j false))
          ((S.length + 1) * (4 * K + 8 + listBitSum S) + 4 * K + 8)
          (Val.envBitSize env + 2 * w.length + listBitSum S + 4 * S.length + 18) := by
        refine (Bounded.ite hmem (v := .bool (if j ∈ S then !w.getD j false else w.getD j false))
          (tt := 4 * K + 6) (st := Val.envBitSize env + 2 * K + 12)
          (te := 4 * K + 4) (se := Val.envBitSize env + 2 * K + 8) (fun hm => ?_) (fun hm => ?_)).mono
          (by omega) (by omega)
        · have h1 : j ∈ S := by simpa using hm
          simp only [h1, ↓reduceIte]
          exact (Bounded.notBool hba).mono (by omega) (by omega)
        · have h1 : j ∉ S := by intro h; simp [h] at hm
          simp only [h1, ↓reduceIte]
          exact hba
      have happ : Bounded (.appendBit (.var 1) (.ite (memListProg S)
          (.notBool (.bitAt (.var (wI + 2)) (.var 0))) (.bitAt (.var (wI + 2)) (.var 0)))) envJ
          (.bits (acc ++ [if j ∈ S then !w.getD j false else w.getD j false])) Tstep Sstep :=
        (Bounded.appendBit (Bounded.var (env := envJ) (k := 1) (v := .bits acc) rfl) hite).mono
          (by simp only [Val.bitSize, Tstep]; omega)
          (by simp only [Val.bitSize, Sstep]; omega)
      exact ⟨by simp [hacc], happ, by simp only [Val.bitSize, Sstep, List.length_append, List.length_singleton]; omega⟩)
  have hfold_eq : (List.range w.length).foldl
      (fun acc j => acc ++ [if j ∈ S then !w.getD j false else w.getD j false]) [] = xorPrefix S w := by
    dsimp only [xorPrefix]
    have haux : ∀ k, (List.range k).foldl
        (fun acc j => acc ++ [if j ∈ S then !w.getD j false else w.getD j false]) [] =
        (List.range k).map (fun j => if j ∈ S then !w.getD j false else w.getD j false) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          List.map_append, List.map_singleton]
    exact haux w.length
  rw [hfold_eq] at hloop
  refine hloop.mono ?_ ?_
  · have hT_le : Tstep + 1 ≤ (C - 8) * K := by
      dsimp only [Tstep, C]
      set U := (S.length + 1) * (listBitSum S + 4)
      have h1 : (S.length + 1) * (4 * K + 8 + listBitSum S) ≤ 4 * U * K := by
        have hlin : 4 * K + 8 + listBitSum S ≤ 4 * (listBitSum S + 4) * K := by
          have : listBitSum S + 4 ≤ (listBitSum S + 4) * K := Nat.le_mul_of_pos_right _ hK_pos
          nlinarith
        calc (S.length + 1) * (4 * K + 8 + listBitSum S)
            ≤ (S.length + 1) * (4 * (listBitSum S + 4) * K) := Nat.mul_le_mul_left _ hlin
          _ = 4 * U * K := by dsimp only [U]; ring
      have hU5 : 5 ≤ U := by
        have hls : 1 ≤ listBitSum S := by
          cases S with
          | nil => decide
          | cons _ _ => simp only [listBitSum]; omega
        calc 5 = 1 * 5 := by decide
          _ ≤ (S.length + 1) * (listBitSum S + 4) := Nat.mul_le_mul (Nat.succ_pos _) (by omega)
      have h4 : 4 * U + 25 ≤ 8 * U + 32 - 8 := by omega
      have h5 : (4 * U + 25) * K ≤ (8 * U + 32 - 8) * K := Nat.mul_le_mul_right K h4
      have h6 : 4 * U * K + 25 * K = (4 * U + 25) * K := by ring
      have h7 : 8 * (S.length + 1) * (listBitSum S + 4) = 8 * U := by dsimp only [U]; ring
      rw [h7]; omega
    have hmul : w.length * (Tstep + 1) ≤ (C - 8) * (K * K) := by
      calc w.length * (Tstep + 1) ≤ K * ((C - 8) * K) := Nat.mul_le_mul (by omega) hT_le
        _ = (C - 8) * (K * K) := by ring
    have hC8 : (C - 8) * (K * K) + 8 * (K * K) = C * K ^ 2 := by
      rw [Nat.pow_two]; have : C - 8 + 8 = C := by omega
      calc (C - 8) * (K * K) + 8 * (K * K) = (C - 8 + 8) * (K * K) := by ring
        _ = C * (K * K) := by rw [this]
    have h2K : 2 * K + 2 + 2 + 2 ≤ 8 * (K * K) := by
      have : 1 ≤ K * K := h12; have : K ≤ K * K := hK12; omega
    change 2 * K + 2 + 2 + 2 + w.length * (Tstep + 1) ≤ C * K ^ 2
    omega
  · dsimp only [Sstep, C]
    have hU : 8 * (S.length + 1) * (listBitSum S + 4) = 8 * ((S.length + 1) * (listBitSum S + 4)) := by ring
    have h1 : listBitSum S ≤ (S.length + 1) * (listBitSum S + 4) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h2 : S.length ≤ (S.length + 1) * (listBitSum S + 4) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega

/-- Helper: polynomial bound absorption into `ResourceBound.Bounds Δ`. -/
private theorem resourceBound_add_poly (Δ : ResourceBound) (c dExp Cpoly : Nat) :
    ∃ c' d', ∀ m t s t' s',
      Δ.Bounds c dExp m t s →
      t' ≤ t + Cpoly * (m + 1) ^ 2 + Cpoly →
      s' ≤ s + Cpoly * (m + 1) + Cpoly →
      Δ.Bounds c' d' m t' s' := by
  cases Δ with
  | p =>
    refine ⟨c + 2 * Cpoly + 1, max dExp 2, fun m t s t' s' hB ht hs => ?_⟩
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hd : (m + 1) ^ dExp ≤ (m + 1) ^ max dExp 2 := Nat.pow_le_pow_right hm1 (le_max_left _ _)
    have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ max dExp 2 := Nat.pow_le_pow_right hm1 (le_max_right _ _)
    have h1 : m + 1 ≤ (m + 1) ^ max dExp 2 := Nat.le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hm1) h2
    have h0 : 1 ≤ (m + 1) ^ max dExp 2 := Nat.one_le_pow _ _ hm1
    dsimp only [ResourceBound.Bounds] at hB ⊢
    constructor
    · calc t' ≤ c * (m + 1) ^ dExp + Cpoly * (m + 1) ^ 2 + Cpoly := by omega
        _ ≤ c * (m + 1) ^ max dExp 2 + Cpoly * (m + 1) ^ max dExp 2 + Cpoly * (m + 1) ^ max dExp 2 := by
            have := Nat.mul_le_mul_left c hd
            have := Nat.mul_le_mul_left Cpoly h2
            have := Nat.mul_le_mul_left Cpoly h0
            omega
        _ ≤ (c + 2 * Cpoly + 1) * (m + 1) ^ max dExp 2 := by
            have : c * (m + 1) ^ max dExp 2 + Cpoly * (m + 1) ^ max dExp 2 + Cpoly * (m + 1) ^ max dExp 2 =
                (c + 2 * Cpoly) * (m + 1) ^ max dExp 2 := by ring
            have : (c + 2 * Cpoly) * (m + 1) ^ max dExp 2 ≤ (c + 2 * Cpoly + 1) * (m + 1) ^ max dExp 2 :=
              Nat.mul_le_mul_right _ (by omega)
            omega
    · calc s' ≤ c * (m + 1) ^ dExp + Cpoly * (m + 1) + Cpoly := by omega
        _ ≤ c * (m + 1) ^ max dExp 2 + Cpoly * (m + 1) ^ max dExp 2 + Cpoly * (m + 1) ^ max dExp 2 := by
            have := Nat.mul_le_mul_left c hd
            have := Nat.mul_le_mul_left Cpoly h1
            have := Nat.mul_le_mul_left Cpoly h0
            omega
        _ ≤ (c + 2 * Cpoly + 1) * (m + 1) ^ max dExp 2 := by
            have : c * (m + 1) ^ max dExp 2 + Cpoly * (m + 1) ^ max dExp 2 + Cpoly * (m + 1) ^ max dExp 2 =
                (c + 2 * Cpoly) * (m + 1) ^ max dExp 2 := by ring
            have : (c + 2 * Cpoly) * (m + 1) ^ max dExp 2 ≤ (c + 2 * Cpoly + 1) * (m + 1) ^ max dExp 2 :=
              Nat.mul_le_mul_right _ (by omega)
            omega
  | p2 =>
    refine ⟨c + 2 * Cpoly + 6, max dExp 1, fun m t s t' s' hB ht hs => ?_⟩
    set L := Nat.log 2 (m + 2)
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hm_lt : m + 1 < 2 ^ (L + 1) :=
      Nat.lt_of_lt_of_le (by omega : m + 1 < m + 2) (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) (m + 2)))
    have hpoly : Cpoly * (m + 1) ^ 2 + Cpoly ≤ 2 ^ ((2 * Cpoly + 4) * (L + 1) ^ max dExp 1) := by
      have h1 : Cpoly ≤ 2 ^ Cpoly := Nat.le_of_lt Nat.lt_two_pow_self
      have h2 : (m + 1) ^ 2 ≤ 2 ^ (2 * (L + 1)) := by
        calc (m + 1) ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hm_lt) 2
          _ = 2 ^ (2 * (L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h3 : Cpoly * (m + 1) ^ 2 + Cpoly ≤ 2 ^ (Cpoly + 2 * (L + 1) + 1) := by
        have ha : Cpoly * (m + 1) ^ 2 ≤ 2 ^ (Cpoly + 2 * (L + 1)) := by
          calc _ ≤ 2 ^ Cpoly * 2 ^ (2 * (L + 1)) := Nat.mul_le_mul h1 h2
            _ = 2 ^ (Cpoly + 2 * (L + 1)) := by rw [← Nat.pow_add]
        have hb : Cpoly ≤ 2 ^ (Cpoly + 2 * (L + 1)) :=
          Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
        have hsum := Nat.add_le_add ha hb
        conv_rhs => rw [Nat.pow_succ]
        omega
      have hLd : L + 1 ≤ (L + 1) ^ max dExp 1 := Nat.le_self_pow (by omega) (L + 1)
      have h1d : 1 ≤ (L + 1) ^ max dExp 1 := Nat.one_le_pow _ _ hL1
      have hexp : Cpoly + 2 * (L + 1) + 1 ≤ (2 * Cpoly + 4) * (L + 1) ^ max dExp 1 := by
        have : Cpoly + 2 + 1 ≤ 2 * Cpoly + 4 := by omega
        nlinarith
      exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) hexp)
    have hpow_le : ∀ a b, a ≤ 2 ^ (c * (L + 1) ^ dExp) →
        b ≤ 2 ^ ((2 * Cpoly + 4) * (L + 1) ^ max dExp 1) →
        a + b ≤ 2 ^ ((c + 2 * Cpoly + 6) * (L + 1) ^ max dExp 1) := by
      intro a b ha hb
      have hcd : c * (L + 1) ^ dExp ≤ (c + 2 * Cpoly + 5) * (L + 1) ^ max dExp 1 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL1 (le_max_left _ _))
      have h2d : (2 * Cpoly + 4) * (L + 1) ^ max dExp 1 ≤ (c + 2 * Cpoly + 5) * (L + 1) ^ max dExp 1 :=
        Nat.mul_le_mul_right _ (by omega)
      have hstep : (c + 2 * Cpoly + 5) * (L + 1) ^ max dExp 1 + 1 ≤
          (c + 2 * Cpoly + 6) * (L + 1) ^ max dExp 1 := by
        have : 1 ≤ (L + 1) ^ max dExp 1 := Nat.one_le_pow _ _ hL1
        nlinarith
      have ha' := Nat.le_trans ha (Nat.pow_le_pow_right (by decide) hcd)
      have hb' := Nat.le_trans hb (Nat.pow_le_pow_right (by decide) h2d)
      have hsum : a + b ≤ 2 ^ ((c + 2 * Cpoly + 5) * (L + 1) ^ max dExp 1 + 1) := by
        rw [Nat.pow_succ]; omega
      exact Nat.le_trans hsum (Nat.pow_le_pow_right (by decide) hstep)
    dsimp only [ResourceBound.Bounds] at hB ⊢
    constructor
    · exact Nat.le_trans ht (by rw [Nat.add_assoc]; exact hpow_le t _ hB.1 hpoly)
    · have hs' : Cpoly * (m + 1) + Cpoly ≤ Cpoly * (m + 1) ^ 2 + Cpoly := by
        have : m + 1 ≤ (m + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
        have := Nat.mul_le_mul_left Cpoly this; omega
      exact Nat.le_trans hs (by rw [Nat.add_assoc]; exact hpow_le s _ hB.2 (Nat.le_trans hs' hpoly))
  | pspace =>
    refine ⟨c + 2 * Cpoly + 1, max dExp 1, fun m t s t' s' hB _ hs => ?_⟩
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hd : (m + 1) ^ dExp ≤ (m + 1) ^ max dExp 1 := Nat.pow_le_pow_right hm1 (le_max_left _ _)
    have h1 : m + 1 ≤ (m + 1) ^ max dExp 1 := Nat.le_self_pow (by omega) (m + 1)
    have h0 : 1 ≤ (m + 1) ^ max dExp 1 := Nat.one_le_pow _ _ hm1
    dsimp only [ResourceBound.Bounds] at hB ⊢
    calc s' ≤ c * (m + 1) ^ dExp + Cpoly * (m + 1) + Cpoly := by omega
      _ ≤ c * (m + 1) ^ max dExp 1 + Cpoly * (m + 1) ^ max dExp 1 + Cpoly * (m + 1) ^ max dExp 1 := by
          have := Nat.mul_le_mul_left c hd
          have := Nat.mul_le_mul_left Cpoly h1
          have := Nat.mul_le_mul_left Cpoly h0
          omega
      _ ≤ (c + 2 * Cpoly + 1) * (m + 1) ^ max dExp 1 := by
          have : c * (m + 1) ^ max dExp 1 + Cpoly * (m + 1) ^ max dExp 1 + Cpoly * (m + 1) ^ max dExp 1 =
              (c + 2 * Cpoly) * (m + 1) ^ max dExp 1 := by ring
          have : (c + 2 * Cpoly) * (m + 1) ^ max dExp 1 ≤ (c + 2 * Cpoly + 1) * (m + 1) ^ max dExp 1 :=
            Nat.mul_le_mul_right _ (by omega)
          omega

/-- Helper: `p2` resource-bound closure under `xorPrefix` conjugation for `IsMeager`. -/
private theorem xorFinset_meager_p2_bound (c dExp C i wl t0 s0 t' s' : Nat)
    (hB : ResourceBound.p2.Bounds c dExp (i + wl) t0 s0)
    (ht : t' ≤ C * (wl + 1) ^ 2 + t0 + C * (s0 + 1) ^ 2 + 2 * (i.size + wl + 10))
    (hs : s' ≤ 6 * s0 + 8 * (i + wl + 1) + 2 * C + 20) :
    ResourceBound.p2.Bounds (2 * c + 2 * C + 20) (max dExp 1) (i + wl) t' s' := by
  set m := i + wl
  set L := Nat.log 2 (m + 2)
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have hLd : (L + 1) ^ dExp ≤ (L + 1) ^ max dExp 1 := Nat.pow_le_pow_right hL1 (le_max_left _ _)
  have hL1d : L + 1 ≤ (L + 1) ^ max dExp 1 := Nat.le_self_pow (by omega) (L + 1)
  have h1d : 1 ≤ (L + 1) ^ max dExp 1 := Nat.one_le_pow _ _ hL1
  have hm_lt : m + 1 < 2 ^ (L + 1) :=
    Nat.lt_of_lt_of_le (by omega : m + 1 < m + 2)
      (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) (m + 2)))
  set E := (2 * c + 2 * C + 20) * (L + 1) ^ max dExp 1
  have hE_pos : 4 ≤ E := by dsimp only [E]; nlinarith
  have hC_pow : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have ht1 : C * (wl + 1) ^ 2 ≤ 2 ^ (E - 2) := by
    have h1 : (wl + 1) ^ 2 ≤ 2 ^ (2 * (L + 1)) := by
      calc (wl + 1) ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 2 ^ (2 * (L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have h2 : C * (wl + 1) ^ 2 ≤ 2 ^ (C + 2 * (L + 1)) := by
      calc _ ≤ 2 ^ C * 2 ^ (2 * (L + 1)) := Nat.mul_le_mul hC_pow h1
        _ = 2 ^ (C + 2 * (L + 1)) := by rw [← Nat.pow_add]
    have h3 : C + 2 * (L + 1) ≤ E - 2 := by
      have : C + 2 * (L + 1) + 2 ≤ E := by dsimp only [E]; nlinarith
      omega
    exact Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) h3)
  have ht2 : t0 ≤ 2 ^ (E - 2) := by
    have : c * (L + 1) ^ dExp ≤ E - 2 := by
      have : c * (L + 1) ^ dExp + 2 ≤ E := by dsimp only [E]; nlinarith
      omega
    exact Nat.le_trans hB.1 (Nat.pow_le_pow_right (by decide) this)
  have ht3 : C * (s0 + 1) ^ 2 ≤ 2 ^ (E - 2) := by
    have hs1 : s0 + 1 ≤ 2 ^ (c * (L + 1) ^ dExp + 1) := by
      have h1p : 1 ≤ 2 ^ (c * (L + 1) ^ dExp) := Nat.one_le_two_pow
      have hs0 : s0 ≤ 2 ^ (c * (L + 1) ^ dExp) := hB.2
      rw [Nat.pow_succ]; omega
    have hsq : (s0 + 1) ^ 2 ≤ 2 ^ (2 * (c * (L + 1) ^ dExp + 1)) := by
      calc (s0 + 1) ^ 2 ≤ (2 ^ (c * (L + 1) ^ dExp + 1)) ^ 2 := Nat.pow_le_pow_left hs1 2
        _ = 2 ^ (2 * (c * (L + 1) ^ dExp + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hmul : C * (s0 + 1) ^ 2 ≤ 2 ^ (C + 2 * (c * (L + 1) ^ dExp + 1)) := by
      calc _ ≤ 2 ^ C * 2 ^ (2 * (c * (L + 1) ^ dExp + 1)) := Nat.mul_le_mul hC_pow hsq
        _ = 2 ^ (C + 2 * (c * (L + 1) ^ dExp + 1)) := by rw [← Nat.pow_add]
    have hexp : C + 2 * (c * (L + 1) ^ dExp + 1) ≤ E - 2 := by
      have : C + 2 * (c * (L + 1) ^ dExp + 1) + 2 ≤ E := by dsimp only [E]; nlinarith
      omega
    exact Nat.le_trans hmul (Nat.pow_le_pow_right (by decide) hexp)
  have ht4 : 2 * (i.size + wl + 10) ≤ 2 ^ (E - 2) := by
    have hi_sz : i.size ≤ i := nat_size_le_self i
    have hm_eq : i + wl = m := rfl
    have h1 : 2 * (i.size + wl + 10) ≤ 2 ^ (L + 6) := by
      have h26 : 2 ^ (L + 6) = 32 * 2 ^ (L + 1) := by
        rw [show L + 6 = (L + 1) + 5 by omega, Nat.pow_add, show (2 : Nat) ^ 5 = 32 by decide, Nat.mul_comm]
      have h2pos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      omega
    have h2 : L + 6 ≤ E - 2 := by
      have : L + 6 + 2 ≤ E := by dsimp only [E]; nlinarith
      omega
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  have h4pow : 4 * 2 ^ (E - 2) = 2 ^ E := by
    conv_rhs => rw [show E = (E - 2) + 2 by omega]
    rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]
  constructor
  · have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3) ht4
    have h4 : 2 ^ (E - 2) + 2 ^ (E - 2) + 2 ^ (E - 2) + 2 ^ (E - 2) = 2 ^ E := by
      rw [← h4pow]; omega
    exact Nat.le_trans ht (Nat.le_trans htot (le_of_eq h4))
  · have hs1 : 6 * s0 ≤ 2 ^ (E - 1) := by
      have h6 : 6 * s0 ≤ 2 ^ (c * (L + 1) ^ dExp + 3) := by
        have : 6 ≤ 2 ^ 3 := by decide
        calc 6 * s0 ≤ 2 ^ 3 * 2 ^ (c * (L + 1) ^ dExp) := Nat.mul_le_mul this hB.2
          _ = 2 ^ (c * (L + 1) ^ dExp + 3) := by rw [← Nat.pow_add, Nat.add_comm]
      have : c * (L + 1) ^ dExp + 3 ≤ E - 1 := by
        have : c * (L + 1) ^ dExp + 3 + 1 ≤ E := by dsimp only [E]; nlinarith
        omega
      exact Nat.le_trans h6 (Nat.pow_le_pow_right (by decide) this)
    have hs2 : 8 * (m + 1) + 2 * C + 20 ≤ 2 ^ (E - 1) := by
      have h1 : 8 * (m + 1) + 2 * C + 20 ≤ 2 ^ (C + L + 8) := by
        have h2a : 8 * (m + 1) ≤ 2 ^ (L + 4) := by
          calc 8 * (m + 1) ≤ 8 * 2 ^ (L + 1) := Nat.mul_le_mul_left 8 (Nat.le_of_lt hm_lt)
            _ = 2 ^ (L + 4) := by
                conv_rhs => rw [show L + 4 = (L + 1) + 3 by omega, Nat.pow_add,
                  show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm]
        have h2b : 2 * C + 20 ≤ 2 ^ (C + 6) := by
          have : 2 ^ (C + 6) = 64 * 2 ^ C := by
            rw [Nat.pow_add, show (2 : Nat) ^ 6 = 64 by decide, Nat.mul_comm]
          have : 1 ≤ 2 ^ C := Nat.one_le_two_pow
          omega
        have h2c : 2 ^ (L + 4) ≤ 2 ^ (C + L + 7) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2d : 2 ^ (C + 6) ≤ 2 ^ (C + L + 7) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2e : 2 ^ (C + L + 8) = 2 * 2 ^ (C + L + 7) := by
          rw [show C + L + 8 = (C + L + 7) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      have : C + L + 8 ≤ E - 1 := by
        have : C + L + 8 + 1 ≤ E := by dsimp only [E]; nlinarith
        omega
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) this)
    have h2pow : 2 ^ (E - 1) + 2 ^ (E - 1) = 2 ^ E := by
      conv_rhs => rw [show E = (E - 1) + 1 by omega, Nat.pow_succ]
      omega
    have hsum : 6 * s0 + 8 * (i + wl + 1) + 2 * C + 20 ≤ 2 ^ E := by
      have hre : 6 * s0 + 8 * (i + wl + 1) + 2 * C + 20 = 6 * s0 + (8 * (m + 1) + 2 * C + 20) := by
        dsimp only [m]; omega
      rw [hre, ← h2pow]
      exact Nat.add_le_add hs1 hs2
    exact Nat.le_trans hs hsum

/-- **Sharpness Contrast 3A (`lutz90_finite_mod_invariance_meager`):**
Flipping any finite set of bit positions `S : List Nat` preserves `IsMeager Δ` across every
resource class `Δ ∈ {p, p2, pspace}`. -/
theorem lutz90_finite_mod_invariance_meager (Δ : ResourceBound) (S : List Nat) {X : Set CantorSeq}
    (hX : IsMeager Δ X) : IsMeager Δ (xorFinsetSet S X) := by
  rcases hX with ⟨h, Xseq, hstrict, ⟨prog, c, dExp, hprog⟩, hcov, havoid⟩
  let h' : Nat → Prefix → Prefix := fun i w => xorPrefix S (h i (xorPrefix S w))
  let Xseq' : Nat → Set CantorSeq := fun i => xorFinsetSet S (Xseq i)
  refine ⟨h', Xseq', fun i w => ?_, ?_, ?_, ?_⟩
  · have h1 := xorPrefix_strict_mono S (hstrict i (xorPrefix S w))
    rwa [xorPrefix_involution] at h1
  · -- Construct `prog' = let w' := xorPrefixProg S 1; let r := (prog shifted onto [i, w']); xorPrefixProg S 0`
    let prog' : ResExpr :=
      .letIn (xorPrefixProg S 1)
        (.letIn (.letIn (.var 1) (prog.shift 2 2))
          (xorPrefixProg S 0))
    set C := 8 * (S.length + 1) * (listBitSum S + 4) + 32
    -- Note: `evalVal (prog.shift 2 2) [i, w', w', i, w]` = `evalVal prog [i, w']`!
    -- Wait: `(prog.shift 2 2)` shifts `var >= 2` by `2`, so on `[i, w'] ++ [i, w] ++ []` it equals `prog` on `[i, w']`!
    -- Even better: `r` has length `≤ evalSpace prog [i, w']`, so `xorPrefixProg S 0` on `r` takes `C * (s + 1)^2` time!
    -- Wait: for `pspace`, `s` is polynomial in `m`, so `s^2` is polynomial in `m` AND space is `O(s + C)`!
    -- For `p`, `s ≤ c * (m+1)^d`, so `C * (s + 1)^2` is STILL polynomial in `m`!
    -- For `p2`, `s ≤ 2^(c * (L+1)^d)`, so `C * (s + 1)^2` is STILL `2^(O((L+1)^d))`!
    have hbound : ∃ c' d', ∀ i w,
        evalVal prog' [Val.nat i, Val.bits w] = Val.bits (h' i w) ∧
        Δ.Bounds c' d' (i + w.length)
          (evalTime prog' [Val.nat i, Val.bits w])
          (evalSpace prog' [Val.nat i, Val.bits w]) := by
      have heval_step : ∀ i w,
          let w' := xorPrefix S w
          let r := h i w'
          let t0 := evalTime prog [Val.nat i, Val.bits w']
          let s0 := evalSpace prog [Val.nat i, Val.bits w']
          evalVal prog' [Val.nat i, Val.bits w] = Val.bits (xorPrefix S r) ∧
          evalTime prog' [Val.nat i, Val.bits w] ≤
            C * (w.length + 1) ^ 2 + t0 + C * (s0 + 1) ^ 2 + 2 * (i.size + w.length + 10) ∧
          evalSpace prog' [Val.nat i, Val.bits w] ≤
            6 * s0 + 8 * (i + w.length + 1) + 2 * C + 20 := by
        intro i w w' r t0 s0
        have hw'_len : w'.length = w.length := xorPrefix_length S w
        let env0 : List Val := [Val.nat i, Val.bits w]
        let env1 : List Val := [Val.bits w', Val.nat i, Val.bits w]
        let env2 : List Val := [Val.nat i, Val.bits w', Val.nat i, Val.bits w]
        let env3 : List Val := [Val.bits r, Val.bits w', Val.nat i, Val.bits w]
        have hi_sz : i.size ≤ i := nat_size_le_self i
        have henv0 : Val.envBitSize env0 ≤ i + w.length + 2 := by
          simp only [env0, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
        have henv1 : Val.envBitSize env1 ≤ i + 2 * w.length + 3 := by
          simp only [env1, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
        have hstep1 := xorPrefixProg_bounded S 1 w env0 rfl
        have hshift := evalExpr_shift prog [Val.nat i, Val.bits w'] [Val.nat i, Val.bits w] []
        have hp_spec := hprog i w'
        have hr_len : r.length ≤ s0 := by
          have h1 := evalVal_bitSize_le_evalSpace prog [Val.nat i, Val.bits w']
          rw [hp_spec.1] at h1
          simp only [Val.bitSize] at h1
          dsimp only [r, s0]; omega
        have hstep2 : Bounded (.letIn (.var 1) (prog.shift 2 2)) env1 (.bits r)
            (t0 + i.size + 3) (s0 + 2 * i + 2 * w.length + 8) := by
          have hv : Bounded (.var 1) env1 (.nat i) (i.size + 2) (i + 2 * w.length + 6) :=
            (Bounded.var (env := env1) (k := 1) (v := .nat i) rfl).mono
              (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
          have hsh : Bounded (prog.shift 2 2) env2 (.bits r) t0 (s0 + i + w.length + 3) := by
            refine ⟨?_, ?_, ?_⟩
            · exact (hshift.1).trans hp_spec.1
            · exact le_of_eq hshift.2.1
            · exact Nat.le_trans hshift.2.2
                (by simp only [List.append_nil, Val.envBitSize, Val.bitSize, Nat.add_zero]; dsimp only [s0]; omega)
          exact (Bounded.letIn hv hsh).mono (by omega) (by omega)
        have hstep3 := (xorPrefixProg_bounded S 0 r env3 rfl).mono
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : r.length + 1 ≤ s0 + 1) 2))
          (by simp only [env3, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega :
            _ ≤ 5 * s0 + i + 2 * w.length + C + 6)
        have hfull := (Bounded.letIn hstep1 (Bounded.letIn hstep2 hstep3)).mono
          (by have hCeq : (8 * (S.length + 1) * (listBitSum S + 4) + 32) = C := rfl
              rw [hCeq]; omega : _ ≤ C * (w.length + 1) ^ 2 + t0 + C * (s0 + 1) ^ 2 + 2 * (i.size + w.length + 10))
          (by have hCeq : (8 * (S.length + 1) * (listBitSum S + 4) + 32) = C := rfl
              rw [hCeq]
              set B := 6 * s0 + 8 * (i + w.length + 1) + 2 * C + 20
              have hB2 : 2 ≤ B := by dsimp only [B]; omega
              have h1 : Val.envBitSize env0 + 4 * w.length + C ≤ B - 1 := by dsimp only [B]; omega
              have h2 : s0 + 2 * i + 2 * w.length + 8 ≤ B - 2 := by dsimp only [B]; omega
              have h3 : 5 * s0 + i + 2 * w.length + C + 6 ≤ B - 2 := by dsimp only [B]; omega
              have hm1 := max_le h2 h3
              have hm2 := max_le h1 (by omega : max (s0 + 2 * i + 2 * w.length + 8)
                (5 * s0 + i + 2 * w.length + C + 6) + 1 ≤ B - 1)
              omega :
            _ ≤ 6 * s0 + 8 * (i + w.length + 1) + 2 * C + 20)
        exact ⟨hfull.1, hfull.2.1, hfull.2.2⟩
      cases Δ with
      | p =>
        refine ⟨(C + 1) * (c + 1) ^ 2 + 20 * C + 40, 2 * dExp + 2, fun i w => ?_⟩
        obtain ⟨hv, ht, hs⟩ := heval_step i w
        have hB := (hprog i (xorPrefix S w)).2
        rw [xorPrefix_length] at hB
        set m := i + w.length
        set K := m + 1
        have hK1 : 1 ≤ K := Nat.succ_pos m
        have hK_le : ∀ a, a ≤ 2 * dExp + 2 → K ^ a ≤ K ^ (2 * dExp + 2) := fun a ha =>
          Nat.pow_le_pow_right hK1 ha
        have hKd : K ^ dExp ≤ K ^ (2 * dExp + 2) := hK_le dExp (by omega)
        have hK2d : (K ^ dExp) ^ 2 ≤ K ^ (2 * dExp + 2) := by
          rw [← Nat.pow_mul, Nat.mul_comm]; exact hK_le (2 * dExp) (by omega)
        have hK2 : K ^ 2 ≤ K ^ (2 * dExp + 2) := hK_le 2 (by omega)
        have hK1' : K ≤ K ^ (2 * dExp + 2) := by simpa using hK_le 1 (by omega)
        have h1' : 1 ≤ K ^ (2 * dExp + 2) := Nat.one_le_pow _ _ hK1
        set s0 := evalSpace prog [Val.nat i, Val.bits (xorPrefix S w)]
        set t0 := evalTime prog [Val.nat i, Val.bits (xorPrefix S w)]
        have hs0 : s0 ≤ c * K ^ dExp := hB.2
        have ht0 : t0 ≤ c * K ^ dExp := hB.1
        have hs0_sq : (s0 + 1) ^ 2 ≤ (c + 1) ^ 2 * K ^ (2 * dExp + 2) := by
          have h1 : s0 + 1 ≤ (c + 1) * K ^ dExp := by
            have : 1 ≤ K ^ dExp := Nat.one_le_pow _ _ hK1
            rw [Nat.add_mul, Nat.one_mul]; omega
          calc (s0 + 1) ^ 2 ≤ ((c + 1) * K ^ dExp) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = (c + 1) ^ 2 * (K ^ dExp) ^ 2 := Nat.mul_pow _ _ 2
            _ ≤ (c + 1) ^ 2 * K ^ (2 * dExp + 2) := Nat.mul_le_mul_left _ hK2d
        refine ⟨hv, ?_, ?_⟩
        · have hi_sz : i.size ≤ i := nat_size_le_self i
          have h1 : C * (w.length + 1) ^ 2 ≤ C * K ^ (2 * dExp + 2) :=
            Nat.mul_le_mul_left C (Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) hK2)
          have h2 : t0 ≤ (c + 1) ^ 2 * K ^ (2 * dExp + 2) := by
            have : c ≤ (c + 1) ^ 2 := by nlinarith
            exact Nat.le_trans ht0 (Nat.le_trans (Nat.mul_le_mul_right _ this) (Nat.mul_le_mul_left _ hKd))
          have h3 : C * (s0 + 1) ^ 2 ≤ C * (c + 1) ^ 2 * K ^ (2 * dExp + 2) := by
            calc _ ≤ C * ((c + 1) ^ 2 * K ^ (2 * dExp + 2)) := Nat.mul_le_mul_left C hs0_sq
              _ = C * (c + 1) ^ 2 * K ^ (2 * dExp + 2) := by ring
          have h4 : 2 * (i.size + w.length + 10) ≤ 20 * K ^ (2 * dExp + 2) := by omega
          have hsum : C * K ^ (2 * dExp + 2) + (c + 1) ^ 2 * K ^ (2 * dExp + 2) +
              C * (c + 1) ^ 2 * K ^ (2 * dExp + 2) + 20 * K ^ (2 * dExp + 2) ≤
              ((C + 1) * (c + 1) ^ 2 + 20 * C + 40) * K ^ (2 * dExp + 2) := by
            have : C + (c + 1) ^ 2 + C * (c + 1) ^ 2 + 20 ≤ (C + 1) * (c + 1) ^ 2 + 20 * C + 40 := by ring_nf; omega
            calc _ = (C + (c + 1) ^ 2 + C * (c + 1) ^ 2 + 20) * K ^ (2 * dExp + 2) := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ this
          have htot : C * (w.length + 1) ^ 2 + t0 + C * (s0 + 1) ^ 2 + 2 * (i.size + w.length + 10) ≤
              ((C + 1) * (c + 1) ^ 2 + 20 * C + 40) * K ^ (2 * dExp + 2) :=
            Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) hsum
          exact Nat.le_trans ht htot
        · have h1 : 6 * s0 ≤ 6 * (c + 1) ^ 2 * K ^ (2 * dExp + 2) := by
            have : c ≤ (c + 1) ^ 2 := by nlinarith
            have : s0 ≤ (c + 1) ^ 2 * K ^ (2 * dExp + 2) :=
              Nat.le_trans hs0 (Nat.le_trans (Nat.mul_le_mul_right _ this) (Nat.mul_le_mul_left _ hKd))
            calc 6 * s0 ≤ 6 * ((c + 1) ^ 2 * K ^ (2 * dExp + 2)) := Nat.mul_le_mul_left 6 this
              _ = 6 * (c + 1) ^ 2 * K ^ (2 * dExp + 2) := by ring
          have h2 : 8 * K + 2 * C + 20 ≤ (2 * C + 28) * K ^ (2 * dExp + 2) := by
            have := Nat.mul_le_mul_left (2 * C + 20) h1'
            nlinarith
          have h3 : 6 * (c + 1) ^ 2 + (2 * C + 28) ≤ (C + 1) * (c + 1) ^ 2 + 20 * C + 40 := by
            have hC6 : 6 ≤ C + 1 := by dsimp only [C]; omega
            have := Nat.mul_le_mul_right ((c + 1) ^ 2) hC6; omega
          have h4 : 6 * (c + 1) ^ 2 * K ^ (2 * dExp + 2) + (2 * C + 28) * K ^ (2 * dExp + 2) ≤
              ((C + 1) * (c + 1) ^ 2 + 20 * C + 40) * K ^ (2 * dExp + 2) := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h3
          have hs' : 6 * s0 + 8 * (i + w.length + 1) + 2 * C + 20 = 6 * s0 + (8 * K + 2 * C + 20) := by
            dsimp only [K, m]; omega
          exact Nat.le_trans hs (by rw [hs']; exact Nat.le_trans (Nat.add_le_add h1 h2) h4)
      | p2 =>
        refine ⟨2 * c + 2 * C + 20, max dExp 1, fun i w => ?_⟩
        obtain ⟨hv, ht, hs⟩ := heval_step i w
        have hB := (hprog i (xorPrefix S w)).2
        rw [xorPrefix_length] at hB
        exact ⟨hv, xorFinset_meager_p2_bound c dExp C i w.length _ _ _ _ hB ht hs⟩
      | pspace =>
        refine ⟨6 * c + 2 * C + 28, max dExp 1, fun i w => ?_⟩
        obtain ⟨hv, _, hs⟩ := heval_step i w
        have hB := (hprog i (xorPrefix S w)).2
        rw [xorPrefix_length] at hB
        set K := i + w.length + 1
        have hK1 : 1 ≤ K := Nat.succ_pos _
        have hKd : K ^ dExp ≤ K ^ max dExp 1 := Nat.pow_le_pow_right hK1 (le_max_left _ _)
        have hK1d : K ≤ K ^ max dExp 1 := Nat.le_self_pow (by omega) K
        have h1d : 1 ≤ K ^ max dExp 1 := Nat.one_le_pow _ _ hK1
        refine ⟨hv, ?_⟩
        dsimp only [ResourceBound.Bounds] at hB ⊢
        have h1 : 6 * evalSpace prog [Val.nat i, Val.bits (xorPrefix S w)] ≤ 6 * c * K ^ max dExp 1 := by
          calc _ ≤ 6 * (c * K ^ dExp) := Nat.mul_le_mul_left 6 hB
            _ = 6 * c * K ^ dExp := by ring
            _ ≤ 6 * c * K ^ max dExp 1 := Nat.mul_le_mul_left _ hKd
        have h2 : 8 * K + 2 * C + 20 ≤ (2 * C + 28) * K ^ max dExp 1 := by nlinarith
        have h3 : (6 * c + 2 * C + 28) * K ^ max dExp 1 =
            6 * c * K ^ max dExp 1 + (2 * C + 28) * K ^ max dExp 1 := by ring
        exact Nat.le_trans hs (by rw [h3]; omega)
    rcases hbound with ⟨c', d', hb⟩
    exact ⟨prog', c', d', hb⟩
  · intro B hB
    rcases hB with ⟨A, hA, rfl⟩
    rcases hcov A hA with ⟨i, hi⟩
    exact ⟨i, ⟨A, hi, rfl⟩⟩
  · intro i w B hB hExt
    rcases hB with ⟨A, hA, rfl⟩
    have hExt' : Extends (h i (xorPrefix S w)) A := by
      have := (extends_xorPrefix_iff S (h i (xorPrefix S w)) (xorFinset S A)).mp hExt
      rwa [xorFinset_involution] at this
    exact havoid i (xorPrefix S w) A hA hExt'

/-- **Sharpness Contrast 3B (`lutz90_finite_mod_invariance_measure_zero`):**
Flipping any finite set of bit positions `S : List Nat` preserves `IsMeasureZero Δ` across every
resource class `Δ ∈ {p, p2, pspace}`. -/
theorem lutz90_finite_mod_invariance_measure_zero (Δ : ResourceBound) (S : List Nat) {X : Set CantorSeq}
    (hX : IsMeasureZero Δ X) : IsMeasureZero Δ (xorFinsetSet S X) := by
  rcases hX with ⟨d, ⟨prog, c, dExp, hprog⟩, hsuc⟩
  let d' : Martingale :=
    { d := fun w => d.d (xorPrefix S w)
      nonneg := fun w => d.nonneg (xorPrefix S w)
      conservation := fun w => by
        rw [xorPrefix_snoc, xorPrefix_snoc]
        by_cases hmem : w.length ∈ S
        · simp only [hmem, ↓reduceIte, Bool.not_false, Bool.not_true]
          rw [add_comm]
          exact d.conservation (xorPrefix S w)
        · simp only [hmem, ↓reduceIte]
          exact d.conservation (xorPrefix S w) }
  let prog' : ResExpr := .letIn (xorPrefixProg S 0) (prog.shift 1 1)
  set C := 8 * (S.length + 1) * (listBitSum S + 4) + 32
  obtain ⟨c', dExp', hpoly⟩ := resourceBound_add_poly Δ c dExp (C + 8)
  refine ⟨d', ⟨prog', c', dExp', fun w => ?_⟩, ?_⟩
  · set w' := xorPrefix S w
    have hw'_len : w'.length = w.length := xorPrefix_length S w
    have hstep1 := xorPrefixProg_bounded S 0 w [Val.bits w] rfl
    have hshift := evalExpr_shift prog [Val.bits w'] [Val.bits w] []
    have hp_spec := hprog w'
    have hfull : Bounded prog' [Val.bits w] (.rat (d.d w'))
        (C * (w.length + 1) ^ 2 + evalTime prog [Val.bits w'] + 1)
        (max (w.length + 1 + 4 * w.length + C) (evalSpace prog [Val.bits w'] + w.length + 1) + 1) := by
      have h1 : Bounded (xorPrefixProg S 0) [Val.bits w] (.bits w')
          (C * (w.length + 1) ^ 2) (w.length + 1 + 4 * w.length + C) := by
        simpa [Val.envBitSize, Val.bitSize] using hstep1
      have h2 : Bounded (prog.shift 1 1) [Val.bits w', Val.bits w] (.rat (d.d w'))
          (evalTime prog [Val.bits w']) (evalSpace prog [Val.bits w'] + w.length + 1) :=
        ⟨(hshift.1).trans hp_spec.1, le_of_eq hshift.2.1,
          Nat.le_trans hshift.2.2 (by simp only [List.append_nil, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega)⟩
      exact Bounded.letIn h1 h2
    refine ⟨hfull.1, ?_⟩
    have hB := hp_spec.2
    rw [hw'_len] at hB
    exact hpoly w.length (evalTime prog [Val.bits w']) (evalSpace prog [Val.bits w'])
      (evalTime prog' [Val.bits w]) (evalSpace prog' [Val.bits w]) hB
      (by have ht : evalTime prog' [Val.bits w] ≤ C * (w.length + 1) ^ 2 + evalTime prog [Val.bits w'] + 1 :=
            hfull.2.1
          have hsq : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have h8sq : 8 ≤ 8 * (w.length + 1) ^ 2 := Nat.le_mul_of_pos_right 8 hsq
          have hadd : (C + 8) * (w.length + 1) ^ 2 = C * (w.length + 1) ^ 2 + 8 * (w.length + 1) ^ 2 :=
            Nat.add_mul C 8 ((w.length + 1) ^ 2)
          omega)
      (by have hs := hfull.2.2
          set B := evalSpace prog [Val.bits w'] + (C + 8) * (w.length + 1) + (C + 8)
          have h1 : w.length + 1 + 4 * w.length + C + 1 ≤ B := by
            have : 5 * (w.length + 1) ≤ (C + 8) * (w.length + 1) := Nat.mul_le_mul_right _ (by omega)
            dsimp only [B]; omega
          have h2 : evalSpace prog [Val.bits w'] + w.length + 1 + 1 ≤ B := by
            have : w.length + 1 ≤ (C + 8) * (w.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
            dsimp only [B]; omega
          have hm : max (w.length + 1 + 4 * w.length + C) (evalSpace prog [Val.bits w'] + w.length + 1) + 1 ≤ B := by
            cases le_total (w.length + 1 + 4 * w.length + C) (evalSpace prog [Val.bits w'] + w.length + 1) <;>
              simp_all
          exact Nat.le_trans hs hm)
  · intro B hB M
    rcases hB with ⟨A, hA, rfl⟩
    obtain ⟨m, hm⟩ := hsuc A hA M
    refine ⟨m, ?_⟩
    dsimp only [d']
    rw [charPrefix_xorFinset, xorPrefix_involution]
    exact hm

/-! ## Section 4: Five Pure `by decide` Executable Witnesses -/

/-- **Witness 1 (`witness_baire_three_stage_diagonal`):**
Concrete 3-stage Banach–Mazur / Baire diagonal extension
`[] ⊊ [true] ⊊ [true, false] ⊊ [true, false, true]` avoiding the 3 concrete cylinder traps
`[false]`, `[true, true]`, and `[true, false, false]`. -/
theorem witness_baire_three_stage_diagonal :
    let h : Nat → Prefix → Prefix := fun i w =>
      match i with
      | 0 => w ++ [true]
      | 1 => w ++ [false]
      | _ => w ++ [true]
    diagPrefix h 0 = [] ∧
    diagPrefix h 1 = [true] ∧
    diagPrefix h 2 = [true, false] ∧
    diagPrefix h 3 = [true, false, true] ∧
    isPrefixBool [false] (diagPrefix h 1) = false ∧
    isPrefixBool [true, true] (diagPrefix h 2) = false ∧
    isPrefixBool [true, false, false] (diagPrefix h 3) = false := by
  decide

/-- **Witness 2 (`witness_martingale_conservation_three_bit`):**
Exact pure-`ℚ` martingale conservation `2 * d w = d (w ++ [false]) + d (w ++ [true])` verified
via cross-multiplied numerator/denominator pairs `(num w, den w) = (3^{#false(w)}, 2^{|w|})`
across all 7 prefixes of length `≤ 2` for the `(3/2, 1/2)` `SPARSE` martingale. -/
theorem witness_martingale_conservation_three_bit :
    let num : Prefix → Nat := fun w => 3 ^ w.count false
    let den : Prefix → Nat := fun w => 2 ^ w.length
    let prefixes : List Prefix :=
      [[], [false], [true], [false, false], [false, true], [true, false], [true, true]]
    prefixes.all (fun w =>
      let n0 := num (w ++ [false])
      let d0 := den (w ++ [false])
      let n1 := num (w ++ [true])
      let d1 := den (w ++ [true])
      decide (2 * num w * d0 * d1 = (n0 * d1 + n1 * d0) * den w)) = true ∧
    num [false, false, false] = 27 ∧ den [false, false, false] = 8 := by
  decide

/-- **Witness 3 (`witness_sparse_slice3_avoidance`):**
On length slice `n = 3` (`2^3 = 8` strings at indices `7..14`), padding with `true` sets all `8`
bits of slice `3` to `true`, strictly defeating density bound `3` (`8 > 3`). -/
theorem witness_sparse_slice3_avoidance :
    let w := List.replicate (sliceStart 3) false ++ List.replicate (2 ^ 3) true
    w.length = sliceStart 4 ∧
    ((List.range (2 ^ 3)).filter (fun j => w.getD (sliceStart 3 + j) false)).length = 8 ∧
    8 > 3 := by
  decide

/-- **Witness 4 (`witness_mzero_vs_mone_fin8_separation`):**
On length slice `n = 3` (`Fin 8`), `mZeroComp 3` reaches `256 = 2^8` on an all-`false` block,
whereas flipping any single bit `j : Fin 8` to `true` collapses `mZeroComp 3` to `0`. -/
theorem witness_mzero_vs_mone_fin8_separation :
    let zeros := List.replicate (sliceStart 3) false ++ List.replicate 8 false
    mZeroComp 3 zeros = 256 ∧
    (List.finRange 8).all (fun j : Fin 8 =>
      let flipped := zeros.set (sliceStart 3 + j.val) true
      decide (mZeroComp 3 flipped = 0)) = true := by
  decide

/-- **Witness 5 (`witness_b2_xor_circuit_roundtrip`):**
Mixed-radix encoding and evaluation `evalB2Code` on a concrete 2-input, 1-gate `B_2` XOR circuit
reproduces `Bool.xor` identically across all 4 input pairs in `Bool × Bool`. -/
theorem witness_b2_xor_circuit_roundtrip :
    let W := 2 + 1
    let g : NearMaxCircuitAndLinearBounds.B2Gate :=
      ⟨NearMaxCircuitAndLinearBounds.B2Op.xorOp, 0, 1⟩
    let o : NearMaxCircuitAndLinearBounds.B2Out := .wire 2 false
    let idx := encodeB2Out o + (2 * W + 2) * encodeB2Gates W [g]
    idx < circuitCount 2 1 ∧
    evalB2Code 2 1 idx [false, false] = false ∧
    evalB2Code 2 1 idx [false, true] = true ∧
    evalB2Code 2 1 idx [true, false] = true ∧
    evalB2Code 2 1 idx [true, true] = false := by
  decide

end PNP.Lutz90SharpnessAndWitnessTheorem
