/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0
-/

import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Kummer (1992) Cardinality Enumerators, Consistency Trees, and Base Theorems

Reference:
  Martin Kummer (1992), "A proof of Beigel's cardinality conjecture",
  *The Journal of Symbolic Logic* 57(2):677-681 (June 1992),
  `doi:10.2307/2275299`.

This module establishes the concrete computability foundation for Martin Kummer's
1992 resolution of Richard Beigel's cardinality conjecture, grounded directly in
Mathlib's `Computable`, `ComputablePred`, `REPred`, and `Nat.Partrec.Code` with
zero abstract computability axioms:

1. **Computability combinators & domain enumeration:** Concrete `Computable` and
   `REPred` closure lemmas (`ite`, bounded quantifiers, list combinators,
   finite-modification stability, strictly increasing computable enumerations of
   infinite computable subsets, and injective enumerations of infinite r.e. subsets).
2. **Cardinality functions & enumerators:** The exact cardinality function
   `cardA A xs` on pairwise-distinct `n`-tuples, step-indexed r.e. cardinality
   enumerators `CardEnumRE n A` (proved equivalent to `REPred`-based enumerators
   via `Nat.Partrec.Code.evaln`), total computable cardinality enumerators
   `CardEnumTotal n A`, and total cardinality excluders `CardExclTotal n A`, with
   exact equivalence `cardEnumTotal_iff_cardExclTotal` and complement duality.
3. **Computable binary consistency trees & König's Lemma:** Prefix-closed
   computable binary trees `exclTree` and `reTree`, exact König compactness
   (`konig_compactness_avoidance`), and isolated-path decidability.
4. **Foundational cardinality theorems:**
   - Base case `n = 1` (`cardEnumRE_one_computable`),
   - Full all-`n` r.e. cardinality theorem for all r.e. and co-r.e. sets
     (`kummer92_re_set_cardinality_theorem`, `kummer92_core_set_cardinality_theorem`),
   - Owings's (1989) full r.e. `n = 2` theorem for arbitrary sets
     (`owings89_cardEnumRE_two_computable`).
-/

namespace PNP.Kummer92CardEnumAndTreeCore

open Encodable

/-! ## Section 1: Concrete `Computable` and `REPred` Combinators -/

/-- Evaluates a conditional between two computable functions using a computable Boolean guard. -/
theorem computable_ite_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β}
    (hc : Computable c) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if c a = true then f a else g a) :=
  (hc.cond hf hg).of_eq fun a => by cases c a <;> rfl

/-- Boolean negation preserves computability. -/
theorem computable_bnot {α : Type*} [Primcodable α] {f : α → Bool} (hf : Computable f) :
    Computable (fun a => !f a) :=
  Primrec.not.to_comp.comp hf

/-- Boolean conjunction of two computable predicates is computable. -/
theorem computable_band {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a && g a) :=
  Primrec.and.to_comp.comp hf hg

/-- Boolean disjunction of two computable predicates is computable. -/
theorem computable_bor {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a || g a) :=
  Primrec.or.to_comp.comp hf hg

/-- Decidable equality on any `Primcodable` type is computable. -/
theorem computable_beq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) := by
  have heq : Computable (fun a => decide (encode (f a) = encode (g a))) :=
    (PrimrecPred.decide (p := fun p : ℕ × ℕ => p.1 = p.2) Primrec.eq).to_comp.comp
      ((Computable.encode.comp hf).pair (Computable.encode.comp hg))
  exact heq.of_eq fun a => by simp [Encodable.encode_inj]

/-- Decidable `≤` on `ℕ` is computable for computable operands. -/
theorem computable_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a ≤ g a)) :=
  (PrimrecPred.decide (p := fun p : ℕ × ℕ => p.1 ≤ p.2) Primrec.nat_le).to_comp.comp (hf.pair hg)

/-- Decidable `<` on `ℕ` is computable for computable operands. -/
theorem computable_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a < g a)) :=
  (PrimrecPred.decide (p := fun p : ℕ × ℕ => p.1 < p.2) Primrec.nat_lt).to_comp.comp (hf.pair hg)

/-- Addition of two computable `ℕ`-valued functions is computable. -/
theorem computable_add {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a + g a) :=
  Primrec.nat_add.to_comp.comp hf hg

/-- Truncated subtraction of two computable `ℕ`-valued functions is computable. -/
theorem computable_sub {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a - g a) :=
  Primrec.nat_sub.to_comp.comp hf hg

/-- Multiplication of two computable `ℕ`-valued functions is computable. -/
theorem computable_mul {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a * g a) :=
  Primrec.nat_mul.to_comp.comp hf hg

/-- Bounded universal check over `0, …, bound - 1`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allBelow p k && p k

/-- `allBelow p m = true` iff `p k = true` for all `k < m`. -/
theorem allBelow_eq_true (p : ℕ → Bool) (m : ℕ) :
    allBelow p m = true ↔ ∀ k < m, p k = true := by
  induction m with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact h1 j hlt
      · exact h2
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩

/-- Bounded existential check over `0, …, bound - 1`. -/
def anyBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => anyBelow p k || p k

/-- `anyBelow p m = true` iff `p k = true` for some `k < m`. -/
theorem anyBelow_eq_true (p : ℕ → Bool) (m : ℕ) :
    anyBelow p m = true ↔ ∃ k < m, p k = true := by
  induction m with
  | zero => simp [anyBelow]
  | succ k ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, hp⟩ | hp)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩
      · exact ⟨k, Nat.lt_succ_self k, hp⟩
    · rintro ⟨j, hj, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inl ⟨j, hlt, hp⟩
      · exact Or.inr hp

/-- `allBelow` is computable when its uncurried predicate and bound are computable. -/
theorem computable_allBelow {α : Type*} [Primcodable α] {p : α × ℕ → Bool} {m : α → ℕ}
    (hp : Computable p) (hm : Computable m) :
    Computable (fun a => allBelow (fun k => p (a, k)) (m a)) := by
  have hstep : Computable₂ (fun (a : α) (q : ℕ × Bool) => q.2 && p (a, q.1)) :=
    computable_band (Computable.snd.comp Computable.snd)
      (hp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
  exact (Computable.nat_rec hm (Computable.const true) hstep).of_eq fun a => by
    induction m a with
    | zero => rfl
    | succ k ih => simpa [allBelow] using congrArg (· && p (a, k)) ih

/-- `anyBelow` is computable when its uncurried predicate and bound are computable. -/
theorem computable_anyBelow {α : Type*} [Primcodable α] {p : α × ℕ → Bool} {m : α → ℕ}
    (hp : Computable p) (hm : Computable m) :
    Computable (fun a => anyBelow (fun k => p (a, k)) (m a)) := by
  have hstep : Computable₂ (fun (a : α) (q : ℕ × Bool) => q.2 || p (a, q.1)) :=
    computable_bor (Computable.snd.comp Computable.snd)
      (hp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
  exact (Computable.nat_rec hm (Computable.const false) hstep).of_eq fun a => by
    induction m a with
    | zero => rfl
    | succ k ih => simpa [anyBelow] using congrArg (· || p (a, k)) ih

/-- Applies a function `g` inside `Option`, falling back to `d` on `none`. -/
def optElim {β γ : Type*} (o : Option β) (d : γ) (g : β → γ) : γ :=
  match o with
  | none => d
  | some b => g b

/-- `optElim` is computable when its option, default, and branch function are computable. -/
theorem computable_optElim {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {o : α → Option β} {d : α → γ} {g : α × β → γ}
    (ho : Computable o) (hd : Computable d) (hg : Computable g) :
    Computable (fun a => optElim (o a) (d a) (fun b => g (a, b))) :=
  (Computable.option_casesOn ho hd hg.to₂).of_eq fun a => by cases o a <;> rfl

/-- `List.all` is computable when the list producer and uncurried predicate are computable. -/
theorem computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool}
    (hl : Computable l) (hp : Computable p) :
    Computable (fun a => (l a).all (fun b => p (a, b))) := by
  have hidx : Computable (fun q : α × ℕ =>
      optElim ((l q.1)[q.2]?) true (fun b => p (q.1, b))) :=
    computable_optElim
      (Computable.list_getElem?.comp (hl.comp Computable.fst) Computable.snd)
      (Computable.const true)
      (hp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
  have hall := computable_allBelow hidx (Computable.list_length.comp hl)
  refine hall.of_eq fun a => ?_
  apply Bool.eq_iff_iff.mpr
  rw [allBelow_eq_true, List.all_eq_true]
  constructor
  · intro h b hb
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    have := h i hi
    simpa [optElim, List.getElem?_eq_getElem hi] using this
  · intro h i hi
    simpa [optElim, List.getElem?_eq_getElem hi] using h ((l a)[i]) (List.getElem_mem hi)

/-- `List.any` is computable when the list producer and uncurried predicate are computable. -/
theorem computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool}
    (hl : Computable l) (hp : Computable p) :
    Computable (fun a => (l a).any (fun b => p (a, b))) := by
  have hidx : Computable (fun q : α × ℕ =>
      optElim ((l q.1)[q.2]?) false (fun b => p (q.1, b))) :=
    computable_optElim
      (Computable.list_getElem?.comp (hl.comp Computable.fst) Computable.snd)
      (Computable.const false)
      (hp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
  have hany := computable_anyBelow hidx (Computable.list_length.comp hl)
  refine hany.of_eq fun a => ?_
  apply Bool.eq_iff_iff.mpr
  rw [anyBelow_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hpi⟩
    exact ⟨(l a)[i], List.getElem_mem hi, by simpa [optElim, List.getElem?_eq_getElem hi] using hpi⟩
  · rintro ⟨b, hb, hpb⟩
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simpa [optElim, List.getElem?_eq_getElem hi] using hpb⟩

/-- `List.map` is computable when the list producer and uncurried function are computable. -/
theorem computable_list_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α × β → γ}
    (hl : Computable l) (hf : Computable f) :
    Computable (fun a => (l a).map (fun b => f (a, b))) := by
  have hstep : Computable (fun q : α × (ℕ × List γ) =>
      optElim ((l q.1)[q.2.1]?) q.2.2 (fun b => q.2.2 ++ [f (q.1, b)])) :=
    computable_optElim
      (Computable.list_getElem?.comp (hl.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (Computable.list_concat.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)))
  have hrec := Computable.nat_rec (Computable.list_length.comp hl) (Computable.const ([] : List γ))
    hstep.to₂
  refine hrec.of_eq fun a => ?_
  have htake : ∀ k ≤ (l a).length,
      Nat.rec ([] : List γ)
        (fun i ih => optElim ((l a)[i]?) ih (fun b => ih ++ [f (a, b)])) k =
      ((l a).take k).map (fun b => f (a, b)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      have hj : j < (l a).length := Nat.lt_of_succ_le hk
      change optElim ((l a)[j]?)
          (Nat.rec ([] : List γ) (fun i ih => optElim ((l a)[i]?) ih (fun b => ih ++ [f (a, b)])) j)
          (fun b => Nat.rec ([] : List γ) (fun i ih => optElim ((l a)[i]?) ih (fun b => ih ++ [f (a, b)])) j ++
            [f (a, b)]) =
        ((l a).take (j + 1)).map (fun b => f (a, b))
      rw [ih (Nat.le_of_lt hj), List.getElem?_eq_getElem hj, List.take_succ_eq_append_getElem hj,
        List.map_append]
      rfl
  simpa using htake (l a).length (Nat.le_refl _)

/-- `List.filter` is computable when the list producer and uncurried predicate are computable. -/
theorem computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool}
    (hl : Computable l) (hp : Computable p) :
    Computable (fun a => (l a).filter (fun b => p (a, b))) := by
  have hstep : Computable (fun q : α × (ℕ × List β) =>
      optElim ((l q.1)[q.2.1]?) q.2.2
        (fun b => if p (q.1, b) = true then q.2.2 ++ [b] else q.2.2)) :=
    computable_optElim
      (Computable.list_getElem?.comp (hl.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (computable_ite_bool
        (hp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.list_concat.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst))
          Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hrec := Computable.nat_rec (Computable.list_length.comp hl) (Computable.const ([] : List β))
    hstep.to₂
  refine hrec.of_eq fun a => ?_
  have htake : ∀ k ≤ (l a).length,
      Nat.rec ([] : List β)
        (fun i ih => optElim ((l a)[i]?) ih
          (fun b => if p (a, b) = true then ih ++ [b] else ih)) k =
      ((l a).take k).filter (fun b => p (a, b)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      have hj : j < (l a).length := Nat.lt_of_succ_le hk
      change optElim ((l a)[j]?)
          (Nat.rec ([] : List β) (fun i ih => optElim ((l a)[i]?) ih
            (fun b => if p (a, b) = true then ih ++ [b] else ih)) j)
          (fun b => if p (a, b) = true then
            Nat.rec ([] : List β) (fun i ih => optElim ((l a)[i]?) ih
              (fun b => if p (a, b) = true then ih ++ [b] else ih)) j ++ [b]
            else Nat.rec ([] : List β) (fun i ih => optElim ((l a)[i]?) ih
              (fun b => if p (a, b) = true then ih ++ [b] else ih)) j) =
        ((l a).take (j + 1)).filter (fun b => p (a, b))
      rw [ih (Nat.le_of_lt hj)]
      simp only [optElim, List.getElem?_eq_getElem hj, List.take_succ_eq_append_getElem hj,
        List.filter_append]
      cases hpb : p (a, (l a)[j]) <;> simp [hpb]
  simpa using htake (l a).length (Nat.le_refl _)

/-- `List.elem` is computable on any `Primcodable` type with decidable equality. -/
theorem computable_list_mem {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {x : α → β} {l : α → List β} (hx : Computable x) (hl : Computable l) :
    Computable (fun a => decide (x a ∈ l a)) := by
  have hp : Computable (fun q : α × β => decide (x q.1 = q.2)) :=
    computable_beq (hx.comp Computable.fst) Computable.snd
  have hany := computable_list_any hl hp
  exact hany.of_eq fun a => by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, decide_eq_true_eq]
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨b, hb, heq⟩ => heq ▸ hb, fun hmem => ⟨x a, hmem, rfl⟩⟩

/-- `List.getD` is computable when the list, index, and default are computable. -/
theorem computable_list_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {i : α → ℕ} {d : α → β}
    (hl : Computable l) (hi : Computable i) (hd : Computable d) :
    Computable (fun a => (l a).getD (i a) (d a)) :=
  (Computable.option_getD (Computable.list_getElem?.comp hl hi) hd).of_eq fun a => by
    simp [List.getD_eq_getElem?_getD]

/-- If `f : α × ℕ → Bool` is computable, then `fun a => ∃ s, f (a, s) = true` is `REPred`. -/
theorem rePred_exists_computable {α : Type*} [Primcodable α] {f : α × ℕ → Bool}
    (hf : Computable f) :
    REPred (fun a => ∃ s : ℕ, f (a, s) = true) := by
  have hr : Partrec (fun a => Nat.rfind (fun s => (Part.some (f (a, s)) : Part Bool))) :=
    Partrec.rfind hf.partrec.to₂
  refine hr.dom_re.of_eq fun a => ?_
  have hdom : (Nat.rfind (fun s => (Part.some (f (a, s)) : Part Bool))).Dom ↔
      ∃ s, true ∈ (Part.some (f (a, s)) : Part Bool) ∧
        ∀ m < s, (Part.some (f (a, m)) : Part Bool).Dom :=
    Nat.rfind_dom (p := fun s => Part.some (f (a, s)))
  rw [hdom]
  constructor
  · rintro ⟨s, hs, _⟩
    exact ⟨s, (Part.mem_some_iff.mp hs).symm⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, Part.mem_some_iff.mpr hs.symm, fun _ _ => Part.some_dom _⟩

/-- Every `REPred` predicate admits a computable step-indexed Boolean witness verifier. -/
theorem rePred_iff_exists_computable {α : Type*} [Primcodable α] {p : α → Prop} :
    REPred p ↔ ∃ f : α × ℕ → Bool,
      Computable f ∧ ∀ a, p a ↔ ∃ s, f (a, s) = true := by
  constructor
  · intro hp
    have hnat : Nat.Partrec (fun n =>
        Part.bind (decode₂ α n) fun a =>
          (Part.assert (p a) fun _ => Part.some ()).map encode) :=
      Partrec.bind_decode₂_iff.mp hp
    rcases Nat.Partrec.Code.exists_code.mp hnat with ⟨c, hc⟩
    refine ⟨fun q => (Nat.Partrec.Code.evaln q.2 c (encode q.1)).isSome, ?_, ?_⟩
    · exact Primrec.option_isSome.to_comp.comp
        (Nat.Partrec.Code.primrec_evaln.to_comp.comp
          ((Computable.snd.pair (Computable.const c)).pair
            (Computable.encode.comp Computable.fst)))
    · intro a
      have hdom : (Nat.Partrec.Code.eval c (encode a)).Dom ↔ p a := by
        rw [hc]
        simp [Part.dom_iff_mem]
      rw [← hdom, Part.dom_iff_mem]
      constructor
      · rintro ⟨v, hv⟩
        rcases Nat.Partrec.Code.evaln_complete.mp hv with ⟨s, hs⟩
        exact ⟨s, by simp [Option.mem_def.mp hs]⟩
      · rintro ⟨s, hs⟩
        cases he : Nat.Partrec.Code.evaln s c (encode a) with
        | none => simp [he] at hs
        | some v => exact ⟨v, Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr he)⟩
  · rintro ⟨f, hf, hiff⟩
    exact (rePred_exists_computable hf).of_eq fun a => (hiff a).symm

/-- Conjunction of two `REPred` predicates is `REPred`. -/
theorem rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∧ q a) := by
  rcases rePred_iff_exists_computable.mp hp with ⟨fp, hfp, hp_iff⟩
  rcases rePred_iff_exists_computable.mp hq with ⟨fq, hfq, hq_iff⟩
  refine rePred_iff_exists_computable.mpr
    ⟨fun q => anyBelow (fun s => fp (q.1, s)) (q.2 + 1) &&
              anyBelow (fun s => fq (q.1, s)) (q.2 + 1), ?_, ?_⟩
  · exact computable_band
      (computable_anyBelow (hfp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.succ.comp Computable.snd))
      (computable_anyBelow (hfq.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.succ.comp Computable.snd))
  · intro a
    rw [hp_iff, hq_iff]
    constructor
    · rintro ⟨⟨s1, h1⟩, ⟨s2, h2⟩⟩
      refine ⟨max s1 s2, ?_⟩
      rw [Bool.and_eq_true, anyBelow_eq_true, anyBelow_eq_true]
      exact ⟨⟨s1, Nat.lt_succ_of_le (le_max_left _ _), h1⟩,
             ⟨s2, Nat.lt_succ_of_le (le_max_right _ _), h2⟩⟩
    · rintro ⟨s, hs⟩
      rw [Bool.and_eq_true, anyBelow_eq_true, anyBelow_eq_true] at hs
      rcases hs with ⟨⟨s1, _, h1⟩, ⟨s2, _, h2⟩⟩
      exact ⟨⟨s1, h1⟩, ⟨s2, h2⟩⟩

/-- Disjunction of two `REPred` predicates is `REPred`. -/
theorem rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∨ q a) := by
  rcases rePred_iff_exists_computable.mp hp with ⟨fp, hfp, hp_iff⟩
  rcases rePred_iff_exists_computable.mp hq with ⟨fq, hfq, hq_iff⟩
  refine rePred_iff_exists_computable.mpr ⟨fun q => fp q || fq q, ?_, ?_⟩
  · exact computable_bor hfp hfq
  · intro a
    rw [hp_iff, hq_iff]
    constructor
    · rintro (⟨s, h⟩ | ⟨s, h⟩)
      · exact ⟨s, by simp [h]⟩
      · exact ⟨s, by simp [h]⟩
    · rintro ⟨s, hs⟩
      rcases Bool.or_eq_true_iff.mp hs with h | h
      · exact Or.inl ⟨s, h⟩
      · exact Or.inr ⟨s, h⟩

/-- Existential projection over `ℕ` preserves `REPred`. -/
theorem rePred_exists_nat {α : Type*} [Primcodable α] {p : α × ℕ → Prop}
    (hp : REPred p) : REPred (fun a => ∃ k : ℕ, p (a, k)) := by
  rcases rePred_iff_exists_computable.mp hp with ⟨f, hf, hiff⟩
  refine rePred_iff_exists_computable.mpr
    ⟨fun q => f ((q.1, q.2.unpair.1), q.2.unpair.2), ?_, ?_⟩
  · exact hf.comp
      ((Computable.fst.pair (Computable.fst.comp (Computable.unpair.comp Computable.snd))).pair
        (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  · intro a
    constructor
    · rintro ⟨k, hk⟩
      rcases (hiff (a, k)).mp hk with ⟨s, hs⟩
      exact ⟨Nat.pair k s, by simpa [Nat.unpair_pair] using hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨s.unpair.1, (hiff (a, s.unpair.1)).mpr ⟨s.unpair.2, hs⟩⟩

/-- Composition of an `REPred` predicate with a computable function is `REPred`. -/
theorem rePred_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop} {g : α → β}
    (hp : REPred p) (hg : Computable g) : REPred (fun a => p (g a)) := by
  rcases rePred_iff_exists_computable.mp hp with ⟨f, hf, hiff⟩
  exact rePred_iff_exists_computable.mpr
    ⟨fun q => f (g q.1, q.2),
      hf.comp ((hg.comp Computable.fst).pair Computable.snd),
      fun a => hiff (g a)⟩

/-- Post's theorem specialized to `A : ℕ → Bool`: if both `A = true` and `A = false` are `REPred`,
then `A` is `Computable`. -/
theorem computable_of_re_and_core (A : ℕ → Bool)
    (hpos : REPred (fun x => A x = true)) (hneg : REPred (fun x => A x = false)) :
    Computable A := by
  have hcp : ComputablePred (fun x => A x = true) :=
    ComputablePred.computable_iff_re_compl_re.mpr
      ⟨hpos, hneg.of_eq fun x => by cases A x <;> simp⟩
  exact hcp.decide.of_eq fun x => by cases A x <;> rfl

/-- Modifying a computable Boolean function at a single point preserves computability. -/
theorem computable_update_single {A B : ℕ → Bool} (hA : Computable A) (x₀ : ℕ)
    (hdiff : ∀ x, x ≠ x₀ → B x = A x) : Computable B := by
  have hcomp : Computable (fun x => if decide (x = x₀) = true then B x₀ else A x) :=
    computable_ite_bool (computable_beq Computable.id (Computable.const x₀))
      (Computable.const (B x₀)) hA
  exact hcomp.of_eq fun x => by
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [hx, hdiff x hx]

/-- Modifying a computable Boolean function on any finite list of inputs preserves computability. -/
theorem computable_of_finite_diff {A B : ℕ → Bool} (hA : Computable A) (F : List ℕ)
    (hdiff : ∀ x, x ∉ F → B x = A x) : Computable B := by
  induction F generalizing B with
  | nil =>
    exact hA.of_eq fun x => (hdiff x (by simp)).symm
  | cons a rest ih =>
    let B' : ℕ → Bool := fun x => if x = a then A a else B x
    have hB' : Computable B' := ih (fun x hx => by
      dsimp [B']
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hxa, hdiff x (by simp [hxa, hx])])
    exact computable_update_single hB' a (fun x hx => by simp [B', hx])

/-- Any Boolean function agreeing with a computable function on all `x ≥ M` is computable. -/
theorem computable_of_ge_diff {A B : ℕ → Bool} (hA : Computable A) (M : ℕ)
    (hdiff : ∀ x ≥ M, B x = A x) : Computable B :=
  computable_of_finite_diff hA (List.range M) fun x hx =>
    hdiff x (by rw [List.mem_range] at hx; omega)

/-- Any Boolean function with finite support (`∀ x ≥ M, A x = false`) is computable. -/
theorem computable_of_finite_support {A : ℕ → Bool} (M : ℕ) (hM : ∀ x ≥ M, A x = false) :
    Computable A :=
  computable_of_ge_diff (Computable.const false) M hM

/-- Any cofinite Boolean function (`∀ x ≥ M, A x = true`) is computable. -/
theorem computable_of_cofinite_support {A : ℕ → Bool} (M : ℕ) (hM : ∀ x ≥ M, A x = true) :
    Computable A :=
  computable_of_ge_diff (Computable.const true) M hM

/-- Any Boolean function restricted to a finite set `C` (vanishing for `x ≥ M`) is computable. -/
theorem computable_restrict_of_finite_set {C A : ℕ → Bool} (M : ℕ)
    (hM : ∀ x ≥ M, C x = false) : Computable (fun x => C x && A x) :=
  computable_of_finite_support M fun x hx => by simp [hM x hx]

/-! ## Section 2: Computable Enumeration of Infinite Computable and R.E. Subsets -/

/-- Next element `≥ start` satisfying an infinite predicate `C : ℕ → Bool`. -/
noncomputable def nextIn (C : ℕ → Bool) (hInf : ∀ M, ∃ x ≥ M, C x = true) (start : ℕ) : ℕ :=
  Nat.find (hInf start)

/-- Strictly increasing enumeration of an infinite subset `C : ℕ → Bool`. -/
noncomputable def enumInfComp (C : ℕ → Bool) (hInf : ∀ M, ∃ x ≥ M, C x = true) : ℕ → ℕ
  | 0 => nextIn C hInf 0
  | i + 1 => nextIn C hInf (enumInfComp C hInf i + 1)

/-- Every value of `enumInfComp C hInf` lies in `C`. -/
theorem enumInfComp_mem (C : ℕ → Bool) (hInf : ∀ M, ∃ x ≥ M, C x = true) (i : ℕ) :
    C (enumInfComp C hInf i) = true := by
  cases i with
  | zero => exact (Nat.find_spec (hInf 0)).2
  | succ j => exact (Nat.find_spec (hInf (enumInfComp C hInf j + 1))).2

/-- `enumInfComp C hInf` is strictly monotone (`i < j → enum i < enum j`). -/
theorem enumInfComp_strictMono (C : ℕ → Bool) (hInf : ∀ M, ∃ x ≥ M, C x = true) :
    StrictMono (enumInfComp C hInf) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hge := (Nat.find_spec (hInf (enumInfComp C hInf i + 1))).1
  show enumInfComp C hInf i < nextIn C hInf (enumInfComp C hInf i + 1)
  unfold nextIn
  omega

/-- Every `x` with `C x = true` appears in the range of `enumInfComp C hInf`. -/
theorem enumInfComp_surj (C : ℕ → Bool) (hInf : ∀ M, ∃ x ≥ M, C x = true) :
    ∀ x, C x = true → ∃ i ≤ x, enumInfComp C hInf i = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hprev : ∃ y < x, C y = true
    · have hex : ∃ d, d < x ∧ C (x - 1 - d) = true := by
        rcases hprev with ⟨y, hy, hCy⟩
        exact ⟨x - 1 - y, by omega, by simpa [show x - 1 - (x - 1 - y) = y by omega] using hCy⟩
      let d := Nat.find hex
      have hd_spec := Nat.find_spec hex
      let y := x - 1 - d
      have hy_lt : y < x := by omega
      have hCy : C y = true := hd_spec.2
      have hnone : ∀ z, y < z → z < x → C z = false := by
        intro z hyz hzx
        by_contra hCz
        have hCz' : C z = true := by cases h : C z <;> simp_all
        have hlt_d : x - 1 - z < d := by omega
        have hnot := Nat.find_min hex hlt_d
        exact hnot ⟨by omega, by simpa [show x - 1 - (x - 1 - z) = z by omega] using hCz'⟩
      rcases ih y hy_lt hCy with ⟨j, _, hj_eq⟩
      have hnext : enumInfComp C hInf (j + 1) = x := by
        show Nat.find (hInf (enumInfComp C hInf j + 1)) = x
        rw [hj_eq]
        apply le_antisymm
        · exact Nat.find_min' (hInf (y + 1)) ⟨by omega, hx⟩
        · by_contra hlt
          push Not at hlt
          have hspec := Nat.find_spec (hInf (y + 1))
          have hfalse := hnone (Nat.find (hInf (y + 1))) (by omega) hlt
          rw [hspec.2] at hfalse
          cases hfalse
      have hle : j + 1 ≤ enumInfComp C hInf (j + 1) :=
        (enumInfComp_strictMono C hInf).id_le (j + 1)
      exact ⟨j + 1, hnext ▸ hle, hnext⟩
    · push Not at hprev
      have h0 : enumInfComp C hInf 0 = x := by
        show Nat.find (hInf 0) = x
        apply le_antisymm
        · exact Nat.find_min' (hInf 0) ⟨Nat.zero_le x, hx⟩
        · by_contra hlt
          push Not at hlt
          have hspec := Nat.find_spec (hInf 0)
          exact hprev (Nat.find (hInf 0)) hlt hspec.2
      exact ⟨0, Nat.zero_le x, h0⟩

/-- `enumInfComp C hInf` is computable whenever `C` is computable. -/
theorem computable_enumInfComp {C : ℕ → Bool} (hC : Computable C)
    (hInf : ∀ M, ∃ x ≥ M, C x = true) :
    Computable (enumInfComp C hInf) := by
  have hnext : Computable (nextIn C hInf) := by
    refine Computable.find (P := fun M x => M ≤ x ∧ C x = true) ?_ hInf
    refine Computable.computablePred ?_
    have hcomp := computable_band (computable_le Computable.fst Computable.snd)
      (hC.comp Computable.snd)
    exact hcomp.of_eq fun p => by
      apply Bool.eq_iff_iff.mpr
      simp
  have hrec := Computable.nat_rec Computable.id (Computable.const (nextIn C hInf 0))
    (hnext.comp (Computable.succ.comp (Computable.snd.comp Computable.snd))).to₂
  exact hrec.of_eq fun i => by
    induction i with
    | zero => rfl
    | succ k ih =>
      show nextIn C hInf (Nat.rec (nextIn C hInf 0) (fun _ IH => nextIn C hInf (IH + 1)) k + 1) =
        nextIn C hInf (enumInfComp C hInf k + 1)
      have ih' : Nat.rec (nextIn C hInf 0) (fun _ IH => nextIn C hInf (IH + 1)) k =
          enumInfComp C hInf k := ih
      rw [ih']

/-- Pulling back computability along `enumInfComp`: if `A ∘ enumInfComp C hInf` is computable
and `C` is computable, then `fun x => C x && A x` is computable. -/
theorem computable_restrict_of_enumInfComp {C A : ℕ → Bool} (hC : Computable C)
    (hInf : ∀ M, ∃ x ≥ M, C x = true)
    (hPull : Computable (fun i => A (enumInfComp C hInf i))) :
    Computable (fun x => C x && A x) := by
  have he : Computable (enumInfComp C hInf) := computable_enumInfComp hC hInf
  let check : ℕ × ℕ → Bool := fun q =>
    decide (enumInfComp C hInf q.2 = q.1) && A (enumInfComp C hInf q.2)
  have hcheck : Computable check :=
    computable_band
      (computable_beq (he.comp Computable.snd) Computable.fst)
      (hPull.comp Computable.snd)
  have hany := computable_anyBelow hcheck (Computable.succ.comp Computable.id)
  refine hany.of_eq fun x => ?_
  apply Bool.eq_iff_iff.mpr
  rw [anyBelow_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with ⟨hix, hA⟩
    rw [hix] at hA
    have hCx : C x = true := hix ▸ enumInfComp_mem C hInf i
    simp [hCx, hA]
  · intro h
    simp only [Bool.and_eq_true] at h
    rcases enumInfComp_surj C hInf x h.1 with ⟨i, hix, hi_eq⟩
    exact ⟨i, Nat.lt_succ_of_le hix, by simp [check, hi_eq, h.2]⟩

/-- Upper bound `listMax l`: maximum entry of a list of natural numbers (or `0` if empty). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | a :: rest => max a (listMax rest)

/-- Every element of `l` is at most `listMax l`. -/
theorem mem_le_listMax {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_max_left _ _
    · exact le_trans (ih hrest) (le_max_right _ _)

/-- Any infinite r.e. predicate admits an injective computable enumeration `e : ℕ → ℕ`. -/
theorem exists_inj_enum_of_infinite_re {P : ℕ → Prop} (hP : REPred P)
    (hInf : ∀ M, ∃ x ≥ M, P x) :
    ∃ e : ℕ → ℕ, Computable e ∧ Function.Injective e ∧ (∀ i, P (e i)) ∧
      (∀ x, P x → ∃ i, e i = x) := by
  rcases rePred_iff_exists_computable.mp hP with ⟨f, hf, hiff⟩
  have hfresh : ∀ (seen : List ℕ), ∃ t : ℕ,
      f (t.unpair.1, t.unpair.2) = true ∧ t.unpair.1 ∉ seen := by
    intro seen
    let M := listMax seen + 1
    rcases hInf M with ⟨x, hxM, hPx⟩
    rcases (hiff x).mp hPx with ⟨s, hs⟩
    refine ⟨Nat.pair x s, by simpa [Nat.unpair_pair] using hs, ?_⟩
    intro hmem
    rw [Nat.unpair_pair] at hmem
    have hle := mem_le_listMax hmem
    omega
  let nextPair : List ℕ → ℕ := fun seen => Nat.find (hfresh seen)
  have hnextPair_spec : ∀ seen,
      f ((nextPair seen).unpair.1, (nextPair seen).unpair.2) = true ∧
      (nextPair seen).unpair.1 ∉ seen := fun seen => Nat.find_spec (hfresh seen)
  have hnextPair_min : ∀ seen t,
      f (t.unpair.1, t.unpair.2) = true → t.unpair.1 ∉ seen → nextPair seen ≤ t :=
    fun seen t h1 h2 => Nat.find_min' (hfresh seen) ⟨h1, h2⟩
  have hnextPair : Computable nextPair := by
    refine Computable.find
      (P := fun seen t => f (t.unpair.1, t.unpair.2) = true ∧ t.unpair.1 ∉ seen) ?_ hfresh
    refine Computable.computablePred ?_
    have h1 : Computable (fun q : List ℕ × ℕ => f (q.2.unpair.1, q.2.unpair.2)) :=
      hf.comp ((Computable.fst.comp (Computable.unpair.comp Computable.snd)).pair
        (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
    have h2 : Computable (fun q : List ℕ × ℕ => !decide (q.2.unpair.1 ∈ q.1)) :=
      computable_bnot (computable_list_mem
        (Computable.fst.comp (Computable.unpair.comp Computable.snd)) Computable.fst)
    exact (computable_band h1 h2).of_eq fun q => by
      apply Bool.eq_iff_iff.mpr
      simp
  let pref : ℕ → List ℕ :=
    Nat.rec [] (fun _ ih => ih ++ [(nextPair ih).unpair.1])
  have hpref_comp : Computable pref :=
    Computable.nat_rec Computable.id (Computable.const ([] : List ℕ))
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp (Computable.unpair.comp
          (hnextPair.comp (Computable.snd.comp Computable.snd))))).to₂
  have hpref_len : ∀ n, (pref n).length = n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => simp [pref, ih]
  have hpref_get : ∀ i j, i < j → (pref j)[i]? = (pref (i + 1))[i]? := by
    intro i j hij
    induction j with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · have hlen : i < (pref k).length := by rw [hpref_len]; exact hlt
        rw [show pref (k + 1) = pref k ++ [(nextPair (pref k)).unpair.1] from rfl]
        rw [List.getElem?_append_left hlen, ih hlt]
      · rfl
  let e : ℕ → ℕ := fun i => (nextPair (pref i)).unpair.1
  have he_comp : Computable e :=
    Computable.fst.comp (Computable.unpair.comp (hnextPair.comp hpref_comp))
  have he_mem_pref : ∀ i, (pref (i + 1))[i]? = some (e i) := by
    intro i
    show (pref i ++ [e i])[i]? = some (e i)
    rw [List.getElem?_append_right (by rw [hpref_len]), hpref_len]
    simp
  have he_in_pref : ∀ i j, i < j → e i ∈ pref j := by
    intro i j hij
    have hget : (pref j)[i]? = some (e i) := by rw [hpref_get i j hij, he_mem_pref i]
    exact List.mem_of_getElem? hget
  have he_inj : Function.Injective e := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : e i ∈ pref j := he_in_pref i j hlt
      have hnot : e j ∉ pref j := (hnextPair_spec (pref j)).2
      exact hnot (hij ▸ hmem)
    · have hmem : e j ∈ pref i := he_in_pref j i hgt
      have hnot : e i ∉ pref i := (hnextPair_spec (pref i)).2
      exact hnot (hij.symm ▸ hmem)
  have he_P : ∀ i, P (e i) := fun i =>
    (hiff (e i)).mpr ⟨(nextPair (pref i)).unpair.2, (hnextPair_spec (pref i)).1⟩
  have he_surj : ∀ x, P x → ∃ i, e i = x := by
    intro x hPx
    rcases (hiff x).mp hPx with ⟨s, hs⟩
    let t₀ := Nat.pair x s
    by_contra hno
    push Not at hno
    have hle : ∀ i, nextPair (pref i) ≤ t₀ := by
      intro i
      refine hnextPair_min (pref i) t₀ (by simpa [t₀, Nat.unpair_pair] using hs) ?_
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjeq⟩
      have hj_lt : j < i := by rwa [hpref_len] at hj
      have hget : (pref i)[j]? = some (e j) := by rw [hpref_get j i hj_lt, he_mem_pref j]
      rw [List.getElem?_eq_getElem hj, hjeq] at hget
      have hejx : e j = x := by
        have h1 := (Option.some.inj hget).symm
        simpa [t₀, Nat.unpair_pair] using h1
      exact hno j hejx
    have hlt : ∀ i, e i < t₀ + 1 := fun i =>
      Nat.lt_succ_of_le (le_trans (Nat.unpair_left_le _) (hle i))
    have hcard := Fintype.card_le_of_injective
      (fun i : Fin (t₀ + 2) => (⟨e i.val, hlt i.val⟩ : Fin (t₀ + 1)))
      (fun a b hab => Fin.ext (he_inj (congrArg Fin.val hab)))
    simp at hcard
  exact ⟨e, he_comp, he_inj, he_P, he_surj⟩

/-- If `P` is enumerated by a computable surjection `e` along which `A ∘ e` is computable, then
both `P x ∧ A x = true` and `P x ∧ A x = false` are `REPred`. -/
theorem rePred_split_of_enum {P : ℕ → Prop} {A : ℕ → Bool} {e : ℕ → ℕ}
    (he_comp : Computable e) (he_P : ∀ i, P (e i)) (he_surj : ∀ x, P x → ∃ i, e i = x)
    (hPull : Computable (fun i => A (e i))) :
    REPred (fun x => P x ∧ A x = true) ∧ REPred (fun x => P x ∧ A x = false) := by
  constructor
  · refine (rePred_exists_computable (f := fun q : ℕ × ℕ => decide (e q.2 = q.1) && A (e q.2))
      (computable_band (computable_beq (he_comp.comp Computable.snd) Computable.fst)
        (hPull.comp Computable.snd))).of_eq fun x => ?_
    constructor
    · rintro ⟨i, hi⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases hi with ⟨hix, hA⟩
      exact ⟨hix ▸ he_P i, hix ▸ hA⟩
    · rintro ⟨hPx, hAx⟩
      rcases he_surj x hPx with ⟨i, rfl⟩
      exact ⟨i, by simp [hAx]⟩
  · refine (rePred_exists_computable (f := fun q : ℕ × ℕ => decide (e q.2 = q.1) && !A (e q.2))
      (computable_band (computable_beq (he_comp.comp Computable.snd) Computable.fst)
        (computable_bnot (hPull.comp Computable.snd)))).of_eq fun x => ?_
    constructor
    · rintro ⟨i, hi⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
      rcases hi with ⟨hix, hA⟩
      exact ⟨hix ▸ he_P i, hix ▸ hA⟩
    · rintro ⟨hPx, hAx⟩
      rcases he_surj x hPx with ⟨i, rfl⟩
      exact ⟨i, by simp [hAx]⟩

/-- Any finite predicate `P` (supported below `M`) splits `A` into two `REPred` sets. -/
theorem rePred_split_of_finite {P : ℕ → Prop} {A : ℕ → Bool} (M : ℕ)
    (hM : ∀ x ≥ M, ¬P x) :
    REPred (fun x => P x ∧ A x = true) ∧ REPred (fun x => P x ∧ A x = false) := by
  classical
  have h1 : ComputablePred (fun x => P x ∧ A x = true) :=
    (computable_of_finite_support M (A := fun x => decide (P x ∧ A x = true)) fun x hx => by
      simp [hM x hx]).computablePred
  have h2 : ComputablePred (fun x => P x ∧ A x = false) :=
    (computable_of_finite_support M (A := fun x => decide (P x ∧ A x = false)) fun x hx => by
      simp [hM x hx]).computablePred
  exact ⟨h1.to_re, h2.to_re⟩

/-! ## Section 3: Cardinality Functions, Sorted Tuples, and Enumerator Definitions -/

/-- Exact cardinality `#_n^A(x₁, …, xₙ)`: number of entries of `xs` where `A` returns `true`. -/
def cardA (A : ℕ → Bool) (xs : List ℕ) : ℕ :=
  (xs.filter (fun x => A x)).length

/-- `cardA A xs` never exceeds `xs.length`. -/
theorem cardA_le_length (A : ℕ → Bool) (xs : List ℕ) : cardA A xs ≤ xs.length :=
  List.length_filter_le _ _

/-- `cardA` on `x :: xs` adds `1` if `A x = true` and `0` otherwise. -/
theorem cardA_cons (A : ℕ → Bool) (x : ℕ) (xs : List ℕ) :
    cardA A (x :: xs) = (if A x = true then 1 else 0) + cardA A xs := by
  unfold cardA
  cases h : A x <;> simp [List.filter, h]
  omega

/-- `cardA` is additive under list concatenation. -/
theorem cardA_append (A : ℕ → Bool) (xs ys : List ℕ) :
    cardA A (xs ++ ys) = cardA A xs + cardA A ys := by
  simp [cardA, List.filter_append]

/-- `cardA` is invariant under list permutations. -/
theorem cardA_perm (A : ℕ → Bool) {xs ys : List ℕ} (h : xs.Perm ys) :
    cardA A xs = cardA A ys :=
  (h.filter (fun x => A x)).length_eq

/-- Complement duality: `cardA (!A) xs + cardA A xs = xs.length`. -/
theorem cardA_compl_add (A : ℕ → Bool) (xs : List ℕ) :
    cardA (fun x => !A x) xs + cardA A xs = xs.length := by
  induction xs with
  | nil => simp [cardA]
  | cons x rest ih =>
    rw [cardA_cons, cardA_cons]
    cases A x <;> simp <;> omega

/-- Complement duality in subtraction form. -/
theorem cardA_compl (A : ℕ → Bool) (xs : List ℕ) :
    cardA (fun x => !A x) xs = xs.length - cardA A xs := by
  have := cardA_compl_add A xs
  omega

/-- If `A` and `B` agree on every element of `xs`, then `cardA A xs = cardA B xs`. -/
theorem cardA_congr {A B : ℕ → Bool} {xs : List ℕ} (h : ∀ x ∈ xs, A x = B x) :
    cardA A xs = cardA B xs := by
  unfold cardA
  congr 1
  exact List.filter_congr (fun x hx => by simp [h x hx])

/-- If `A x = true` for all `x ∈ xs`, then `cardA A xs = xs.length`. -/
theorem cardA_eq_length_of_all_true {A : ℕ → Bool} {xs : List ℕ}
    (h : ∀ x ∈ xs, A x = true) : cardA A xs = xs.length := by
  unfold cardA
  rw [List.filter_eq_self.mpr h]

/-- If `A x = false` for all `x ∈ xs`, then `cardA A xs = 0`. -/
theorem cardA_eq_zero_of_all_false {A : ℕ → Bool} {xs : List ℕ}
    (h : ∀ x ∈ xs, A x = false) : cardA A xs = 0 := by
  unfold cardA
  have hf : xs.filter (fun x => A x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [h x hx]
  simp [hf]

/-- Inserts `x` into a sorted list of natural numbers preserving ascending order. -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- `insertSorted x xs` is a permutation of `x :: xs`. -/
theorem insertSorted_perm (x : ℕ) (xs : List ℕ) : (insertSorted x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertSorted
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

/-- Length of `insertSorted x xs` is `xs.length + 1`. -/
theorem insertSorted_length (x : ℕ) (xs : List ℕ) : (insertSorted x xs).length = xs.length + 1 := by
  simpa using (insertSorted_perm x xs).length_eq

/-- `insertSorted x xs` preserves strict ascending order when `x ∉ xs`. -/
theorem insertSorted_pairwise_lt {x : ℕ} {xs : List ℕ}
    (hxs : xs.Pairwise (· < ·)) (hx : x ∉ xs) :
    (insertSorted x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hxs
    have hxy : x ≠ y := fun h => hx (by simp [h])
    have hxys : x ∉ ys := fun h => hx (by simp [h])
    unfold insertSorted
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hxs⟩
      rcases List.mem_cons.mp hz with rfl | hzys
      · omega
      · exact lt_trans (by omega) (hxs.1 z hzys)
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hxs.2 hxys⟩
      have hmem := (insertSorted_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hzys
      · omega
      · exact hxs.1 z hzys

/-- Insertion sort on `List ℕ`. -/
def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

/-- `sortList xs` is a permutation of `xs`. -/
theorem sortList_perm (xs : List ℕ) : (sortList xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x rest ih => exact (insertSorted_perm x (sortList rest)).trans (ih.cons x)

/-- `sortList xs` has the same length as `xs`. -/
theorem sortList_length (xs : List ℕ) : (sortList xs).length = xs.length :=
  (sortList_perm xs).length_eq

/-- `sortList xs` is strictly increasing whenever `xs` is `Nodup`. -/
theorem sortList_pairwise_lt {xs : List ℕ} (hnd : xs.Nodup) : (sortList xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [sortList]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    exact insertSorted_pairwise_lt (ih hnd.2) fun h => hnd.1 ((sortList_perm rest).mem_iff.mp h)

/-- `insertSorted` is primitive recursive. -/
theorem primrec₂_insertSorted : Primrec₂ insertSorted := by
  have hstep : Primrec₂ (fun (p : ℕ × List ℕ) (q : ℕ × List ℕ × List ℕ) =>
      if p.1 ≤ q.1 then p.1 :: q.1 :: q.2.1 else q.1 :: q.2.2) :=
    (Primrec.ite
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
  have hrec := Primrec.list_rec (Primrec.snd : Primrec (Prod.snd : ℕ × List ℕ → List ℕ))
    (Primrec.list_cons.comp (Primrec.fst : Primrec (Prod.fst : ℕ × List ℕ → ℕ))
      (Primrec.const ([] : List ℕ))) hstep
  exact hrec.of_eq fun p => by
    induction p.2 with
    | nil => rfl
    | cons y ys ih => simp [insertSorted, ih]

/-- `insertSorted` is computable. -/
theorem computable_insertSorted {α : Type*} [Primcodable α] {x : α → ℕ} {l : α → List ℕ}
    (hx : Computable x) (hl : Computable l) :
    Computable (fun a => insertSorted (x a) (l a)) :=
  primrec₂_insertSorted.to_comp.comp hx hl

/-- `sortList` is primitive recursive, hence computable. -/
theorem primrec_sortList : Primrec sortList := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (q : ℕ × List ℕ × List ℕ) =>
      insertSorted q.1 q.2.2) :=
    (primrec₂_insertSorted.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hrec := Primrec.list_rec (Primrec.id : Primrec (@id (List ℕ)))
    (Primrec.const ([] : List ℕ)) hstep
  exact hrec.of_eq fun l => by
    induction l with
    | nil => rfl
    | cons x rest ih =>
      have ih' : List.rec ([] : List ℕ) (fun b _ IH => insertSorted b IH) rest = sortList rest := ih
      change insertSorted x (List.rec ([] : List ℕ) (fun b _ IH => insertSorted b IH) rest) =
        insertSorted x (sortList rest)
      rw [ih']

/-- Step-indexed r.e. `n`-cardinality enumerator for `A : ℕ → Bool`: a computable
step-indexed stream `enum xs s : Option ℕ` whose range on every pairwise-distinct `n`-list `xs`
lies in `{0, …, n}`, contains `cardA A xs`, and omits at least one value `m ≤ n`. -/
def CardEnumRE (n : ℕ) (A : ℕ → Bool) : Prop :=
  ∃ enum : List ℕ → ℕ → Option ℕ,
    Computable (fun p : List ℕ × ℕ => enum p.1 p.2) ∧
    ∀ xs : List ℕ, xs.length = n → xs.Nodup →
      (∀ s v, enum xs s = some v → v ≤ n) ∧
      (∃ s, enum xs s = some (cardA A xs)) ∧
      (∃ m ≤ n, ∀ s, enum xs s ≠ some m)

/-- Equivalent `REPred`-based characterization of `CardEnumRE n A`: there exists an r.e.
relation `R xs v` on `List ℕ × ℕ` that hits `cardA A xs` and omits some `m ≤ n` on every
pairwise-distinct `n`-list `xs`. -/
theorem cardEnumRE_iff_rePred (n : ℕ) (A : ℕ → Bool) :
    CardEnumRE n A ↔
      ∃ R : List ℕ × ℕ → Prop, REPred R ∧
        ∀ xs : List ℕ, xs.length = n → xs.Nodup →
          R (xs, cardA A xs) ∧ ∃ m ≤ n, ¬R (xs, m) := by
  constructor
  · rintro ⟨enum, henum, hspec⟩
    refine ⟨fun p => ∃ s, enum p.1 s = some p.2, ?_, ?_⟩
    · have hf : Computable (fun q : (List ℕ × ℕ) × ℕ => decide (enum q.1.1 q.2 = some q.1.2)) :=
        computable_beq (henum.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
          (Computable.option_some.comp (Computable.snd.comp Computable.fst))
      exact (rePred_exists_computable hf).of_eq fun p => by simp
    · intro xs hlen hnd
      rcases hspec xs hlen hnd with ⟨_, hhit, m, hm, hmiss⟩
      exact ⟨hhit, m, hm, fun ⟨s, hs⟩ => hmiss s hs⟩
  · rintro ⟨R, hR, hspec⟩
    rcases rePred_iff_exists_computable.mp hR with ⟨f, hf, hiff⟩
    let enum : List ℕ → ℕ → Option ℕ := fun xs t =>
      if (decide (t.unpair.1 ≤ n) && f ((xs, t.unpair.1), t.unpair.2)) = true then
        some t.unpair.1
      else none
    refine ⟨enum, ?_, ?_⟩
    · have hv : Computable (fun p : List ℕ × ℕ => p.2.unpair.1) :=
        Computable.fst.comp (Computable.unpair.comp Computable.snd)
      have hs : Computable (fun p : List ℕ × ℕ => p.2.unpair.2) :=
        Computable.snd.comp (Computable.unpair.comp Computable.snd)
      have hguard : Computable (fun p : List ℕ × ℕ =>
          decide (p.2.unpair.1 ≤ n) && f ((p.1, p.2.unpair.1), p.2.unpair.2)) :=
        computable_band (computable_le hv (Computable.const n))
          (hf.comp ((Computable.fst.pair hv).pair hs))
      exact computable_ite_bool hguard (Computable.option_some.comp hv) (Computable.const none)
    · intro xs hlen hnd
      rcases hspec xs hlen hnd with ⟨hhit, m, hm, hmiss⟩
      refine ⟨?_, ?_, m, hm, ?_⟩
      · intro t v ht
        dsimp only [enum] at ht
        split_ifs at ht with h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases Option.some.inj ht with rfl
        exact h.1
      · rcases (hiff (xs, cardA A xs)).mp hhit with ⟨s, hs⟩
        refine ⟨Nat.pair (cardA A xs) s, ?_⟩
        have hle : cardA A xs ≤ n := hlen ▸ cardA_le_length A xs
        simp [enum, Nat.unpair_pair, hle, hs]
      · intro t ht
        dsimp only [enum] at ht
        split_ifs at ht with h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases Option.some.inj ht with hvm
        rw [hvm] at h
        exact hmiss ((hiff (xs, m)).mpr ⟨t.unpair.2, h.2⟩)

/-- Total computable `n`-cardinality enumerator for `A : ℕ → Bool`: a total computable function
outputting a list of at most `n` candidate cardinalities in `{0, …, n}` containing `cardA A xs`. -/
def CardEnumTotal (n : ℕ) (A : ℕ → Bool) : Prop :=
  ∃ f : List ℕ → List ℕ,
    Computable f ∧
    ∀ xs : List ℕ, xs.length = n → xs.Nodup →
      (f xs).length ≤ n ∧ cardA A xs ∈ f xs

/-- Total computable `n`-cardinality excluder for `A : ℕ → Bool`: a total computable function
`excl : List ℕ → ℕ` outputting a value `≤ n` distinct from `cardA A xs` on every
pairwise-distinct `n`-list `xs`. -/
def CardExclTotal (n : ℕ) (A : ℕ → Bool) : Prop :=
  ∃ excl : List ℕ → ℕ,
    Computable excl ∧
    ∀ xs : List ℕ, xs.length = n → xs.Nodup →
      excl xs ≤ n ∧ excl xs ≠ cardA A xs

/-- Finds the first value in `0, …, n` omitted from a list `l` (or `0` if none). -/
def firstOmitted (n : ℕ) (l : List ℕ) : ℕ :=
  ((List.range (n + 1)).filter (fun v => !decide (v ∈ l))).headD 0

/-- If `l.length ≤ n`, then `firstOmitted n l ≤ n` and `firstOmitted n l ∉ l`. -/
theorem firstOmitted_spec {n : ℕ} {l : List ℕ} (hl : l.length ≤ n) :
    firstOmitted n l ≤ n ∧ firstOmitted n l ∉ l := by
  have hne : ((List.range (n + 1)).filter (fun v => !decide (v ∈ l))) ≠ [] := by
    intro hemp
    have hsub : ∀ v ∈ List.range (n + 1), v ∈ l := by
      intro v hv
      by_contra hnv
      have hmem : v ∈ (List.range (n + 1)).filter (fun u => !decide (u ∈ l)) := by
        simp [hv, hnv]
      rw [hemp] at hmem
      simp at hmem
    have hcard : (List.range (n + 1)).length ≤ l.length := by
      have hnd : (List.range (n + 1)).Nodup := List.nodup_range
      have hsub_fin : (List.range (n + 1)).toFinset ⊆ l.toFinset := by
        intro v hv
        exact List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
      have hle := Finset.card_le_card hsub_fin
      rw [List.toFinset_card_of_nodup hnd] at hle
      exact le_trans hle (List.toFinset_card_le l)
    simp at hcard
    omega
  cases hflt : (List.range (n + 1)).filter (fun v => !decide (v ∈ l)) with
  | nil => exact absurd hflt hne
  | cons a rest =>
    have hmem : a ∈ (List.range (n + 1)).filter (fun v => !decide (v ∈ l)) := by
      rw [hflt]; simp
    simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hmem
    have hhead : firstOmitted n l = a := by simp [firstOmitted, hflt]
    rw [hhead]
    exact ⟨Nat.lt_succ_iff.mp hmem.1, hmem.2⟩

/-- `firstOmitted n` is computable. -/
theorem computable_firstOmitted (n : ℕ) : Computable (firstOmitted n) := by
  have hp : Computable (fun q : List ℕ × ℕ => !decide (q.2 ∈ q.1)) :=
    computable_bnot (computable_list_mem Computable.snd Computable.fst)
  have hflt : Computable (fun l : List ℕ =>
      (List.range (n + 1)).filter (fun v => !decide (v ∈ l))) :=
    computable_list_filter (Computable.const (List.range (n + 1))) hp
  exact (Computable.option_getD (Primrec.list_head?.to_comp.comp hflt) (Computable.const 0)).of_eq
    fun l => by simp [firstOmitted, List.headD_eq_head?_getD]

/-- Exact equivalence between total `n`-cardinality enumeration and total `n`-cardinality
exclusion. -/
theorem cardEnumTotal_iff_cardExclTotal (n : ℕ) (A : ℕ → Bool) :
    CardEnumTotal n A ↔ CardExclTotal n A := by
  constructor
  · rintro ⟨f, hf, hspec⟩
    refine ⟨fun xs => firstOmitted n (f xs), (computable_firstOmitted n).comp hf, ?_⟩
    intro xs hlen hnd
    rcases hspec xs hlen hnd with ⟨hflen, hmem⟩
    rcases firstOmitted_spec hflen with ⟨hle, hnotmem⟩
    refine ⟨hle, ?_⟩
    intro heq
    have heq' : firstOmitted n (f xs) = cardA A xs := heq
    exact hnotmem (heq' ▸ hmem)
  · rintro ⟨excl, hexcl, hspec⟩
    refine ⟨fun xs => (List.range (n + 1)).filter (fun v => !decide (v = excl xs)), ?_, ?_⟩
    · have hp : Computable (fun q : List ℕ × ℕ => !decide (q.2 = excl q.1)) :=
        computable_bnot (computable_beq Computable.snd (hexcl.comp Computable.fst))
      exact computable_list_filter (Computable.const (List.range (n + 1))) hp
    · intro xs hlen hnd
      rcases hspec xs hlen hnd with ⟨hle, hne⟩
      constructor
      · have hmem_excl : excl xs ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hle)
        have hlt : ((List.range (n + 1)).filter (fun v => !decide (v = excl xs))).length <
            (List.range (n + 1)).length := by
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨excl xs, hmem_excl, by simp⟩
        simp only [List.length_range] at hlt
        exact Nat.lt_succ_iff.mp hlt
      · simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨Nat.lt_succ_of_le (hlen ▸ cardA_le_length A xs), hne.symm⟩

/-- Every total `n`-cardinality enumerator is in particular an r.e. `n`-cardinality enumerator. -/
theorem cardEnumTotal_imp_cardEnumRE {n : ℕ} {A : ℕ → Bool} (h : CardEnumTotal n A) :
    CardEnumRE n A := by
  rcases (cardEnumTotal_iff_cardExclTotal n A).mp h with ⟨excl, hexcl, hspec⟩
  refine (cardEnumRE_iff_rePred n A).mpr
    ⟨fun p => p.2 ≤ n ∧ p.2 ≠ excl p.1, ?_, ?_⟩
  · refine (Computable.computablePred (p := fun p : List ℕ × ℕ => p.2 ≤ n ∧ p.2 ≠ excl p.1)
      ?_).to_re
    exact (computable_band (computable_le Computable.snd (Computable.const n))
      (computable_bnot (computable_beq Computable.snd (hexcl.comp Computable.fst)))).of_eq
      fun p => by apply Bool.eq_iff_iff.mpr; simp
  · intro xs hlen hnd
    rcases hspec xs hlen hnd with ⟨hle, hne⟩
    exact ⟨⟨hlen ▸ cardA_le_length A xs, hne.symm⟩, excl xs, hle, fun hc => hc.2 rfl⟩

/-- Complement duality for `CardEnumRE`: complementing `A` maps `v ↦ n - v`. -/
theorem cardEnumRE_compl {n : ℕ} {A : ℕ → Bool} (h : CardEnumRE n A) :
    CardEnumRE n (fun x => !A x) := by
  rcases (cardEnumRE_iff_rePred n A).mp h with ⟨R, hR, hspec⟩
  refine (cardEnumRE_iff_rePred n (fun x => !A x)).mpr
    ⟨fun p => p.2 ≤ n ∧ R (p.1, n - p.2), ?_, ?_⟩
  · exact rePred_and
      (Computable.computablePred (computable_le Computable.snd (Computable.const n))).to_re
      (rePred_comp hR (Computable.fst.pair (computable_sub (Computable.const n) Computable.snd)))
  · intro xs hlen hnd
    rcases hspec xs hlen hnd with ⟨hhit, m, hm, hmiss⟩
    have hc : cardA (fun x => !A x) xs = n - cardA A xs := by rw [cardA_compl, hlen]
    have hle : cardA A xs ≤ n := hlen ▸ cardA_le_length A xs
    refine ⟨⟨by omega, by simpa [hc, show n - (n - cardA A xs) = cardA A xs by omega] using hhit⟩,
            n - m, Nat.sub_le n m, ?_⟩
    rintro ⟨_, hRm⟩
    exact hmiss (by simpa [show n - (n - m) = m by omega] using hRm)

/-- Complement duality for `CardExclTotal`. -/
theorem cardExclTotal_compl {n : ℕ} {A : ℕ → Bool} (h : CardExclTotal n A) :
    CardExclTotal n (fun x => !A x) := by
  rcases h with ⟨excl, hexcl, hspec⟩
  refine ⟨fun xs => n - excl xs, computable_sub (Computable.const n) hexcl, ?_⟩
  intro xs hlen hnd
  rcases hspec xs hlen hnd with ⟨hle, hne⟩
  have hc : cardA (fun x => !A x) xs = n - cardA A xs := by rw [cardA_compl, hlen]
  have hcle : cardA A xs ≤ n := hlen ▸ cardA_le_length A xs
  exact ⟨Nat.sub_le n _, by show n - excl xs ≠ cardA (fun x => !A x) xs; rw [hc]; omega⟩

/-- Base case `n = 1` for r.e. cardinality enumerators: `CardEnumRE 1 A → Computable A`. -/
theorem cardEnumRE_one_computable {A : ℕ → Bool} (h : CardEnumRE 1 A) : Computable A := by
  rcases (cardEnumRE_iff_rePred 1 A).mp h with ⟨R, hR, hspec⟩
  have hpos : REPred (fun x => A x = true) := by
    refine (rePred_comp hR ((Computable.list_cons.comp Computable.id (Computable.const [])).pair
      (Computable.const 1))).of_eq fun x => ?_
    rcases hspec [x] rfl (List.nodup_singleton x) with ⟨hhit, m, hm, hmiss⟩
    have hc : cardA A [x] = if A x = true then 1 else 0 := by
      cases hAx : A x <;> simp [cardA, hAx]
    constructor
    · intro hR1
      have hR1' : R ([x], 1) := hR1
      cases hAx : A x with
      | true => rfl
      | false =>
        rw [hc, hAx] at hhit
        simp at hhit
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · exact absurd hhit hmiss
        · exact absurd hR1' hmiss
    · intro hAx
      simpa [hc, hAx] using hhit
  have hneg : REPred (fun x => A x = false) := by
    refine (rePred_comp hR ((Computable.list_cons.comp Computable.id (Computable.const [])).pair
      (Computable.const 0))).of_eq fun x => ?_
    rcases hspec [x] rfl (List.nodup_singleton x) with ⟨hhit, m, hm, hmiss⟩
    have hc : cardA A [x] = if A x = true then 1 else 0 := by
      cases hAx : A x <;> simp [cardA, hAx]
    constructor
    · intro hR0
      have hR0' : R ([x], 0) := hR0
      cases hAx : A x with
      | false => rfl
      | true =>
        rw [hc, hAx] at hhit
        simp at hhit
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · exact absurd hR0' hmiss
        · exact absurd hhit hmiss
    · intro hAx
      simpa [hc, hAx] using hhit
  exact computable_of_re_and_core A hpos hneg

/-- Base case `n = 1` for total cardinality excluders: `CardExclTotal 1 A → Computable A`. -/
theorem cardExclTotal_one_computable {A : ℕ → Bool} (h : CardExclTotal 1 A) : Computable A :=
  cardEnumRE_one_computable (cardEnumTotal_imp_cardEnumRE
    ((cardEnumTotal_iff_cardExclTotal 1 A).mpr h))

/-- Every computable Boolean function has a total `n`-cardinality excluder for every `n ≥ 1`. -/
theorem cardExclTotal_of_computable {A : ℕ → Bool} (hA : Computable A) {n : ℕ} (hn : 1 ≤ n) :
    CardExclTotal n A := by
  refine ⟨fun xs => if decide (cardA A xs = 0) = true then 1 else 0, ?_, ?_⟩
  · have hcard : Computable (cardA A) :=
      Computable.list_length.comp (computable_list_filter Computable.id (hA.comp Computable.snd))
    exact computable_ite_bool (computable_beq hcard (Computable.const 0))
      (Computable.const 1) (Computable.const 0)
  · intro xs _ _
    dsimp only
    split_ifs with h0
    · simp only [decide_eq_true_eq] at h0
      exact ⟨hn, by omega⟩
    · simp only [decide_eq_true_eq] at h0
      exact ⟨Nat.zero_le n, fun heq => h0 heq.symm⟩

/-! ## Section 4: Computable Binary Trees, König Compactness, and Consistency Trees -/

/-- Length-`L` prefix of a Boolean sequence `X : ℕ → Bool`. -/
def bitPrefix (X : ℕ → Bool) (L : ℕ) : List Bool :=
  (List.range L).map X

/-- Length of `bitPrefix X L` is `L`. -/
@[simp] theorem bitPrefix_length (X : ℕ → Bool) (L : ℕ) : (bitPrefix X L).length = L := by
  simp [bitPrefix]

/-- Entry `i < L` of `bitPrefix X L` equals `X i`. -/
theorem bitPrefix_getD (X : ℕ → Bool) {L i : ℕ} (hi : i < L) :
    (bitPrefix X L).getD i false = X i := by
  have hlen : i < (bitPrefix X L).length := by simp [hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp [bitPrefix]

/-- `bitPrefix X (L + 1) = bitPrefix X L ++ [X L]`. -/
theorem bitPrefix_succ (X : ℕ → Bool) (L : ℕ) :
    bitPrefix X (L + 1) = bitPrefix X L ++ [X L] := by
  simp [bitPrefix, List.range_succ]

/-- Cardinality of a finite bitstring `σ` evaluated on a list of indices `xs`. -/
def bitCard (σ : List Bool) (xs : List ℕ) : ℕ :=
  (xs.filter (fun x => σ.getD x false)).length

/-- When all entries of `xs` lie below `L`, `bitCard (bitPrefix X L) xs = cardA X xs`. -/
theorem bitCard_bitPrefix (X : ℕ → Bool) {L : ℕ} {xs : List ℕ} (hxs : ∀ x ∈ xs, x < L) :
    bitCard (bitPrefix X L) xs = cardA X xs := by
  unfold bitCard cardA
  congr 1
  exact List.filter_congr fun x hx => by rw [bitPrefix_getD X (hxs x hx)]

/-- If `σ` is a prefix of `τ` and all indices of `xs` lie below `σ.length`, then
`bitCard τ xs = bitCard σ xs`. -/
theorem bitCard_append_left {σ ρ : List Bool} {xs : List ℕ} (hxs : ∀ x ∈ xs, x < σ.length) :
    bitCard (σ ++ ρ) xs = bitCard σ xs := by
  unfold bitCard
  congr 1
  refine List.filter_congr fun x hx => ?_
  have hlt := hxs x hx
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

/-- `bitCard` is computable. -/
theorem computable_bitCard : Computable (fun p : List Bool × List ℕ => bitCard p.1 p.2) :=
  Computable.list_length.comp
    (computable_list_filter Computable.snd
      (computable_list_getD (Computable.fst.comp Computable.fst) Computable.snd
        (Computable.const false)))

/-- Enumerates all `2 ^ h` binary strings of length `h`. -/
def allBitstrings : ℕ → List (List Bool)
  | 0 => [[]]
  | h + 1 => (allBitstrings h).map (fun σ => σ ++ [false]) ++
             (allBitstrings h).map (fun σ => σ ++ [true])

/-- Membership in `allBitstrings h` is equivalent to having length `h`. -/
theorem mem_allBitstrings {h : ℕ} {σ : List Bool} : σ ∈ allBitstrings h ↔ σ.length = h := by
  induction h generalizing σ with
  | zero => simp [allBitstrings]
  | succ k ih =>
    simp only [allBitstrings, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩) <;> simp [hτ]
    · intro hlen
      cases hrev : σ.reverse with
      | nil =>
        have : σ = [] := List.reverse_eq_nil_iff.mp hrev
        subst this; simp at hlen
      | cons b rest =>
        have hσ : σ = rest.reverse ++ [b] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hlen' : rest.reverse.length = k := by
          have h1 := congrArg List.length hσ
          simp only [List.length_append, List.length_singleton, List.length_reverse] at h1
          simp only [List.length_reverse]
          omega
        cases b
        · exact Or.inl ⟨rest.reverse, hlen', hσ.symm⟩
        · exact Or.inr ⟨rest.reverse, hlen', hσ.symm⟩

/-- `allBitstrings` is computable. -/
theorem computable_allBitstrings : Computable allBitstrings := by
  have hstep : Computable (fun q : ℕ × (ℕ × List (List Bool)) =>
      q.2.2.map (fun σ => σ ++ [false]) ++ q.2.2.map (fun σ => σ ++ [true])) :=
    Computable.list_append.comp
      (computable_list_map (Computable.snd.comp Computable.snd)
        (Computable.list_concat.comp Computable.snd (Computable.const false)))
      (computable_list_map (Computable.snd.comp Computable.snd)
        (Computable.list_concat.comp Computable.snd (Computable.const true)))
  exact (Computable.nat_rec Computable.id (Computable.const ([[]] : List (List Bool)))
    hstep.to₂).of_eq fun h => by
      induction h with
      | zero => rfl
      | succ k ih =>
        show (Nat.rec (motive := fun _ => List (List Bool)) [[]]
              (fun _ ih => ih.map (· ++ [false]) ++ ih.map (· ++ [true])) k).map
            (· ++ [false]) ++
          (Nat.rec (motive := fun _ => List (List Bool)) [[]]
              (fun _ ih => ih.map (· ++ [false]) ++ ih.map (· ++ [true])) k).map
            (· ++ [true]) =
          (allBitstrings k).map (· ++ [false]) ++ (allBitstrings k).map (· ++ [true])
        have ih' : Nat.rec (motive := fun _ => List (List Bool)) [[]]
            (fun _ ih => ih.map (· ++ [false]) ++ ih.map (· ++ [true])) k =
            allBitstrings k := ih
        rw [ih']

/-- Prefix-closed predicate on finite binary strings. -/
def PrefixClosed (T : List Bool → Bool) : Prop :=
  ∀ σ b, T (σ ++ [b]) = true → T σ = true

/-- Prefix-closure extends to arbitrary suffixes. -/
theorem PrefixClosed.prefix_mem {T : List Bool → Bool} (hT : PrefixClosed T) :
    ∀ σ ρ, T (σ ++ ρ) = true → T σ = true := by
  intro σ ρ
  induction ρ using List.reverseRecOn with
  | nil => simp
  | append_singleton ρ b ih =>
    intro h
    rw [← List.append_assoc] at h
    exact ih (hT (σ ++ ρ) b h)

/-- An infinite path through a binary tree `T`. -/
def IsInfPath (T : List Bool → Bool) (X : ℕ → Bool) : Prop :=
  ∀ L : ℕ, T (bitPrefix X L) = true

/-- **König's Lemma (Compactness Avoidance):** If `T` is a prefix-closed binary tree and no
infinite path `X` in `T` satisfies `cardA X S = m`, then there exists a finite height
`h > listMax S` such that EVERY `σ ∈ allBitstrings h` with `T σ = true` satisfies
`bitCard σ S ≠ m`. -/
theorem konig_compactness_avoidance {T : List Bool → Bool} (hT : PrefixClosed T)
    (S : List ℕ) (m : ℕ)
    (hNo : ∀ X : ℕ → Bool, IsInfPath T X → cardA X S ≠ m) :
    ∃ h : ℕ, (∀ x ∈ S, x < h) ∧
      ∀ σ ∈ allBitstrings h, T σ = true → bitCard σ S ≠ m := by
  classical
  let M := listMax S + 1
  have hSM : ∀ x ∈ S, x < M := fun x hx => Nat.lt_succ_of_le (mem_le_listMax hx)
  by_contra hAll
  push Not at hAll
  have hExt : ∀ h ≥ M, ∃ σ : List Bool, σ.length = h ∧ T σ = true ∧ bitCard σ S = m := by
    intro h hh
    rcases hAll h (fun x hx => lt_of_lt_of_le (hSM x hx) hh) with ⟨σ, hσmem, hTσ, hcard⟩
    exact ⟨σ, mem_allBitstrings.mp hσmem, hTσ, hcard⟩
  let InfExt : List Bool → Prop := fun τ =>
    ∀ h ≥ max M τ.length, ∃ ρ : List Bool,
      (τ ++ ρ).length = h ∧ T (τ ++ ρ) = true ∧ bitCard (τ ++ ρ) S = m
  have hRoot : InfExt [] := by
    intro h hh
    rcases hExt h (le_trans (le_max_left _ _) hh) with ⟨σ, hlen, hTσ, hcard⟩
    exact ⟨σ, by simpa using hlen, by simpa using hTσ, by simpa using hcard⟩
  have hStep : ∀ τ, InfExt τ → InfExt (τ ++ [false]) ∨ InfExt (τ ++ [true]) := by
    intro τ hτ
    by_contra hNeither
    have hnot0 : ¬InfExt (τ ++ [false]) := fun h => hNeither (Or.inl h)
    have hnot1 : ¬InfExt (τ ++ [true]) := fun h => hNeither (Or.inr h)
    dsimp only [InfExt] at hnot0 hnot1
    push Not at hnot0 hnot1
    rcases hnot0 with ⟨h0, hh0, hno0⟩
    rcases hnot1 with ⟨h1, hh1, hno1⟩
    let H := max h0 h1
    have hHge : H ≥ max M τ.length := by
      have : max M τ.length ≤ max M (τ ++ [false]).length := by simp; omega
      exact le_trans this (le_trans hh0 (le_max_left _ _))
    rcases hτ H hHge with ⟨ρ, hlen, hTρ, hcard⟩
    cases ρ with
    | nil =>
      simp at hlen
      have : τ.length < (τ ++ [false]).length := by simp
      have : (τ ++ [false]).length ≤ H := le_trans (le_max_right _ _) (le_trans hh0 (le_max_left _ _))
      omega
    | cons b ρ' =>
      have hsplit : τ ++ (b :: ρ') = (τ ++ [b]) ++ ρ' := by simp
      rw [hsplit] at hlen hTρ hcard
      cases b with
      | false =>
        let ρ0 := ρ'.take (h0 - (τ ++ [false]).length)
        have hlen0 : ((τ ++ [false]) ++ ρ0).length = h0 := by
          have h1' : (τ ++ [false]).length ≤ h0 := le_trans (le_max_right _ _) hh0
          have h2' : h0 ≤ (τ ++ [false]).length + ρ'.length := by
            rw [← List.length_append, hlen]; exact le_max_left _ _
          have h3' : ρ0.length = h0 - (τ ++ [false]).length := by
            simp only [ρ0, List.length_take]
            omega
          rw [List.length_append, h3']
          omega
        have hpref0 : (τ ++ [false]) ++ ρ' = ((τ ++ [false]) ++ ρ0) ++
            ρ'.drop (h0 - (τ ++ [false]).length) := by
          simp [ρ0, List.append_assoc]
        have hT0 : T ((τ ++ [false]) ++ ρ0) = true :=
          hT.prefix_mem _ _ (hpref0 ▸ hTρ)
        have hcard0 : bitCard ((τ ++ [false]) ++ ρ0) S = m := by
          have hS0 : ∀ x ∈ S, x < ((τ ++ [false]) ++ ρ0).length := fun x hx => by
            rw [hlen0]; exact lt_of_lt_of_le (hSM x hx) (le_trans (le_max_left _ _) hh0)
          rw [← bitCard_append_left (ρ := ρ'.drop (h0 - (τ ++ [false]).length)) hS0, ← hpref0]
          exact hcard
        exact hno0 ρ0 hlen0 hT0 hcard0
      | true =>
        let ρ1 := ρ'.take (h1 - (τ ++ [true]).length)
        have hlen1 : ((τ ++ [true]) ++ ρ1).length = h1 := by
          have h1' : (τ ++ [true]).length ≤ h1 := le_trans (le_max_right _ _) hh1
          have h2' : h1 ≤ (τ ++ [true]).length + ρ'.length := by
            rw [← List.length_append, hlen]; exact le_max_right _ _
          have h3' : ρ1.length = h1 - (τ ++ [true]).length := by
            simp only [ρ1, List.length_take]
            omega
          rw [List.length_append, h3']
          omega
        have hpref1 : (τ ++ [true]) ++ ρ' = ((τ ++ [true]) ++ ρ1) ++
            ρ'.drop (h1 - (τ ++ [true]).length) := by
          simp [ρ1, List.append_assoc]
        have hT1 : T ((τ ++ [true]) ++ ρ1) = true :=
          hT.prefix_mem _ _ (hpref1 ▸ hTρ)
        have hcard1 : bitCard ((τ ++ [true]) ++ ρ1) S = m := by
          have hS1 : ∀ x ∈ S, x < ((τ ++ [true]) ++ ρ1).length := fun x hx => by
            rw [hlen1]; exact lt_of_lt_of_le (hSM x hx) (le_trans (le_max_left _ _) hh1)
          rw [← bitCard_append_left (ρ := ρ'.drop (h1 - (τ ++ [true]).length)) hS1, ← hpref1]
          exact hcard
        exact hno1 ρ1 hlen1 hT1 hcard1
  let step : List Bool → List Bool := fun τ =>
    if InfExt (τ ++ [false]) then τ ++ [false] else τ ++ [true]
  let build : ℕ → List Bool := Nat.rec [] (fun _ τ => step τ)
  have hbuild_inf : ∀ L, InfExt (build L) := by
    intro L
    induction L with
    | zero => exact hRoot
    | succ k ih =>
      show InfExt (step (build k))
      dsimp only [step]
      split_ifs with h0
      · exact h0
      · exact (hStep (build k) ih).resolve_left h0
  let X : ℕ → Bool := fun L =>
    if InfExt (build L ++ [false]) then false else true
  have hbuild_eq : ∀ L, build L = bitPrefix X L := by
    intro L
    induction L with
    | zero => rfl
    | succ k ih =>
      rw [bitPrefix_succ, ← ih]
      show step (build k) = build k ++ [X k]
      dsimp only [step, X]
      split_ifs <;> rfl
  have hPath : IsInfPath T X := by
    intro L
    have hInfL : InfExt (bitPrefix X L) := hbuild_eq L ▸ hbuild_inf L
    rcases hInfL (max M (bitPrefix X L).length) (le_refl _) with ⟨ρ, _, hTρ, _⟩
    exact hT.prefix_mem _ _ hTρ
  have hCard : cardA X S = m := by
    have hInfM : InfExt (bitPrefix X M) := hbuild_eq M ▸ hbuild_inf M
    rcases hInfM (max M (bitPrefix X M).length) (le_refl _) with ⟨ρ, _, _, hcardρ⟩
    have hSlen : ∀ x ∈ S, x < (bitPrefix X M).length := fun x hx => by
      rw [bitPrefix_length]; exact hSM x hx
    rw [← bitCard_bitPrefix X hSM, ← bitCard_append_left (ρ := ρ) hSlen]
    exact hcardρ
  exact hNo X hPath hCard

/-- Boolean check that `(x, p)` encodes a height `h = p.unpair.1 > x` and bit `b = p.unpair.2 ≤ 1`
such that every string of length `h` in `T'` avoids `bitCard σ [x] = b`. -/
def treeAvoidsSingleton (T' : List Bool → Bool) (x p : ℕ) : Bool :=
  decide (p.unpair.2 ≤ 1) && (decide (x < p.unpair.1) &&
    (allBitstrings p.unpair.1).all
      (fun σ => !T' σ || !decide (bitCard σ [x] = p.unpair.2)))

/-- `treeAvoidsSingleton T'` is computable whenever `T'` is computable. -/
theorem computable_treeAvoidsSingleton {T' : List Bool → Bool} (hT'_comp : Computable T') :
    Computable (fun q : ℕ × ℕ => treeAvoidsSingleton T' q.1 q.2) := by
  have hpack : Computable (fun q : ℕ × ℕ => Nat.pair q.1 q.2) :=
    Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd
  have hf1 : Computable (fun r : ℕ × List Bool => r.1.unpair.1) :=
    (Computable.fst.comp (Computable.unpair.comp
      (Computable.fst : Computable (Prod.fst : ℕ × List Bool → ℕ)))).of_eq fun _ => rfl
  have hf2 : Computable (fun r : ℕ × List Bool => r.1.unpair.2.unpair.2) :=
    (Computable.snd.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp
        (Computable.fst : Computable (Prod.fst : ℕ × List Bool → ℕ)))))).of_eq fun _ => rfl
  have hsing : Computable (fun r : ℕ × List Bool => [r.1.unpair.1]) :=
    (Computable.list_cons.comp hf1 (Computable.const ([] : List ℕ))).of_eq fun _ => rfl
  have hbc : Computable (fun r : ℕ × List Bool => bitCard r.2 [r.1.unpair.1]) :=
    (computable_bitCard.comp
      ((Computable.snd : Computable (Prod.snd : ℕ × List Bool → List Bool)).pair hsing)).of_eq
      fun _ => rfl
  have hT2 : Computable (fun r : ℕ × List Bool => !T' r.2) :=
    (computable_bnot (hT'_comp.comp
      (Computable.snd : Computable (Prod.snd : ℕ × List Bool → List Bool)))).of_eq fun _ => rfl
  have hcheckFlat : Computable (fun r : ℕ × List Bool =>
      !T' r.2 || !decide (bitCard r.2 [r.1.unpair.1] = r.1.unpair.2.unpair.2)) :=
    (computable_bor hT2 (computable_bnot (computable_beq hbc hf2))).of_eq fun _ => rfl
  have hallArg : Computable (fun z : ℕ => allBitstrings z.unpair.2.unpair.1) :=
    (computable_allBitstrings.comp
      (Computable.fst.comp (Computable.unpair.comp
        (Computable.snd.comp Computable.unpair)))).of_eq fun _ => rfl
  have hallFlat : Computable (fun z : ℕ =>
      (allBitstrings z.unpair.2.unpair.1).all
        (fun σ => !T' σ || !decide (bitCard σ [z.unpair.1] = z.unpair.2.unpair.2))) :=
    (computable_list_all hallArg hcheckFlat).of_eq fun _ => rfl
  have hall : Computable (fun q : ℕ × ℕ =>
      (allBitstrings q.2.unpair.1).all
        (fun σ => !T' σ || !decide (bitCard σ [q.1] = q.2.unpair.2))) :=
    (hallFlat.comp hpack).of_eq fun q => by simp [Nat.unpair_pair]
  have hh : Computable (fun q : ℕ × ℕ => q.2.unpair.1) :=
    (Computable.fst.comp (Computable.unpair.comp
      (Computable.snd : Computable (Prod.snd : ℕ × ℕ → ℕ)))).of_eq fun _ => rfl
  have hb : Computable (fun q : ℕ × ℕ => q.2.unpair.2) :=
    (Computable.snd.comp (Computable.unpair.comp
      (Computable.snd : Computable (Prod.snd : ℕ × ℕ → ℕ)))).of_eq fun _ => rfl
  have h1 : Computable (fun q : ℕ × ℕ => decide (q.2.unpair.2 ≤ 1)) :=
    (computable_le hb (Computable.const 1)).of_eq fun _ => rfl
  have h2 : Computable (fun q : ℕ × ℕ => decide (q.1 < q.2.unpair.1)) :=
    (computable_lt (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ)) hh).of_eq fun _ => rfl
  exact (computable_band h1 (computable_band h2 hall)).of_eq fun _ => rfl

/-- If `A` is the unique infinite path in a computable prefix-closed binary tree `T` extending
some finite prefix `bitPrefix A M`, then `A` is computable. -/
theorem isolated_path_computable {T : List Bool → Bool} (hT_comp : Computable T)
    (hT : PrefixClosed T) {A : ℕ → Bool} (hA : IsInfPath T A) (M : ℕ)
    (hIso : ∀ X : ℕ → Bool, IsInfPath T X → bitPrefix X M = bitPrefix A M → X = A) :
    Computable A := by
  let Afin : ℕ → Bool := fun i => if decide (i < M) = true then A i else false
  have hAfin : Computable Afin :=
    computable_of_finite_support M fun i hi => by
      simp [Afin, show ¬(i < M) by omega]
  let T' : List Bool → Bool := fun σ =>
    T σ && allBelow (fun i => decide (σ.getD i false = Afin i)) (min σ.length M)
  have hT'_closed : PrefixClosed T' := by
    intro σ b h
    simp only [T', Bool.and_eq_true, allBelow_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨hT σ b h.1, fun i hi => ?_⟩
    have hi1 : i < σ.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hi2 : i < min (σ ++ [b]).length M := by
      simp only [List.length_append, List.length_singleton]
      exact lt_min (Nat.lt_succ_of_lt hi1) (lt_of_lt_of_le hi (Nat.min_le_right _ _))
    have hget := h.2 i hi2
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1] using hget
  have hT'_path : ∀ X : ℕ → Bool, IsInfPath T' X ↔ IsInfPath T X ∧ bitPrefix X M = bitPrefix A M := by
    intro X
    constructor
    · intro hX
      refine ⟨fun L => (Bool.and_eq_true _ _ |>.mp (hX L)).1, ?_⟩
      apply List.ext_getElem (by simp)
      intro i hi _
      have hiM : i < M := by simpa using hi
      have hM := (Bool.and_eq_true _ _ |>.mp (hX M)).2
      rw [allBelow_eq_true] at hM
      have hMi := hM i (by simp [hiM])
      simp only [decide_eq_true_eq, Afin, hiM, ↓reduceIte] at hMi
      rw [bitPrefix_getD X hiM] at hMi
      simp [bitPrefix, hMi]
    · rintro ⟨hXT, hpref⟩ L
      simp only [T', Bool.and_eq_true, allBelow_eq_true, decide_eq_true_eq]
      refine ⟨hXT L, fun i hi => ?_⟩
      have hiL : i < L := by simpa using lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hiM : i < M := lt_of_lt_of_le hi (Nat.min_le_right _ _)
      rw [bitPrefix_getD X hiL]
      have hget := congrArg (fun l => l.getD i false) hpref
      rw [bitPrefix_getD X hiM, bitPrefix_getD A hiM] at hget
      simp [Afin, hiM, hget]
  have hT'_comp : Computable T' := by
    have hmin : Computable (fun σ : List Bool => min σ.length M) :=
      (computable_ite_bool (computable_le Computable.list_length (Computable.const M))
        Computable.list_length (Computable.const M)).of_eq fun σ => by
          by_cases h : σ.length ≤ M
          · simp [h]
          · have hlt : M ≤ σ.length := by omega
            simp [h, hlt]
    have hpred : Computable (fun q : List Bool × ℕ => decide (q.1.getD q.2 false = Afin q.2)) :=
      computable_beq
        (computable_list_getD Computable.fst Computable.snd (Computable.const false))
        (hAfin.comp Computable.snd)
    exact computable_band hT_comp (computable_allBelow hpred hmin)
  have hex : ∀ x : ℕ, ∃ p : ℕ, treeAvoidsSingleton T' x p = true := by
    intro x
    let m := if A x = true then 0 else 1
    have hNo : ∀ X : ℕ → Bool, IsInfPath T' X → cardA X [x] ≠ m := by
      intro X hX
      rcases (hT'_path X).mp hX with ⟨hXT, hpref⟩
      have hXA : X = A := hIso X hXT hpref
      rw [hXA]
      cases hAx : A x <;> simp [cardA, m, hAx]
    rcases konig_compactness_avoidance hT'_closed [x] m hNo with ⟨h, hxh, hall⟩
    refine ⟨Nat.pair h m, ?_⟩
    simp only [treeAvoidsSingleton, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨by dsimp [m]; cases A x <;> decide, hxh x (by simp), fun σ hσ => ?_⟩
    by_cases hTσ : T' σ = true
    · exact Or.inr (hall σ hσ hTσ)
    · exact Or.inl (by cases h : T' σ <;> simp_all)
  let findExcl : ℕ → ℕ := fun x => Nat.find (hex x)
  have hfind_spec : ∀ x, treeAvoidsSingleton T' x (findExcl x) = true :=
    fun x => Nat.find_spec (hex x)
  have hfind : Computable findExcl :=
    Computable.find (P := fun x p => treeAvoidsSingleton T' x p = true)
      (Computable.computablePred (p := fun q : ℕ × ℕ => treeAvoidsSingleton T' q.1 q.2 = true)
        ((computable_treeAvoidsSingleton hT'_comp).of_eq fun q => by
          cases treeAvoidsSingleton T' q.1 q.2 <;> rfl)) hex
  refine (computable_beq (Computable.snd.comp (Computable.unpair.comp hfind))
    (Computable.const 0)).of_eq fun x => ?_
  have hspec := hfind_spec x
  simp only [treeAvoidsSingleton, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hspec
  rcases hspec with ⟨hb1, hxh, hall⟩
  have hA' : IsInfPath T' A := (hT'_path A).mpr ⟨hA, rfl⟩
  have hmem : bitPrefix A (findExcl x).unpair.1 ∈ allBitstrings (findExcl x).unpair.1 :=
    mem_allBitstrings.mpr (bitPrefix_length A _)
  have havoid := hall (bitPrefix A (findExcl x).unpair.1) hmem
  have hneq : cardA A [x] ≠ (findExcl x).unpair.2 := by
    rcases havoid with hF | hne
    · exact absurd (hA' (findExcl x).unpair.1) (by rw [hF]; decide)
    · rwa [bitCard_bitPrefix A (fun y hy => by simp at hy; subst hy; exact hxh)] at hne
  show decide ((findExcl x).unpair.2 = 0) = A x
  have h01 : (findExcl x).unpair.2 = 0 ∨ (findExcl x).unpair.2 = 1 := by omega
  cases hAx : A x with
  | true =>
    have hc : cardA A [x] = 1 := by simp [cardA, hAx]
    rw [hc] at hneq
    rcases h01 with h0 | h1
    · simp [h0]
    · exact absurd h1.symm hneq
  | false =>
    have hc : cardA A [x] = 0 := by simp [cardA, hAx]
    rw [hc] at hneq
    rcases h01 with h0 | h1
    · exact absurd h0.symm hneq
    · simp [h1]

/-- Enumerates all strictly increasing `k`-tuples of natural numbers strictly below `L`. -/
def incTuples : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | k + 1, L + 1 => incTuples (k + 1) L ++ (incTuples k L).map (fun xs => xs ++ [L])

/-- Every tuple in `incTuples k L` has length `k`, is strictly increasing, and has entries `< L`. -/
theorem mem_incTuples {k L : ℕ} {xs : List ℕ} :
    xs ∈ incTuples k L ↔ xs.length = k ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x < L := by
  induction L generalizing k xs with
  | zero =>
    cases k with
    | zero =>
      simp only [incTuples, List.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨rfl, _, _⟩; rfl
    | succ k' =>
      simp only [incTuples, List.not_mem_nil, false_iff, not_and]
      intro hlen _ hlt
      cases xs with
      | nil => simp at hlen
      | cons a _ => exact absurd (hlt a (by simp)) (Nat.not_lt_zero a)
  | succ L ih =>
    cases k with
    | zero =>
      simp only [incTuples, List.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨rfl, _, _⟩; rfl
    | succ k' =>
      simp only [incTuples, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨hlen, hpw, hlt⟩ | ⟨ys, ⟨hlen, hpw, hlt⟩, rfl⟩)
        · exact ⟨hlen, hpw, fun x hx => Nat.lt_succ_of_lt (hlt x hx)⟩
        · refine ⟨by simp [hlen], ?_, fun x hx => ?_⟩
          · rw [List.pairwise_append]
            refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
            simp at hb; subst hb
            exact hlt a ha
          · simp at hx
            rcases hx with hys | rfl
            · exact Nat.lt_succ_of_lt (hlt x hys)
            · exact Nat.lt_succ_self x
      · rintro ⟨hlen, hpw, hlt⟩
        by_cases hL : L ∈ xs
        · right
          cases hrev : xs.reverse with
          | nil =>
            have : xs = [] := List.reverse_eq_nil_iff.mp hrev
            subst this; simp at hlen
          | cons b rest =>
            have hxs : xs = rest.reverse ++ [b] := by
              have := congrArg List.reverse hrev; simpa using this
            have hb_eq : b = L := by
              have hb_lt : b < L + 1 := hlt b (by rw [hxs]; simp)
              have hpw' := hpw
              rw [hxs, List.pairwise_append] at hpw'
              rw [hxs, List.mem_append] at hL
              rcases hL with hLrest | hLb
              · have hLb_lt : L < b := hpw'.2.2 L hLrest b (by simp)
                omega
              · simp at hLb; exact hLb.symm
            rw [hb_eq] at hxs
            rw [hxs, List.pairwise_append] at hpw
            have hlen_rest : rest.reverse.length = k' := by
              have h1 := congrArg List.length hxs
              simp only [List.length_append, List.length_singleton, List.length_reverse] at h1
              simp only [List.length_reverse]
              omega
            exact ⟨rest.reverse, ⟨hlen_rest, hpw.1, fun x hx => hpw.2.2 x hx L (by simp)⟩, hxs.symm⟩
        · left
          refine ⟨hlen, hpw, fun x hx => ?_⟩
          have := hlt x hx
          have hne : x ≠ L := fun heq => hL (heq ▸ hx)
          omega

/-- `incTuples k L` is computable in `L` for any fixed `k`. -/
theorem computable_incTuples (k : ℕ) : Computable (incTuples k) := by
  induction k with
  | zero =>
    exact (Computable.const ([[]] : List (List ℕ))).of_eq fun L => by cases L <;> rfl
  | succ k ih =>
    have hstep : Computable (fun q : ℕ × (ℕ × List (List ℕ)) =>
        q.2.2 ++ (incTuples k q.2.1).map (fun xs => xs ++ [q.2.1])) :=
      Computable.list_append.comp
        (Computable.snd.comp Computable.snd)
        (computable_list_map (ih.comp (Computable.fst.comp Computable.snd))
          (Computable.list_concat.comp Computable.snd
            (Computable.fst.comp (Computable.snd.comp Computable.fst))))
    exact (Computable.nat_rec Computable.id (Computable.const ([] : List (List ℕ))) hstep.to₂).of_eq
      fun L => by
        induction L with
        | zero => rfl
        | succ L' ihL =>
          show Nat.rec ([] : List (List ℕ))
              (fun j ih => ih ++ (incTuples k j).map (fun xs => xs ++ [j])) L' ++
              (incTuples k L').map (fun xs => xs ++ [L']) =
            incTuples (k + 1) L' ++ (incTuples k L').map (fun xs => xs ++ [L'])
          have ihL' : Nat.rec ([] : List (List ℕ))
              (fun j ih => ih ++ (incTuples k j).map (fun xs => xs ++ [j])) L' =
            incTuples (k + 1) L' := ihL
          rw [ihL']

/-- Consistency binary tree `exclTree excl n` for a total `n`-cardinality excluder `excl`:
a bitstring `σ` is accepted iff every strictly increasing `n`-tuple below `σ.length` avoids
cardinality `excl S`. -/
def exclTree (excl : List ℕ → ℕ) (n : ℕ) (σ : List Bool) : Bool :=
  (incTuples n σ.length).all (fun S => !decide (bitCard σ S = excl S))

/-- `exclTree excl n` is prefix-closed. -/
theorem exclTree_prefixClosed (excl : List ℕ → ℕ) (n : ℕ) : PrefixClosed (exclTree excl n) := by
  intro σ b h
  simp only [exclTree, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  intro S hS
  rcases mem_incTuples.mp hS with ⟨hlen, hpw, hlt⟩
  have hS' : S ∈ incTuples n (σ ++ [b]).length :=
    mem_incTuples.mpr ⟨hlen, hpw, fun x hx => by simp; exact Nat.lt_succ_of_lt (hlt x hx)⟩
  have hne := h S hS'
  rwa [bitCard_append_left hlt] at hne

/-- `exclTree excl n` is computable when `excl` is computable. -/
theorem computable_exclTree {excl : List ℕ → ℕ} (hexcl : Computable excl) (n : ℕ) :
    Computable (exclTree excl n) :=
  computable_list_all ((computable_incTuples n).comp Computable.list_length)
    (computable_bnot (computable_beq computable_bitCard (hexcl.comp Computable.snd)))

/-- If `excl` is a total `n`-cardinality excluder for `A`, then `A` is an infinite path in
`exclTree excl n`. -/
theorem isInfPath_exclTree {excl : List ℕ → ℕ} {n : ℕ} {A : ℕ → Bool}
    (hspec : ∀ xs : List ℕ, xs.length = n → xs.Nodup → excl xs ≤ n ∧ excl xs ≠ cardA A xs) :
    IsInfPath (exclTree excl n) A := by
  intro L
  simp only [exclTree, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro S hS
  rw [bitPrefix_length] at hS
  rcases mem_incTuples.mp hS with ⟨hlen, hpw, hlt⟩
  rw [bitCard_bitPrefix A hlt]
  have hnd : S.Nodup := hpw.imp (fun {a b} h => ne_of_lt h)
  exact (hspec S hlen hnd).2.symm

/-- Exact characterization of infinite paths in `exclTree excl n`. -/
theorem isInfPath_exclTree_iff {excl : List ℕ → ℕ} {n : ℕ} {X : ℕ → Bool} :
    IsInfPath (exclTree excl n) X ↔
      ∀ S : List ℕ, S.length = n → S.Pairwise (· < ·) → cardA X S ≠ excl S := by
  constructor
  · intro hX S hlen hpw
    let L := listMax S + 1
    have hlt : ∀ x ∈ S, x < L := fun x hx => Nat.lt_succ_of_le (mem_le_listMax hx)
    have hL := hX L
    simp only [exclTree, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hL
    have hSmem : S ∈ incTuples n (bitPrefix X L).length := by
      rw [bitPrefix_length]; exact mem_incTuples.mpr ⟨hlen, hpw, hlt⟩
    simpa [bitCard_bitPrefix X hlt] using hL S hSmem
  · intro h L
    simp only [exclTree, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    intro S hS
    rw [bitPrefix_length] at hS
    rcases mem_incTuples.mp hS with ⟨hlen, hpw, hlt⟩
    rw [bitCard_bitPrefix X hlt]
    exact h S hlen hpw

/-- Checks whether `enum S` has enumerated `v` by stage `< bound`. -/
def enumHitsBy (enum : List ℕ → ℕ → Option ℕ) (S : List ℕ) (bound v : ℕ) : Bool :=
  anyBelow (fun s => decide (enum S s = some v)) bound

/-- `enumHitsBy` is monotone in `bound`. -/
theorem enumHitsBy_mono (enum : List ℕ → ℕ → Option ℕ) (S : List ℕ) {b₁ b₂ v : ℕ}
    (hle : b₁ ≤ b₂) (h : enumHitsBy enum S b₁ v = true) :
    enumHitsBy enum S b₂ v = true := by
  rw [enumHitsBy, anyBelow_eq_true] at h ⊢
  rcases h with ⟨s, hs, hval⟩
  exact ⟨s, lt_of_lt_of_le hs hle, hval⟩

/-- Checks whether `enum S` has enumerated every value in `{0, …, n} \ {m}` by stage `< bound`. -/
def enumExcludesBy (enum : List ℕ → ℕ → Option ℕ) (n : ℕ) (S : List ℕ) (bound m : ℕ) : Bool :=
  allBelow (fun v => decide (v = m) || enumHitsBy enum S bound v) (n + 1)

/-- `enumExcludesBy` is monotone in `bound`. -/
theorem enumExcludesBy_mono (enum : List ℕ → ℕ → Option ℕ) (n : ℕ) (S : List ℕ) {b₁ b₂ m : ℕ}
    (hle : b₁ ≤ b₂) (h : enumExcludesBy enum n S b₁ m = true) :
    enumExcludesBy enum n S b₂ m = true := by
  rw [enumExcludesBy, allBelow_eq_true] at h ⊢
  intro v hv
  have hv1 := h v hv
  simp only [Bool.or_eq_true] at hv1 ⊢
  rcases hv1 with heq | hhit
  · exact Or.inl heq
  · exact Or.inr (enumHitsBy_mono enum S hle hhit)

/-- Consistency binary tree `reTree enum n` for an r.e. `n`-cardinality enumerator `enum`:
a bitstring `σ` is accepted iff for every strictly increasing `n`-tuple `S` below `σ.length`
and every `m ≤ n`, if `enum S` has enumerated all values in `{0, …, n} \ {m}` by stage
`σ.length`, then `bitCard σ S ≠ m`. -/
def reTree (enum : List ℕ → ℕ → Option ℕ) (n : ℕ) (σ : List Bool) : Bool :=
  (incTuples n σ.length).all (fun S =>
    allBelow (fun m => !enumExcludesBy enum n S σ.length m || !decide (bitCard σ S = m)) (n + 1))

/-- `reTree enum n` is prefix-closed. -/
theorem reTree_prefixClosed (enum : List ℕ → ℕ → Option ℕ) (n : ℕ) :
    PrefixClosed (reTree enum n) := by
  intro σ b h
  simp only [reTree, List.all_eq_true, allBelow_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  intro S hS m hm
  rcases mem_incTuples.mp hS with ⟨hlen, hpw, hlt⟩
  have hS' : S ∈ incTuples n (σ ++ [b]).length :=
    mem_incTuples.mpr ⟨hlen, hpw, fun x hx => by simp; exact Nat.lt_succ_of_lt (hlt x hx)⟩
  rcases h S hS' m hm with hnotex | hne
  · left
    by_contra hex
    have hex' : enumExcludesBy enum n S σ.length m = true := by
      cases hval : enumExcludesBy enum n S σ.length m <;> simp_all
    have hmon := enumExcludesBy_mono enum n S (by simp : σ.length ≤ (σ ++ [b]).length) hex'
    rw [hnotex] at hmon
    cases hmon
  · right
    rwa [bitCard_append_left hlt] at hne

/-- `enumHitsBy` is computable as a function of `(S, Nat.pair bound v)`. -/
theorem computable_enumHitsBy_packed {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2)) :
    Computable (fun q : List ℕ × ℕ => enumHitsBy enum q.1 q.2.unpair.1 q.2.unpair.2) := by
  have hchk : Computable (fun r : (List ℕ × ℕ) × ℕ =>
      decide (enum r.1.1 r.2 = some r.1.2.unpair.2)) :=
    computable_beq
      (henum.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.option_some.comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))))
  exact computable_anyBelow hchk
    (Computable.fst.comp (Computable.unpair.comp Computable.snd))

/-- `enumExcludesBy` is computable as a function of `(S, Nat.pair bound m)`. -/
theorem computable_enumExcludesBy_packed {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2)) (n : ℕ) :
    Computable (fun q : List ℕ × ℕ => enumExcludesBy enum n q.1 q.2.unpair.1 q.2.unpair.2) := by
  have hhits := computable_enumHitsBy_packed henum
  have hchk : Computable (fun r : (List ℕ × ℕ) × ℕ =>
      decide (r.2 = r.1.2.unpair.2) || enumHitsBy enum r.1.1 r.1.2.unpair.1 r.2) := by
    have hbm : Computable (fun r : (List ℕ × ℕ) × ℕ =>
        Nat.pair r.1.2.unpair.1 r.2) :=
      Primrec₂.natPair.to_comp.comp
        (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
        Computable.snd
    have hhit' : Computable (fun r : (List ℕ × ℕ) × ℕ =>
        enumHitsBy enum r.1.1 r.1.2.unpair.1 r.2) :=
      (hhits.comp ((Computable.fst.comp Computable.fst).pair hbm)).of_eq fun r => by
        simp [Nat.unpair_pair]
    exact computable_bor
      (computable_beq Computable.snd
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))))
      hhit'
  exact computable_allBelow hchk (Computable.const (n + 1))

/-- `reTree enum n` is computable when `enum` is computable. -/
theorem computable_reTree {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2)) (n : ℕ) :
    Computable (reTree enum n) := by
  have hexcl := computable_enumExcludesBy_packed henum n
  have hpack : Computable (fun q : (List Bool × List ℕ) × ℕ =>
      (q.1.2, Nat.pair q.1.1.length q.2)) :=
    (Computable.snd.comp Computable.fst).pair
      (Primrec₂.natPair.to_comp.comp
        (Computable.list_length.comp (Computable.fst.comp Computable.fst))
        Computable.snd)
  have hexcl' : Computable (fun q : (List Bool × List ℕ) × ℕ =>
      enumExcludesBy enum n q.1.2 q.1.1.length q.2) :=
    (hexcl.comp hpack).of_eq fun q => by simp [Nat.unpair_pair]
  have hinner : Computable (fun q : (List Bool × List ℕ) × ℕ =>
      !enumExcludesBy enum n q.1.2 q.1.1.length q.2 || !decide (bitCard q.1.1 q.1.2 = q.2)) :=
    computable_bor (computable_bnot hexcl')
      (computable_bnot (computable_beq (computable_bitCard.comp Computable.fst) Computable.snd))
  have hallm : Computable (fun p : List Bool × List ℕ =>
      allBelow (fun m => !enumExcludesBy enum n p.2 p.1.length m || !decide (bitCard p.1 p.2 = m))
        (n + 1)) :=
    computable_allBelow hinner (Computable.const (n + 1))
  exact computable_list_all ((computable_incTuples n).comp Computable.list_length) hallm

/-- If `enum` is an r.e. `n`-cardinality enumerator for `A`, then `A` is an infinite path in
`reTree enum n`. -/
theorem isInfPath_reTree {enum : List ℕ → ℕ → Option ℕ} {n : ℕ} {A : ℕ → Bool}
    (hspec : ∀ xs : List ℕ, xs.length = n → xs.Nodup →
      (∀ s v, enum xs s = some v → v ≤ n) ∧
      (∃ s, enum xs s = some (cardA A xs)) ∧
      (∃ m ≤ n, ∀ s, enum xs s ≠ some m)) :
    IsInfPath (reTree enum n) A := by
  intro L
  simp only [reTree, List.all_eq_true, allBelow_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  intro S hS m hm
  rw [bitPrefix_length] at hS ⊢
  rcases mem_incTuples.mp hS with ⟨hlen, hpw, hlt⟩
  by_cases hex : enumExcludesBy enum n S L m = true
  · right
    rw [bitCard_bitPrefix A hlt]
    intro heq
    have hnd : S.Nodup := hpw.imp (fun {a b} h => ne_of_lt h)
    rcases hspec S hlen hnd with ⟨_, ⟨sA, hsA⟩, m₀, hm₀, hmiss⟩
    by_cases hmm : m₀ = m
    · subst hmm
      exact hmiss sA (heq ▸ hsA)
    · rw [enumExcludesBy, allBelow_eq_true] at hex
      have hhit := hex m₀ (Nat.lt_succ_of_le hm₀)
      simp only [Bool.or_eq_true, decide_eq_true_eq, hmm, false_or, enumHitsBy,
        anyBelow_eq_true] at hhit
      rcases hhit with ⟨s, _, hs⟩
      exact hmiss s hs
  · left
    cases h : enumExcludesBy enum n S L m <;> simp_all

/-- Exact characterization of infinite paths in `reTree enum n`. -/
theorem isInfPath_reTree_iff {enum : List ℕ → ℕ → Option ℕ} {n : ℕ} {X : ℕ → Bool} :
    IsInfPath (reTree enum n) X ↔
      ∀ S : List ℕ, S.length = n → S.Pairwise (· < ·) → ∀ m ≤ n,
        (∀ v ≤ n, v ≠ m → ∃ s, enum S s = some v) → cardA X S ≠ m := by
  constructor
  · intro hX S hlen hpw m hm hall
    have hexL : ∀ k ≤ n + 1, ∃ L, ∀ v < k, v ≠ m → ∃ s < L, enum S s = some v := by
      intro k hk
      induction k with
      | zero => exact ⟨0, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
      | succ j ih =>
        rcases ih (Nat.le_of_lt hk) with ⟨L1, hL1⟩
        by_cases hjm : j = m
        · refine ⟨L1, fun v hv hvm => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · exact hL1 v hlt hvm
          · exact absurd hjm hvm
        · rcases hall j (Nat.lt_succ_iff.mp hk) hjm with ⟨sj, hsj⟩
          refine ⟨max L1 (sj + 1), fun v hv hvm => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · rcases hL1 v hlt hvm with ⟨s, hs, he⟩
            exact ⟨s, lt_of_lt_of_le hs (le_max_left _ _), he⟩
          · exact ⟨sj, lt_of_lt_of_le (Nat.lt_succ_self sj) (le_max_right _ _), hsj⟩
    rcases hexL (n + 1) (le_refl _) with ⟨L0, hL0⟩
    let L := max L0 (listMax S + 1)
    have hlt : ∀ x ∈ S, x < L := fun x hx =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (mem_le_listMax hx)) (le_max_right _ _)
    have hexcl : enumExcludesBy enum n S L m = true := by
      rw [enumExcludesBy, allBelow_eq_true]
      intro v hv
      by_cases hvm : v = m
      · simp [hvm]
      · rcases hL0 v hv hvm with ⟨s, hs, he⟩
        simp only [Bool.or_eq_true, enumHitsBy, anyBelow_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨s, lt_of_lt_of_le hs (le_max_left _ _), he⟩
    have hXL := hX L
    simp only [reTree, List.all_eq_true, allBelow_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hXL
    have hSmem : S ∈ incTuples n (bitPrefix X L).length := by
      rw [bitPrefix_length]; exact mem_incTuples.mpr ⟨hlen, hpw, hlt⟩
    rcases hXL S hSmem m (Nat.lt_succ_of_le hm) with hF | hne
    · rw [bitPrefix_length] at hF
      rw [hexcl] at hF
      cases hF
    · rwa [bitCard_bitPrefix X hlt] at hne
  · intro h L
    simp only [reTree, List.all_eq_true, allBelow_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    intro S hS m hm
    rw [bitPrefix_length] at hS ⊢
    rcases mem_incTuples.mp hS with ⟨hlen, hpw, hlt⟩
    by_cases hex : enumExcludesBy enum n S L m = true
    · right
      rw [bitCard_bitPrefix X hlt]
      refine h S hlen hpw m (Nat.lt_succ_iff.mp hm) fun v hv hvm => ?_
      rw [enumExcludesBy, allBelow_eq_true] at hex
      have hhit := hex v (Nat.lt_succ_of_le hv)
      simp only [Bool.or_eq_true, decide_eq_true_eq, hvm, false_or, enumHitsBy,
        anyBelow_eq_true] at hhit
      rcases hhit with ⟨s, _, hs⟩
      exact ⟨s, hs⟩
    · left
      cases hval : enumExcludesBy enum n S L m <;> simp_all

/-! ## Section 5: Full All-`n` R.E. Cardinality Theorem for R.E. and Co-R.E. Sets -/

/-- Counts how many elements of `ys` have been witnessed by `f : ℕ × ℕ → Bool` by stage `< s`. -/
def countWitnessedBy (f : ℕ × ℕ → Bool) (ys : List ℕ) (s : ℕ) : ℕ :=
  (ys.filter (fun y => anyBelow (fun t => f (y, t)) s)).length

/-- `countWitnessedBy` is computable. -/
theorem computable_countWitnessedBy {f : ℕ × ℕ → Bool} (hf : Computable f) :
    Computable (fun p : List ℕ × ℕ => countWitnessedBy f p.1 p.2) := by
  have hpred : Computable (fun q : (List ℕ × ℕ) × ℕ => anyBelow (fun t => f (q.2, t)) q.1.2) :=
    computable_anyBelow
      (hf.comp ((Computable.snd.comp Computable.fst).pair Computable.snd))
      (Computable.snd.comp Computable.fst)
  exact Computable.list_length.comp (computable_list_filter Computable.fst hpred)

/-- For an r.e. predicate `A` witnessed by `f`, `k ≤ cardA A ys` iff
`∃ s, k ≤ countWitnessedBy f ys s`. -/
theorem le_cardA_iff_exists_countWitnessedBy {A : ℕ → Bool} {f : ℕ × ℕ → Bool}
    (hiff : ∀ y, A y = true ↔ ∃ s, f (y, s) = true) (ys : List ℕ) (k : ℕ) :
    k ≤ cardA A ys ↔ ∃ s, k ≤ countWitnessedBy f ys s := by
  constructor
  · intro hk
    have hex : ∀ l : List ℕ, ∃ s, ∀ y ∈ l, A y = true → anyBelow (fun t => f (y, t)) s = true := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => by simp at h⟩
      | cons a rest ih =>
        rcases ih with ⟨s1, hs1⟩
        by_cases hAa : A a = true
        · rcases (hiff a).mp hAa with ⟨sa, hsa⟩
          refine ⟨max s1 (sa + 1), fun y hy hAy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hrest
          · rw [anyBelow_eq_true]
            exact ⟨sa, lt_of_lt_of_le (Nat.lt_succ_self sa) (le_max_right _ _), hsa⟩
          · have := hs1 y hrest hAy
            rw [anyBelow_eq_true] at this ⊢
            rcases this with ⟨t, ht, hft⟩
            exact ⟨t, lt_of_lt_of_le ht (le_max_left _ _), hft⟩
        · refine ⟨s1, fun y hy hAy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hrest
          · exact absurd hAy hAa
          · exact hs1 y hrest hAy
    rcases hex ys with ⟨s, hs⟩
    refine ⟨s, le_trans hk ?_⟩
    unfold cardA countWitnessedBy
    have hsub : ∀ l : List ℕ, (∀ y ∈ l, A y = true → anyBelow (fun t => f (y, t)) s = true) →
        (l.filter (fun y => A y)).length ≤
        (l.filter (fun y => anyBelow (fun t => f (y, t)) s)).length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        have hih := ih (fun y hy => hl y (by simp [hy]))
        cases hAa : A a with
        | false =>
          cases hb : anyBelow (fun t => f (a, t)) s <;> simp [List.filter, hAa, hb] <;> omega
        | true =>
          have ha := hl a (by simp) hAa
          simp [List.filter, hAa, ha]
          omega
    exact hsub ys hs
  · rintro ⟨s, hs⟩
    refine le_trans hs ?_
    unfold cardA countWitnessedBy
    have hsub : ∀ l : List ℕ,
        (l.filter (fun y => anyBelow (fun t => f (y, t)) s)).length ≤
        (l.filter (fun y => A y)).length := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        cases ha : anyBelow (fun t => f (a, t)) s with
        | false =>
          cases hAa : A a <;> simp [List.filter, ha, hAa] <;> omega
        | true =>
          have ha' := ha
          rw [anyBelow_eq_true] at ha
          rcases ha with ⟨t, _, hft⟩
          have hAa : A a = true := (hiff a).mpr ⟨t, hft⟩
          simp [List.filter, ha', hAa]
          omega
    exact hsub ys

/-- `List.Nodup` is computable on `List ℕ`. -/
theorem computable_list_nodup : Computable (fun l : List ℕ => decide l.Nodup) := by
  have hinner : Computable (fun p : (List ℕ × ℕ) × ℕ =>
      decide (p.1.2 = p.2) || !decide (p.1.1[p.1.2]? = p.1.1[p.2]?)) :=
    computable_bor
      (computable_beq (Computable.snd.comp Computable.fst) Computable.snd)
      (computable_bnot (computable_beq
        (Computable.list_getElem?.comp
          (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
        (Computable.list_getElem?.comp
          (Computable.fst.comp Computable.fst) Computable.snd)))
  have hmid : Computable (fun q : List ℕ × ℕ =>
      allBelow (fun j => decide (q.2 = j) || !decide (q.1[q.2]? = q.1[j]?)) q.1.length) :=
    computable_allBelow hinner (Computable.list_length.comp Computable.fst)
  have hchk := computable_allBelow hmid Computable.list_length
  refine hchk.of_eq fun l => ?_
  apply Bool.eq_iff_iff.mpr
  rw [allBelow_eq_true, decide_eq_true_eq, List.nodup_iff_injective_getElem]
  simp only [allBelow_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ hij
    ext
    by_contra hne
    rcases h i hi j hj with heq | hne'
    · exact hne heq
    · exact hne' (by simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hij])
  · intro hinj i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      intro heq
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at heq
      have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ := hinj (Option.some.inj heq)
      exact hij (congrArg Fin.val hfin)

/-- For any r.e. set `A`, the threshold predicate `k ≤ cardA A ys` is `REPred` in `(ys, k)`. -/
theorem rePred_le_cardA {A : ℕ → Bool} (hRE : REPred (fun x => A x = true)) :
    REPred (fun p : List ℕ × ℕ => p.2 ≤ cardA A p.1) := by
  rcases rePred_iff_exists_computable.mp hRE with ⟨fA, hfA, hfA_iff⟩
  have hcw : Computable (fun r : List ℕ × ℕ => countWitnessedBy fA r.1 r.2) :=
    computable_countWitnessedBy hfA
  have hcw_step : Computable (fun r : (ℕ × ℕ) × List ℕ =>
      decide (r.1.1.unpair.2 ≤ countWitnessedBy fA r.2 r.1.2)) :=
    (computable_le
      (Computable.snd.comp (Computable.unpair.comp
        (Computable.fst.comp (Computable.fst : Computable (Prod.fst : (ℕ × ℕ) × List ℕ → ℕ × ℕ)))))
      (hcw.comp ((Computable.snd : Computable (Prod.snd : (ℕ × ℕ) × List ℕ → List ℕ)).pair
        (Computable.snd.comp (Computable.fst : Computable (Prod.fst : (ℕ × ℕ) × List ℕ → ℕ × ℕ)))))).of_eq
      fun _ => rfl
  have hf_nat : Computable (fun q : ℕ × ℕ =>
      optElim (decode (α := List ℕ) q.1.unpair.1) false
        (fun ys => decide (q.1.unpair.2 ≤ countWitnessedBy fA ys q.2))) :=
    (computable_optElim
      (Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp
        (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ)))))
      (Computable.const false)
      hcw_step).of_eq fun _ => rfl
  have hre_nat : REPred (fun z : ℕ =>
      ∃ s, optElim (decode (α := List ℕ) z.unpair.1) false
        (fun ys => decide (z.unpair.2 ≤ countWitnessedBy fA ys s)) = true) :=
    rePred_exists_computable hf_nat
  have hpack : Computable (fun p : List ℕ × ℕ => Nat.pair (encode p.1) p.2) :=
    (Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp (Computable.fst : Computable (Prod.fst : List ℕ × ℕ → List ℕ)))
      (Computable.snd : Computable (Prod.snd : List ℕ × ℕ → ℕ))).of_eq fun _ => rfl
  refine (rePred_comp hre_nat hpack).of_eq fun p => ?_
  simp only [Nat.unpair_pair, encodek, optElim, decide_eq_true_eq]
  exact (le_cardA_iff_exists_countWitnessedBy hfA_iff p.1 p.2).symm

/-- **Full All-`n` R.E. Kummer Cardinality Theorem for R.E. Sets:** For every `n ≥ 1` and every
r.e. set `A : ℕ → Bool`, if `A` has an r.e. `n`-cardinality enumerator, then `A` is computable. -/
theorem kummer92_re_set_cardinality_theorem :
    ∀ n : ℕ, 1 ≤ n → ∀ A : ℕ → Bool,
      REPred (fun x => A x = true) → CardEnumRE n A → Computable A := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro _ A _ hCard
      exact cardEnumRE_one_computable hCard
    | succ m =>
      intro _ A hRE hCard
      rcases (cardEnumRE_iff_rePred (m + 2) A).mp hCard with ⟨R, hR, hspec⟩
      rcases rePred_iff_exists_computable.mp hRE with ⟨fA, hfA, hfA_iff⟩
      by_cases hCaseA :
          ∀ x : ℕ, A x = false →
            ∃ ys : List ℕ, ys.length = m + 1 ∧ ys.Nodup ∧ x ∉ ys ∧
              (∀ y ∈ ys, A y = true) ∧ (∀ v ≤ m + 1, R (x :: ys, v))
      · -- Case A: `A x = false` is r.e., so Post's theorem yields `Computable A`.
        have hneg : REPred (fun x => A x = false) := by
          let Qlist : ℕ × List ℕ → Prop := fun p =>
            (p.2.length = m + 1 ∧ p.2.Nodup ∧ p.1 ∉ p.2) ∧
            (∀ y ∈ p.2, A y = true) ∧ (∀ v ≤ m + 1, R (p.1 :: p.2, v))
          have h1 : REPred (fun p : ℕ × List ℕ =>
              p.2.length = m + 1 ∧ p.2.Nodup ∧ p.1 ∉ p.2) := by
            have hsnd : Computable (Prod.snd : ℕ × List ℕ → List ℕ) := Computable.snd
            have hfst : Computable (Prod.fst : ℕ × List ℕ → ℕ) := Computable.fst
            have hlen : Computable (fun p : ℕ × List ℕ => decide (p.2.length = m + 1)) :=
              computable_beq (Computable.list_length.comp hsnd) (Computable.const (m + 1))
            have hnotmem : Computable (fun p : ℕ × List ℕ => !decide (p.1 ∈ p.2)) :=
              computable_bnot (computable_list_mem hfst hsnd)
            have hband : Computable (fun p : ℕ × List ℕ =>
                decide (p.2.length = m + 1) && (decide p.2.Nodup && !decide (p.1 ∈ p.2))) :=
              computable_band hlen (computable_band (computable_list_nodup.comp hsnd) hnotmem)
            exact (Computable.computablePred (p := fun p : ℕ × List ℕ =>
              p.2.length = m + 1 ∧ p.2.Nodup ∧ p.1 ∉ p.2)
              (hband.of_eq fun p => by apply Bool.eq_iff_iff.mpr; simp)).to_re
          have h2 : REPred (fun p : ℕ × List ℕ => ∀ y ∈ p.2, A y = true) := by
            have h2list : REPred (fun ys : List ℕ => ∀ y ∈ ys, A y = true) := by
              have hf2 : Computable (fun q : List ℕ × ℕ =>
                  decide (q.1.length ≤ countWitnessedBy fA q.1 q.2)) :=
                computable_le (Computable.list_length.comp Computable.fst)
                  (computable_countWitnessedBy hfA)
              refine (rePred_exists_computable hf2).of_eq fun ys => ?_
              simp only [decide_eq_true_eq]
              rw [← le_cardA_iff_exists_countWitnessedBy hfA_iff ys ys.length]
              constructor
              · intro hle y hy
                have hself : ys.filter (fun z => A z) = ys :=
                  List.filter_eq_self.mpr (by
                    intro z hz
                    by_contra hAz
                    have hlt : (ys.filter (fun u => A u)).length < ys.length :=
                      List.length_filter_lt_length_iff_exists.mpr ⟨z, hz, hAz⟩
                    unfold cardA at hle
                    omega)
                exact List.filter_eq_self.mp hself y hy
              · intro hall
                rw [cardA_eq_length_of_all_true hall]
            exact rePred_comp h2list (Computable.snd : Computable (Prod.snd : ℕ × List ℕ → List ℕ))
          have h3 : REPred (fun p : ℕ × List ℕ => ∀ v ≤ m + 1, R (p.1 :: p.2, v)) := by
            have haux : ∀ k : ℕ, REPred (fun p : ℕ × List ℕ => ∀ v < k, R (p.1 :: p.2, v)) := by
              intro k
              induction k with
              | zero =>
                exact (Computable.computablePred (p := fun _ : ℕ × List ℕ => True)
                  (Computable.const true)).to_re.of_eq fun _ => by simp
              | succ j ihj =>
                refine (rePred_and ihj
                  (rePred_comp hR ((Computable.list_cons.comp Computable.fst Computable.snd).pair
                    (Computable.const j)))).of_eq fun p => ?_
                constructor
                · rintro ⟨h1', h2'⟩ v hv
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
                  · exact h1' v hlt
                  · exact h2'
                · intro h
                  exact ⟨fun v hv => h v (Nat.lt_succ_of_lt hv), h j (Nat.lt_succ_self j)⟩
            exact (haux (m + 2)).of_eq fun p => by
              constructor <;> intro h v hv <;> exact h v (by omega)
          have hQlist : REPred Qlist := rePred_and h1 (rePred_and h2 h3)
          rcases rePred_iff_exists_computable.mp hQlist with ⟨fQ, hfQ, hfQ_iff⟩
          have hfQ_flat : Computable (fun q : ℕ × ℕ =>
              optElim (decode (α := List ℕ) q.2.unpair.1) false
                (fun ys => fQ ((q.1, ys), q.2.unpair.2))) :=
            computable_optElim
              (Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
              (Computable.const false)
              (hfQ.comp (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
                (Computable.snd.comp (Computable.unpair.comp
                  (Computable.snd.comp Computable.fst)))))
          refine (rePred_exists_computable hfQ_flat).of_eq fun x => ?_
          constructor
          · rintro ⟨t, ht⟩
            dsimp only at ht
            cases hd : decode (α := List ℕ) t.unpair.1 with
            | none =>
              rw [hd] at ht
              simp [optElim] at ht
            | some ys =>
              rw [hd] at ht
              simp only [optElim] at ht
              rcases (hfQ_iff (x, ys)).mpr ⟨t.unpair.2, ht⟩ with ⟨⟨hlen, hnd, hnm⟩, hallA, hallR⟩
              cases hAx : A x with
              | false => rfl
              | true =>
                have hnd' : (x :: ys).Nodup := List.nodup_cons.mpr ⟨hnm, hnd⟩
                rcases hspec (x :: ys) (by simp [hlen]) hnd' with ⟨hhit, v, hv, hmiss⟩
                have hcard : cardA A (x :: ys) = m + 2 := by
                  rw [cardA_cons, hAx, cardA_eq_length_of_all_true hallA, hlen]
                  simp; omega
                rw [hcard] at hhit
                by_cases hvm : v = m + 2
                · exact absurd hhit (hvm ▸ hmiss)
                · exact absurd (hallR v (by omega)) hmiss
          · intro hAx
            rcases hCaseA x hAx with ⟨ys, hlen, hnd, hnm, hallA, hallR⟩
            rcases (hfQ_iff (x, ys)).mp ⟨⟨hlen, hnd, hnm⟩, hallA, hallR⟩ with ⟨s, hs⟩
            exact ⟨Nat.pair (encode ys) s, by simp [optElim, Nat.unpair_pair, hs]⟩
        exact computable_of_re_and_core A hRE hneg
      · -- Case B: `∃ x₀ ∉ A` giving an r.e. `(m + 1)`-cardinality enumerator on `ℕ \ {x₀}`.
        push Not at hCaseA
        rcases hCaseA with ⟨x₀, hx₀, hno⟩
        let shift : ℕ → ℕ := fun x => if decide (x < x₀) = true then x else x + 1
        have hshift_comp : Computable shift :=
          computable_ite_bool (computable_lt Computable.id (Computable.const x₀))
            Computable.id Computable.succ
        have hshift_inj : Function.Injective shift := by
          intro a b hab
          dsimp only [shift] at hab
          split_ifs at hab <;> simp only [decide_eq_true_eq] at * <;> omega
        have hshift_ne : ∀ x, shift x ≠ x₀ := by
          intro x; dsimp only [shift]; split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega
        let A' : ℕ → Bool := fun x => A (shift x)
        have hRE' : REPred (fun x => A' x = true) := rePred_comp hRE hshift_comp
        let R' : List ℕ × ℕ → Prop := fun p =>
          (p.2 < m + 1 ∧ R (x₀ :: p.1.map shift, p.2) ∧ p.2 ≤ cardA A (p.1.map shift)) ∨
          (p.2 = m + 1 ∧ p.2 ≤ cardA A (p.1.map shift))
        have hmapShift : Computable (fun l : List ℕ => l.map shift) :=
          computable_list_map Computable.id (hshift_comp.comp Computable.snd)
        have hcard_re : REPred (fun p : List ℕ × ℕ => p.2 ≤ cardA A (p.1.map shift)) :=
          rePred_comp (rePred_le_cardA hRE) ((hmapShift.comp Computable.fst).pair Computable.snd)
        have hR'_re : REPred R' :=
          rePred_or
            (rePred_and
              (Computable.computablePred (computable_lt Computable.snd (Computable.const (m + 1)))).to_re
              (rePred_and
                (rePred_comp hR
                  ((Computable.list_cons.comp (Computable.const x₀)
                    (hmapShift.comp Computable.fst)).pair Computable.snd))
                hcard_re))
            (rePred_and
              (Computable.computablePred (computable_beq Computable.snd (Computable.const (m + 1)))).to_re
              hcard_re)
        have hCard' : CardEnumRE (m + 1) A' := by
          refine (cardEnumRE_iff_rePred (m + 1) A').mpr ⟨R', hR'_re, ?_⟩
          intro xs hlen hnd
          let ys := xs.map shift
          have hylen : ys.length = m + 1 := by simp [ys, hlen]
          have hynd : ys.Nodup := hnd.map hshift_inj
          have hx0_nm : x₀ ∉ ys := by
            simp only [ys, List.mem_map, not_exists, not_and]
            intro a _ ha
            exact hshift_ne a ha
          have hcard_eq : cardA A' xs = cardA A ys := by
            unfold cardA A' ys
            rw [List.filter_map]
            simp [Function.comp_def]
          have hcard_cons : cardA A (x₀ :: ys) = cardA A ys := by
            rw [cardA_cons, hx₀]; simp
          rcases hspec (x₀ :: ys) (by simp [hylen]) (List.nodup_cons.mpr ⟨hx0_nm, hynd⟩) with
            ⟨hhit, _, _, _⟩
          rw [hcard_cons] at hhit
          have hle : cardA A ys ≤ m + 1 := hylen ▸ cardA_le_length A ys
          constructor
          · rw [hcard_eq]
            dsimp only [R']
            change (cardA A ys < m + 1 ∧ R (x₀ :: ys, cardA A ys) ∧ cardA A ys ≤ cardA A ys) ∨
              (cardA A ys = m + 1 ∧ cardA A ys ≤ cardA A ys)
            by_cases htop : cardA A ys = m + 1
            · exact Or.inr ⟨htop, le_refl _⟩
            · exact Or.inl ⟨by omega, hhit, le_refl _⟩
          · by_cases htop : cardA A ys = m + 1
            · have hallA : ∀ y ∈ ys, A y = true := by
                intro y hy
                by_contra hAy
                have hlt : (ys.filter (fun z => A z)).length < ys.length :=
                  List.length_filter_lt_length_iff_exists.mpr ⟨y, hy, hAy⟩
                unfold cardA at htop
                omega
              rcases hno ys hylen hynd hx0_nm hallA with ⟨v, hvle, hvmiss⟩
              have hvlt : v < m + 1 := by
                by_contra hge
                have hveq : v = m + 1 := by omega
                rw [hveq, ← htop] at hvmiss
                exact hvmiss hhit
              refine ⟨v, hvle, ?_⟩
              dsimp only [R']
              rintro (⟨_, hRv, _⟩ | ⟨hveq, _⟩)
              · exact hvmiss hRv
              · omega
            · refine ⟨m + 1, le_refl _, ?_⟩
              dsimp only [R']
              change ¬((m + 1 < m + 1 ∧ R (x₀ :: ys, m + 1) ∧ m + 1 ≤ cardA A ys) ∨
                (m + 1 = m + 1 ∧ m + 1 ≤ cardA A ys))
              rintro (⟨hlt, _, _⟩ | ⟨_, hge⟩)
              · omega
              · omega
        have hA'_comp : Computable A' := ih (Nat.succ_pos m) A' hRE' hCard'
        let unshift : ℕ → ℕ := fun x => if decide (x < x₀) = true then x else x - 1
        have hunshift_comp : Computable unshift :=
          computable_ite_bool (computable_lt Computable.id (Computable.const x₀))
            Computable.id (computable_sub Computable.id (Computable.const 1))
        refine computable_update_single (hA'_comp.comp hunshift_comp) x₀ fun x hx => ?_
        show A x = A (shift (unshift x))
        have hsu : shift (unshift x) = x := by
          by_cases hlt : x < x₀
          · simp [shift, unshift, hlt]
          · have hge : ¬(x - 1 < x₀) := by omega
            simp [shift, unshift, hlt, hge]
            omega
        rw [hsu]

/-- **Full All-`n` R.E. Kummer Cardinality Theorem for Co-R.E. Sets:** For every `n ≥ 1` and
every co-r.e. set `A : ℕ → Bool`, if `A` has an r.e. `n`-cardinality enumerator, then `A` is
computable. -/
theorem kummer92_core_set_cardinality_theorem {n : ℕ} (hn : 1 ≤ n) {A : ℕ → Bool}
    (hCoRE : REPred (fun x => A x = false)) (hCard : CardEnumRE n A) : Computable A := by
  have hRE_compl : REPred (fun x => (!A x) = true) :=
    hCoRE.of_eq fun x => by cases A x <;> simp
  have hComp_compl : Computable (fun x => !A x) :=
    kummer92_re_set_cardinality_theorem n hn (fun x => !A x) hRE_compl (cardEnumRE_compl hCard)
  exact (computable_bnot hComp_compl).of_eq fun x => by cases A x <;> rfl

/-! ## Section 6: Owings (1989) Full R.E. `n = 2` Cardinality Theorem -/

/-- On `reTree enum 2`, if `A` and `X` are infinite paths with distinct cardinalities on `[a, y]`,
then `enum` cannot enumerate the third value `v ∈ {0, 1, 2} \ {cardA A [a, y], cardA X [a, y]}`
on `sortList [a, y]`. -/
theorem reTree2_forbids_third {enum : List ℕ → ℕ → Option ℕ} {A X : ℕ → Bool}
    (hspec : ∀ xs : List ℕ, xs.length = 2 → xs.Nodup →
      (∀ s v, enum xs s = some v → v ≤ 2) ∧
      (∃ s, enum xs s = some (cardA A xs)) ∧
      (∃ m ≤ 2, ∀ s, enum xs s ≠ some m))
    (hX : IsInfPath (reTree enum 2) X)
    {a y : ℕ} (hay : a ≠ y) {v : ℕ} (hv : v ≤ 2)
    (hneA : v ≠ cardA A [a, y]) (hneX : v ≠ cardA X [a, y])
    (hAX : cardA A [a, y] ≠ cardA X [a, y]) :
    ∀ s, enum (sortList [a, y]) s ≠ some v := by
  intro s hs
  let S := sortList [a, y]
  have hnd2 : ([a, y] : List ℕ).Nodup := by simp [hay]
  have hSlen : S.length = 2 := by simp [S, sortList_length]
  have hSpw : S.Pairwise (· < ·) := sortList_pairwise_lt hnd2
  have hSnd : S.Nodup := hSpw.imp fun {p q} h => ne_of_lt h
  have hcA : cardA A S = cardA A [a, y] := cardA_perm A (sortList_perm [a, y])
  have hcX : cardA X S = cardA X [a, y] := cardA_perm X (sortList_perm [a, y])
  rcases hspec S hSlen hSnd with ⟨_, ⟨sA, hsA⟩, _, _, _⟩
  rw [hcA] at hsA
  have hcAle : cardA A [a, y] ≤ 2 := cardA_le_length A [a, y]
  have hcXle : cardA X [a, y] ≤ 2 := cardA_le_length X [a, y]
  have hall : ∀ u ≤ 2, u ≠ cardA X [a, y] → ∃ t, enum S t = some u := by
    intro u hu hne
    have hcases : u = cardA A [a, y] ∨ u = v := by omega
    rcases hcases with rfl | rfl
    · exact ⟨sA, hsA⟩
    · exact ⟨s, hs⟩
  have hforb := (isInfPath_reTree_iff.mp hX) S hSlen hSpw (cardA X [a, y]) hcXle hall
  exact hforb hcX

/-- Helper: `∃ s, enum (sortList [c, y]) s = some v` is `REPred` in `y`. -/
theorem rePred_enum_sorted_pair {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2)) (c v : ℕ) :
    REPred (fun y => ∃ s, enum (sortList [c, y]) s = some v) := by
  have hpair : Computable (fun y : ℕ => sortList [c, y]) :=
    primrec_sortList.to_comp.comp
      (Computable.list_cons.comp (Computable.const c)
        (Computable.list_cons.comp Computable.id (Computable.const [])))
  have hf : Computable (fun q : ℕ × ℕ => decide (enum (sortList [c, q.1]) q.2 = some v)) :=
    computable_beq (henum.comp ((hpair.comp Computable.fst).pair Computable.snd))
      (Computable.const (some v))
  exact (rePred_exists_computable hf).of_eq fun y => by simp

/-- **Owings (1989) Theorem (`owings89_cardEnumRE_two_computable`):** Every set `A : ℕ → Bool`
admitting an r.e. `2`-cardinality enumerator is computable. -/
theorem owings89_cardEnumRE_two_computable {A : ℕ → Bool} (hCard : CardEnumRE 2 A) :
    Computable A := by
  rcases hCard with ⟨enum, henum, hspec⟩
  have hT_closed : PrefixClosed (reTree enum 2) := reTree_prefixClosed enum 2
  have hT_comp : Computable (reTree enum 2) := computable_reTree henum 2
  have hA_path : IsInfPath (reTree enum 2) A := isInfPath_reTree hspec
  by_cases hUniq : ∀ X : ℕ → Bool, IsInfPath (reTree enum 2) X → X = A
  · exact isolated_path_computable hT_comp hT_closed hA_path 0 fun X hX _ => hUniq X hX
  · push Not at hUniq
    rcases hUniq with ⟨X, hX, hXne⟩
    have hdiff : ∃ a, X a ≠ A a := by
      by_contra hall
      push Not at hall
      exact hXne (funext hall)
    by_cases hBoth : (∃ a, A a = true ∧ X a = false) ∧ (∃ b, A b = false ∧ X b = true)
    · rcases hBoth with ⟨⟨a, hAa, hXa⟩, ⟨b, hAb, hXb⟩⟩
      have hpos_core : REPred (fun y =>
          (∃ s, enum (sortList [a, y]) s = some 2) ∧
          (∃ s, enum (sortList [b, y]) s = some 1)) :=
        rePred_and (rePred_enum_sorted_pair henum a 2) (rePred_enum_sorted_pair henum b 1)
      have hpos_eq : ∀ y, y ≠ a → y ≠ b →
          (A y = true ↔
            (∃ s, enum (sortList [a, y]) s = some 2) ∧
            (∃ s, enum (sortList [b, y]) s = some 1)) := by
        intro y hya hyb
        constructor
        · intro hAy
          have ha_nd : ([a, y] : List ℕ).Nodup := by simp [Ne.symm hya]
          have hb_nd : ([b, y] : List ℕ).Nodup := by simp [Ne.symm hyb]
          have hSa := hspec (sortList [a, y]) (by simp [sortList_length])
            ((sortList_pairwise_lt ha_nd).imp fun {p q} h => ne_of_lt h)
          have hSb := hspec (sortList [b, y]) (by simp [sortList_length])
            ((sortList_pairwise_lt hb_nd).imp fun {p q} h => ne_of_lt h)
          have hca : cardA A (sortList [a, y]) = 2 := by
            rw [cardA_perm A (sortList_perm [a, y])]; simp [cardA, hAa, hAy]
          have hcb : cardA A (sortList [b, y]) = 1 := by
            rw [cardA_perm A (sortList_perm [b, y])]; simp [cardA, hAb, hAy]
          exact ⟨hca ▸ hSa.2.1, hcb ▸ hSb.2.1⟩
        · rintro ⟨⟨sa, hsa⟩, ⟨sb, hsb⟩⟩
          cases hAy : A y with
          | true => rfl
          | false =>
            cases hXy : X y with
            | false =>
              have hforb := reTree2_forbids_third hspec hX (Ne.symm hya) (v := 2) (by omega)
                (by simp [cardA, hAa, hAy]) (by simp [cardA, hXa, hXy])
                (by simp [cardA, hAa, hAy, hXa, hXy])
              exact absurd hsa (hforb sa)
            | true =>
              have hforb := reTree2_forbids_third hspec hX (Ne.symm hyb) (v := 1) (by omega)
                (by simp [cardA, hAb, hAy]) (by simp [cardA, hXb, hXy])
                (by simp [cardA, hAb, hAy, hXb, hXy])
              exact absurd hsb (hforb sb)
      have hpos : REPred (fun y => A y = true) := by
        let P_fin : ℕ → Prop := fun y => (y = a ∧ A a = true) ∨ (y = b ∧ A b = true)
        have hPfin : REPred P_fin :=
          (Computable.computablePred (p := P_fin) (by
            have h1 := computable_beq Computable.id (Computable.const a)
            have h2 := computable_beq Computable.id (Computable.const b)
            exact (computable_bor (computable_band h1 (Computable.const (A a)))
              (computable_band h2 (Computable.const (A b)))).of_eq fun y => by
                apply Bool.eq_iff_iff.mpr; simp [P_fin])).to_re
        have hne_ab : REPred (fun y => y ≠ a ∧ y ≠ b) :=
          (Computable.computablePred ((computable_band
            (computable_bnot (computable_beq Computable.id (Computable.const a)))
            (computable_bnot (computable_beq Computable.id (Computable.const b)))).of_eq
            fun y => by apply Bool.eq_iff_iff.mpr; simp)).to_re
        refine (rePred_or hPfin (rePred_and hne_ab hpos_core)).of_eq fun y => ?_
        by_cases hya : y = a
        · subst hya; simp [P_fin, hAa]
        · by_cases hyb : y = b
          · subst hyb; simp [P_fin, hAb, hya]
          · simp [P_fin, hya, hyb, hpos_eq y hya hyb]
      exact kummer92_re_set_cardinality_theorem 2 (by omega) A hpos ⟨enum, henum, hspec⟩
    · by_cases hAsub : ∃ a, A a = true ∧ X a = false
      · rcases hAsub with ⟨a, hAa, hXa⟩
        have hXleA : ∀ y, A y = false → X y = false := by
          intro y hAy
          cases hXy : X y with
          | false => rfl
          | true => exact absurd ⟨⟨a, hAa, hXa⟩, ⟨y, hAy, hXy⟩⟩ hBoth
        have hpos_core : REPred (fun y => ∃ s, enum (sortList [a, y]) s = some 2) :=
          rePred_enum_sorted_pair henum a 2
        have hpos_eq : ∀ y, y ≠ a → (A y = true ↔ ∃ s, enum (sortList [a, y]) s = some 2) := by
          intro y hya
          constructor
          · intro hAy
            have ha_nd : ([a, y] : List ℕ).Nodup := by simp [Ne.symm hya]
            have hSa := hspec (sortList [a, y]) (by simp [sortList_length])
              ((sortList_pairwise_lt ha_nd).imp fun {p q} h => ne_of_lt h)
            have hca : cardA A (sortList [a, y]) = 2 := by
              rw [cardA_perm A (sortList_perm [a, y])]; simp [cardA, hAa, hAy]
            exact hca ▸ hSa.2.1
          · rintro ⟨s, hs⟩
            cases hAy : A y with
            | true => rfl
            | false =>
              have hXy : X y = false := hXleA y hAy
              have hforb := reTree2_forbids_third hspec hX (Ne.symm hya) (v := 2) (by omega)
                (by simp [cardA, hAa, hAy]) (by simp [cardA, hXa, hXy])
                (by simp [cardA, hAa, hAy, hXa, hXy])
              exact absurd hs (hforb s)
        have hpos : REPred (fun y => A y = true) := by
          have hPa : REPred (fun y => y = a) :=
            (Computable.computablePred (computable_beq Computable.id (Computable.const a))).to_re
          have hPna : REPred (fun y => y ≠ a) :=
            (Computable.computablePred ((computable_bnot
              (computable_beq Computable.id (Computable.const a))).of_eq
              fun y => by apply Bool.eq_iff_iff.mpr; simp)).to_re
          refine (rePred_or hPa (rePred_and hPna hpos_core)).of_eq fun y => ?_
          by_cases hya : y = a
          · subst hya; simp [hAa]
          · simp [hya, hpos_eq y hya]
        exact kummer92_re_set_cardinality_theorem 2 (by omega) A hpos ⟨enum, henum, hspec⟩
      · have hBsub : ∃ b, A b = false ∧ X b = true := by
          rcases hdiff with ⟨b, hb⟩
          cases hAb : A b with
          | false =>
            cases hXb : X b with
            | true => exact ⟨b, hAb, hXb⟩
            | false => exact absurd (hXb.trans hAb.symm) hb
          | true =>
            cases hXb : X b with
            | false => exact absurd ⟨b, hAb, hXb⟩ hAsub
            | true => exact absurd (hXb.trans hAb.symm) hb
        rcases hBsub with ⟨b, hAb, hXb⟩
        have hAleX : ∀ y, A y = true → X y = true := by
          intro y hAy
          cases hXy : X y with
          | true => rfl
          | false => exact absurd ⟨y, hAy, hXy⟩ hAsub
        have hneg_core : REPred (fun y => ∃ s, enum (sortList [b, y]) s = some 0) :=
          rePred_enum_sorted_pair henum b 0
        have hneg_eq : ∀ y, y ≠ b → (A y = false ↔ ∃ s, enum (sortList [b, y]) s = some 0) := by
          intro y hyb
          constructor
          · intro hAy
            have hb_nd : ([b, y] : List ℕ).Nodup := by simp [Ne.symm hyb]
            have hSb := hspec (sortList [b, y]) (by simp [sortList_length])
              ((sortList_pairwise_lt hb_nd).imp fun {p q} h => ne_of_lt h)
            have hcb : cardA A (sortList [b, y]) = 0 := by
              rw [cardA_perm A (sortList_perm [b, y])]; simp [cardA, hAb, hAy]
            exact hcb ▸ hSb.2.1
          · rintro ⟨s, hs⟩
            cases hAy : A y with
            | false => rfl
            | true =>
              have hXy : X y = true := hAleX y hAy
              have hforb := reTree2_forbids_third hspec hX (Ne.symm hyb) (v := 0) (by omega)
                (by simp [cardA, hAb, hAy]) (by simp [cardA, hXb, hXy])
                (by simp [cardA, hAb, hAy, hXb, hXy])
              exact absurd hs (hforb s)
        have hneg : REPred (fun y => A y = false) := by
          have hPb : REPred (fun y => y = b) :=
            (Computable.computablePred (computable_beq Computable.id (Computable.const b))).to_re
          have hPnb : REPred (fun y => y ≠ b) :=
            (Computable.computablePred ((computable_bnot
              (computable_beq Computable.id (Computable.const b))).of_eq
              fun y => by apply Bool.eq_iff_iff.mpr; simp)).to_re
          refine (rePred_or hPb (rePred_and hPnb hneg_core)).of_eq fun y => ?_
          by_cases hyb : y = b
          · subst hyb; simp [hAb]
          · simp [hyb, hneg_eq y hyb]
        exact kummer92_core_set_cardinality_theorem (by omega) hneg ⟨enum, henum, hspec⟩

end PNP.Kummer92CardEnumAndTreeCore
