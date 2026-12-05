/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Primrec.List
import PNP.Dekker54DeficiencyHypersimpleCore

/-!
# Truth-Table Reducibility, Non-`tt`-Completeness of Hypersimple Sets, and Strict `≤_m ⊊ ≤_tt ⊊ ≤_T`

This module formalizes Post's (1944) truth-table reducibility barrier for hypersimple sets
(`doi:10.1090/s0002-9904-1944-08111-1`) and combines it with Dekker's (1954) deficiency-set
theorem (`doi:10.1090/s0002-9939-1954-0063995-6`) to establish the strict hierarchy
`≤_m ⊊ ≤_tt ⊊ ≤_T` on recursively enumerable sets as well as the strict structural inclusion
`Hypersimple ⊊ Simple ⊊ NonComputableRE`.

Main results:

1. **Concrete Truth-Table Reducibility (`TTRed`):**
   Defined via a computable query-list generator `q : ℕ → List ℕ` and a computable Boolean
   truth-table evaluator `eval : ℕ → List Bool → Bool`, with reflexivity (`TTRed.refl`),
   transitivity (`TTRed.trans`), complement closure (`TTRed.compl_left`, `TTRed.compl_right`),
   implication chain `ManyOneRed → TTRed → TuringRed`, and pullback of `ComputablePred`.
2. **Post (1944) Non-`tt`-Completeness of Hypersimple Sets (`not_ttRed_K_of_isHypersimple`):**
   Using a parameterized Kleene fixed point over all `2 ^ b` oracle truth assignments to
   `[0, b)`, any truth-table reduction `K ≤_tt H` yields a computable strong array hitting
   `Hᶜ`, contradicting hyperimmunity. In particular, `¬ TTRed K dekkerDeficiencyK`.
3. **Constructive `tt`-Complete Simple Set (`ttCompleteSimpleSet`):**
   Partitioning `ℕ` into disjoint blocks `B_x` of size `x + 2`, coding `x ∈ K ↔ B_x ⊆ S_tt`
   while placing at most one witness from each `W e` into `⋃_{n ≥ e} B_n`, produces a simple
   set `ttCompleteSimpleSet` satisfying `TTRed K ttCompleteSimpleSet`,
   `¬ ManyOneRed K ttCompleteSimpleSet`, and `¬ IsHypersimple ttCompleteSimpleSet`.
4. **Flagship Theorem 3 (`post_dekker_reducibility_separation_on_re`):**
   Simultaneously establishes `≤_m ⊊ ≤_tt ⊊ ≤_T` strictly on RE sets and
   `ComputableRE ⊊ Hypersimple ⊊ Simple ⊊ NonComputableRE`.
5. **Kernel-Verified Concrete Finite-Prefix Deficiency Witnesses:**
   Executable `deficiencyPrefix` verified by `rfl` on `[5, 2, 7, 3, 4, 6]` paired with an
   explicit infinite extension `sampleEnum` certifying true vs. deficient stages.
-/

namespace PNP.Dekker54

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Concrete Truth-Table Reducibility (`TTRed`) and Closure Properties -/

/-- Boolean characteristic function of a set `B : Set ℕ`, agreeing with `charNat B`. -/
noncomputable def charBool (B : Set ℕ) (y : ℕ) : Bool :=
  decide (charNat B y = 1)

/-- `charBool B y = true` iff `y ∈ B`. -/
@[simp]
theorem charBool_eq_true_iff (B : Set ℕ) (y : ℕ) : charBool B y = true ↔ y ∈ B := by
  simp [charBool]

/-- `charBool B y = false` iff `y ∉ B`. -/
@[simp]
theorem charBool_eq_false_iff (B : Set ℕ) (y : ℕ) : charBool B y = false ↔ y ∉ B := by
  simp [charBool]

/-- Concrete truth-table reducibility `A ≤_tt B`: there exist a computable query-list generator
`q : ℕ → List ℕ` and a computable Boolean truth-table evaluator `eval : ℕ → List Bool → Bool`
such that `x ∈ A ↔ eval x ((q x).map (charBool B)) = true` for every `x : ℕ`. -/
def TTRed (A B : Set ℕ) : Prop :=
  ∃ (q : ℕ → List ℕ) (eval : ℕ → List Bool → Bool),
    Computable q ∧ Computable₂ eval ∧
    ∀ x : ℕ, x ∈ A ↔ eval x ((q x).map (charBool B)) = true

/-- Helper: mapping a computable function `g : α → β` over a list is computable. -/
theorem computable_list_map {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → β} (hg : Computable g) : Computable (List.map g : List α → List β) := by
  -- Iterate `l.length` steps over `(rem, acc)` starting from `(l, [])`, then reverse `acc`.
  let step : List α × List β → List α × List β := fun st =>
    match st.1 with
    | [] => ([], st.2)
    | a :: rest => (rest, g a :: st.2)
  have hStepComp : Computable step := by
    let splitList : List α → Option (α × List α) := fun l =>
      List.casesOn (motive := fun _ => Option (α × List α)) l none fun a rest => some (a, rest)
    have hSplitPrim : Primrec splitList :=
      Primrec.list_casesOn Primrec.id (Primrec.const none)
        (Primrec.option_some.comp Primrec.snd).to₂
    have hNil : Computable (fun st : List α × List β => (([] : List α), st.2)) :=
      (Computable.const ([] : List α)).pair Computable.snd
    have hCons : Computable₂ (fun (st : List α × List β) (p : α × List α) =>
        (p.2, g p.1 :: st.2)) :=
      (Computable.snd.comp Computable.snd).pair
        (Primrec.list_cons.to_comp.comp
          (hg.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.fst))
    have hB : Computable (fun st : List α × List β => (splitList st.1).isSome) :=
      (Primrec.option_isSome.comp (hSplitPrim.comp Primrec.fst)).to_comp
    have hSome : Partrec (fun st : List α × List β =>
        ((splitList st.1 : Part (α × List α))).map fun p => (p.2, g p.1 :: st.2)) :=
      (Computable.ofOption (hSplitPrim.to_comp.comp Computable.fst)).map hCons
    have hCond := Partrec.cond hB hSome hNil.partrec
    refine hCond.of_eq_tot fun st => ?_
    cases h : st.1 with
    | nil => simp [step, splitList, h]
    | cons a rest => simp [step, splitList, h]
  have hIter : Partrec (fun l : List α =>
      Nat.rec (motive := fun _ => Part (List α × List β)) (Part.some (l, ([] : List β)))
        (fun _ ih => ih.bind fun st => Part.some (step st)) l.length) :=
    Partrec.nat_rec Primrec.list_length.to_comp
      (Computable.id.pair (Computable.const ([] : List β))).partrec
      (hStepComp.comp (Computable.snd.comp Computable.snd)).partrec.to₂
  have hIterTot : Computable (fun l : List α =>
      Nat.rec (motive := fun _ => List α × List β) (l, ([] : List β)) (fun _ st => step st)
        l.length) := by
    refine hIter.of_eq_tot fun l => ?_
    have hRec : ∀ k : ℕ,
        Nat.rec (motive := fun _ => List α × List β) (l, ([] : List β)) (fun _ st => step st) k ∈
        Nat.rec (motive := fun _ => Part (List α × List β)) (Part.some (l, ([] : List β)))
          (fun _ ih => ih.bind fun st => Part.some (step st)) k := by
      intro k
      induction k with
      | zero => exact Part.mem_some _
      | succ m ih =>
        change step _ ∈ (Nat.rec (motive := fun _ => Part (List α × List β))
          (Part.some (l, ([] : List β)))
          (fun _ ih => ih.bind fun st => Part.some (step st)) m).bind
          (fun st => Part.some (step st))
        rw [Part.mem_bind_iff]
        exact ⟨_, ih, Part.mem_some _⟩
    exact hRec l.length
  have hResComp : Computable (fun l : List α =>
      (Nat.rec (motive := fun _ => List α × List β) (l, ([] : List β)) (fun _ st => step st)
        l.length).2.reverse) :=
    Primrec.list_reverse.to_comp.comp (Computable.snd.comp hIterTot)
  refine hResComp.of_eq fun l => ?_
  have hSpec : ∀ (xs : List α) (acc : List β),
      Nat.rec (motive := fun _ => List α × List β) (xs, acc) (fun _ st => step st) xs.length =
        ([], (xs.map g).reverse ++ acc) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      simp
    | cons a rest ih =>
      intro acc
      have hShift : ∀ (k : ℕ) (st : List α × List β),
          Nat.rec (motive := fun _ => List α × List β) st (fun _ s => step s) (k + 1) =
          Nat.rec (motive := fun _ => List α × List β) (step st) (fun _ s => step s) k := by
        intro k
        induction k with
        | zero => intro st; rfl
        | succ m ihm =>
          intro st
          change step (Nat.rec (motive := fun _ => List α × List β) st (fun _ s => step s) (m + 1)) =
            step (Nat.rec (motive := fun _ => List α × List β) (step st) (fun _ s => step s) m)
          rw [ihm st]
      rw [List.length_cons, hShift rest.length (a :: rest, acc)]
      change Nat.rec (motive := fun _ => List α × List β) (rest, g a :: acc)
        (fun _ s => step s) rest.length = _
      rw [ih (g a :: acc)]
      simp [List.append_assoc]
  rw [hSpec l []]
  simp

/-- Helper: `headD false : List Bool → Bool` is primitive recursive. -/
theorem primrec_headD_false : Primrec (fun bs : List Bool => bs.headD false) := by
  have h : Primrec (fun bs : List Bool =>
      List.casesOn (motive := fun _ => Bool) bs false fun b _ => b) :=
    Primrec.list_casesOn Primrec.id (Primrec.const false)
      (Primrec.fst.comp Primrec.snd).to₂
  exact h.of_eq fun bs => by cases bs <;> rfl

/-- Truth-table reducibility is reflexive. -/
theorem TTRed.refl (A : Set ℕ) : TTRed A A := by
  refine ⟨fun x => [x], fun _ bs => bs.headD false, ?_, ?_, fun x => by simp⟩
  · exact Primrec.list_cons.to_comp.comp Computable.id (Computable.const ([] : List ℕ))
  · exact primrec_headD_false.to_comp.comp Computable.snd

/-- Every many-one reduction is a (1-query) truth-table reduction. -/
theorem ManyOneRed.toTTRed {A B : Set ℕ} (hAB : ManyOneRed A B) : TTRed A B := by
  obtain ⟨f, hfComp, hfEq⟩ := hAB
  refine ⟨fun x => [f x], fun _ bs => bs.headD false, ?_, ?_, fun x => ?_⟩
  · exact Primrec.list_cons.to_comp.comp hfComp (Computable.const ([] : List ℕ))
  · exact primrec_headD_false.to_comp.comp Computable.snd
  · simpa using hfEq x

/-- Truth-table reducibility is closed under complement on the left (`A ≤_tt B → Aᶜ ≤_tt B`). -/
theorem TTRed.compl_left {A B : Set ℕ} (hAB : TTRed A B) : TTRed Aᶜ B := by
  obtain ⟨q, eval, hq, heval, hSpec⟩ := hAB
  refine ⟨q, fun x bs => !(eval x bs), hq, Primrec.not.to_comp.comp heval, fun x => ?_⟩
  simp [hSpec x]

/-- Truth-table reducibility is closed under complement on the right (`A ≤_tt B → A ≤_tt Bᶜ`). -/
theorem TTRed.compl_right {A B : Set ℕ} (hAB : TTRed A B) : TTRed A Bᶜ := by
  obtain ⟨q, eval, hq, heval, hSpec⟩ := hAB
  have hMapNot : Computable (List.map (!·) : List Bool → List Bool) :=
    computable_list_map Primrec.not.to_comp
  refine ⟨q, fun x bs => eval x (bs.map (!·)), hq,
    heval.comp Computable.fst (hMapNot.comp Computable.snd), fun x => ?_⟩
  dsimp only
  rw [hSpec x, List.map_map]
  have hFn : ((!·) ∘ charBool Bᶜ) = charBool B := by
    funext y
    dsimp only [Function.comp_apply]
    by_cases hy : y ∈ B
    · have h1 : charBool B y = true := (charBool_eq_true_iff B y).mpr hy
      have h2 : charBool Bᶜ y = false := (charBool_eq_false_iff Bᶜ y).mpr (by simp [hy])
      rw [h1, h2]; rfl
    · have h1 : charBool B y = false := (charBool_eq_false_iff B y).mpr hy
      have h2 : charBool Bᶜ y = true := (charBool_eq_true_iff Bᶜ y).mpr hy
      rw [h1, h2]; rfl
  rw [hFn]

/-- Truth-table reducibility pulls back `ComputablePred`. -/
theorem TTRed.computable_of {A B : Set ℕ} (hAB : TTRed A B)
    (hB : ComputablePred (fun y : ℕ => y ∈ B)) :
    ComputablePred (fun x : ℕ => x ∈ A) := by
  obtain ⟨q, eval, hq, heval, hSpec⟩ := hAB
  have hCharB : Computable (charBool B) := by
    have hNat := (computablePred_iff_computable_charNat B).mp hB
    exact Primrec.eq.decide.to_comp.comp hNat (Computable.const 1)
  have hDec : Computable (fun x : ℕ => eval x ((q x).map (charBool B))) :=
    heval.comp Computable.id ((computable_list_map hCharB).comp hq)
  refine ComputablePred.computable_iff.mpr ⟨_, hDec, funext fun x => propext (hSpec x)⟩

/-- Helper for composing truth-table reductions: slices an answer list `bs` along query lengths
of `q₂` and evaluates `eval₂` on each slice. -/
def ttSliceEval (q₂ : ℕ → List ℕ) (eval₂ : ℕ → List Bool → Bool) :
    List ℕ → List Bool → List Bool
  | [], _ => []
  | y :: rest, bs =>
    eval₂ y (bs.take (q₂ y).length) :: ttSliceEval q₂ eval₂ rest (bs.drop (q₂ y).length)

/-- Correctness of `ttSliceEval` on flattened query lists `(ys.flatMap q₂).map f`. -/
theorem ttSliceEval_flatMap (q₂ : ℕ → List ℕ) (eval₂ : ℕ → List Bool → Bool)
    (f : ℕ → Bool) (ys : List ℕ) :
    ttSliceEval q₂ eval₂ ys ((ys.flatMap q₂).map f) =
      ys.map (fun y => eval₂ y ((q₂ y).map f)) := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    simp only [ttSliceEval, List.flatMap_cons, List.map_append, List.map_cons]
    have hLen : ((q₂ y).map f).length = (q₂ y).length := List.length_map f
    rw [← hLen, List.take_left, List.drop_left, ih]

/-- Truth-table reducibility is transitive (`A ≤_tt B → B ≤_tt C → A ≤_tt C`). -/
theorem TTRed.trans {A B C : Set ℕ} (hAB : TTRed A B) (hBC : TTRed B C) : TTRed A C := by
  obtain ⟨q₁, eval₁, hq₁, heval₁, hSpec₁⟩ := hAB
  obtain ⟨q₂, eval₂, hq₂, heval₂, hSpec₂⟩ := hBC
  have hFlatComp : Computable (fun x : ℕ => (q₁ x).flatMap q₂) := by
    have h := Primrec.list_flatten.to_comp.comp ((computable_list_map hq₂).comp hq₁)
    refine h.of_eq fun x => ?_
    induction q₁ x with
    | nil => rfl
    | cons a rest ih => simp [List.flatMap_cons, ih]
  -- Compute `ttSliceEval q₂ eval₂ ys bs` iteratively over `ys.length` steps.
  let step : List ℕ × List Bool × List Bool → List ℕ × List Bool × List Bool := fun st =>
    match st.1 with
    | [] => ([], st.2.1, st.2.2)
    | y :: rest =>
      (rest, st.2.1.drop (q₂ y).length, eval₂ y (st.2.1.take (q₂ y).length) :: st.2.2)
  have hStepComp : Computable step := by
    let splitList : List ℕ → Option (ℕ × List ℕ) := fun l =>
      List.casesOn (motive := fun _ => Option (ℕ × List ℕ)) l none fun a rest => some (a, rest)
    have hSplitPrim : Primrec splitList :=
      Primrec.list_casesOn Primrec.id (Primrec.const none)
        (Primrec.option_some.comp Primrec.snd).to₂
    have hB : Computable (fun st : List ℕ × List Bool × List Bool => (splitList st.1).isSome) :=
      (Primrec.option_isSome.comp (hSplitPrim.comp Primrec.fst)).to_comp
    have hNil : Computable (fun st : List ℕ × List Bool × List Bool =>
        (([] : List ℕ), st.2.1, st.2.2)) :=
      (Computable.const ([] : List ℕ)).pair
        ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.snd))
    have hCons : Computable₂ (fun (st : List ℕ × List Bool × List Bool) (p : ℕ × List ℕ) =>
        (p.2, st.2.1.drop (q₂ p.1).length,
          eval₂ p.1 (st.2.1.take (q₂ p.1).length) :: st.2.2)) := by
      have hLen : Computable (fun q : (List ℕ × List Bool × List Bool) × (ℕ × List ℕ) =>
          (q₂ q.2.1).length) :=
        Primrec.list_length.to_comp.comp (hq₂.comp (Computable.fst.comp Computable.snd))
      have hBs : Computable (fun q : (List ℕ × List Bool × List Bool) × (ℕ × List ℕ) =>
          q.1.2.1) :=
        Computable.fst.comp (Computable.snd.comp Computable.fst)
      have hAcc : Computable (fun q : (List ℕ × List Bool × List Bool) × (ℕ × List ℕ) =>
          q.1.2.2) :=
        Computable.snd.comp (Computable.snd.comp Computable.fst)
      have hDrop : Computable (fun q : (List ℕ × List Bool × List Bool) × (ℕ × List ℕ) =>
          q.1.2.1.drop (q₂ q.2.1).length) :=
        Primrec.list_drop.to_comp.comp hLen hBs
      have hTake : Computable (fun q : (List ℕ × List Bool × List Bool) × (ℕ × List ℕ) =>
          q.1.2.1.take (q₂ q.2.1).length) :=
        Primrec.list_take.to_comp.comp hLen hBs
      have hBit : Computable (fun q : (List ℕ × List Bool × List Bool) × (ℕ × List ℕ) =>
          eval₂ q.2.1 (q.1.2.1.take (q₂ q.2.1).length)) :=
        heval₂.comp (Computable.fst.comp Computable.snd) hTake
      exact (Computable.snd.comp Computable.snd).pair
        (hDrop.pair (Primrec.list_cons.to_comp.comp hBit hAcc))
    have hSome : Partrec (fun st : List ℕ × List Bool × List Bool =>
        ((splitList st.1 : Part (ℕ × List ℕ))).map fun p =>
          (p.2, st.2.1.drop (q₂ p.1).length,
            eval₂ p.1 (st.2.1.take (q₂ p.1).length) :: st.2.2)) :=
      (Computable.ofOption (hSplitPrim.to_comp.comp Computable.fst)).map hCons
    have hCond := Partrec.cond hB hSome hNil.partrec
    refine hCond.of_eq_tot fun st => ?_
    cases h : st.1 with
    | nil => simp [step, splitList, h]
    | cons y rest => simp [step, splitList, h]
  have hIter : Partrec (fun p : List ℕ × List Bool =>
      Nat.rec (motive := fun _ => Part (List ℕ × List Bool × List Bool))
        (Part.some (p.1, p.2, ([] : List Bool)))
        (fun _ ih => ih.bind fun st => Part.some (step st)) p.1.length) :=
    Partrec.nat_rec (Primrec.list_length.to_comp.comp Computable.fst)
      (Computable.fst.pair (Computable.snd.pair (Computable.const ([] : List Bool)))).partrec
      (hStepComp.comp (Computable.snd.comp Computable.snd)).partrec.to₂
  have hIterTot : Computable (fun p : List ℕ × List Bool =>
      Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
        (p.1, p.2, ([] : List Bool)) (fun _ st => step st) p.1.length) := by
    refine hIter.of_eq_tot fun p => ?_
    have hRec : ∀ k : ℕ,
        Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
          (p.1, p.2, ([] : List Bool)) (fun _ st => step st) k ∈
        Nat.rec (motive := fun _ => Part (List ℕ × List Bool × List Bool))
          (Part.some (p.1, p.2, ([] : List Bool)))
          (fun _ ih => ih.bind fun st => Part.some (step st)) k := by
      intro k
      induction k with
      | zero => exact Part.mem_some _
      | succ m ih =>
        change step _ ∈ (Nat.rec (motive := fun _ => Part (List ℕ × List Bool × List Bool))
          (Part.some (p.1, p.2, ([] : List Bool)))
          (fun _ ih => ih.bind fun st => Part.some (step st)) m).bind
          (fun st => Part.some (step st))
        rw [Part.mem_bind_iff]
        exact ⟨_, ih, Part.mem_some _⟩
    exact hRec p.1.length
  have hSliceComp : Computable₂ (ttSliceEval q₂ eval₂) := by
    have hRev : Computable (fun p : List ℕ × List Bool =>
        (Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
          (p.1, p.2, ([] : List Bool)) (fun _ st => step st) p.1.length).2.2.reverse) :=
      Primrec.list_reverse.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp hIterTot))
    refine hRev.of_eq fun p => ?_
    have hSpec : ∀ (ys : List ℕ) (bs acc : List Bool),
        (Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
          (ys, bs, acc) (fun _ st => step st) ys.length).2.2 =
          (ttSliceEval q₂ eval₂ ys bs).reverse ++ acc := by
      intro ys
      induction ys with
      | nil =>
        intro bs acc
        simp [ttSliceEval]
      | cons y rest ih =>
        intro bs acc
        have hShift : ∀ (k : ℕ) (st : List ℕ × List Bool × List Bool),
            Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
              st (fun _ s => step s) (k + 1) =
            Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
              (step st) (fun _ s => step s) k := by
          intro k
          induction k with
          | zero => intro st; rfl
          | succ m ihm =>
            intro st
            change step (Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
              st (fun _ s => step s) (m + 1)) =
              step (Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
                (step st) (fun _ s => step s) m)
            rw [ihm st]
        rw [List.length_cons, hShift rest.length (y :: rest, bs, acc)]
        change (Nat.rec (motive := fun _ => List ℕ × List Bool × List Bool)
          (rest, bs.drop (q₂ y).length, eval₂ y (bs.take (q₂ y).length) :: acc)
          (fun _ s => step s) rest.length).2.2 = _
        rw [ih (bs.drop (q₂ y).length) (eval₂ y (bs.take (q₂ y).length) :: acc)]
        simp [ttSliceEval, List.append_assoc]
    rw [hSpec p.1 p.2 []]
    simp
  refine ⟨fun x => (q₁ x).flatMap q₂, fun x bs => eval₁ x (ttSliceEval q₂ eval₂ (q₁ x) bs),
    hFlatComp, heval₁.comp Computable.fst
      (hSliceComp.comp (hq₁.comp Computable.fst) Computable.snd), fun x => ?_⟩
  dsimp only
  rw [ttSliceEval_flatMap, hSpec₁ x]
  have hMapEq : (q₁ x).map (fun y => eval₂ y ((q₂ y).map (charBool C))) =
      (q₁ x).map (charBool B) := by
    refine List.map_congr_left fun y _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp [hSpec₂ y]
  rw [hMapEq]

/-- Every truth-table reduction induces a Turing reduction (`A ≤_tt B → A ≤_T B`). -/
theorem TTRed.toTuringRed {A B : Set ℕ} (hAB : TTRed A B) : TuringRed A B := by
  obtain ⟨q, eval, hq, heval, hSpec⟩ := hAB
  refine RecursiveIn.iff_nat.mpr ?_
  let O : Set (ℕ →. ℕ) := {fun n => Part.some (charNat B n)}
  have hOracle : Nat.RecursiveIn O (fun n => Part.some (charNat B n)) :=
    Nat.RecursiveIn.oracle _ rfl
  -- Decode helpers for `List ℕ` and `List Bool` with default `[]`.
  let decListNat : ℕ → List ℕ := fun n => (decode (α := List ℕ) n).getD []
  let decListBool : ℕ → List Bool := fun n => (decode (α := List Bool) n).getD []
  have hDecListNat : Primrec decListNat :=
    Primrec.option_casesOn (Primrec.decode (α := List ℕ)) (Primrec.const ([] : List ℕ))
      Primrec.snd.to₂ |>.of_eq fun n => by
        dsimp only [decListNat]
        cases h : decode (α := List ℕ) n <;> simp
  have hDecListBool : Primrec decListBool :=
    Primrec.option_casesOn (Primrec.decode (α := List Bool)) (Primrec.const ([] : List Bool))
      Primrec.snd.to₂ |>.of_eq fun n => by
        dsimp only [decListBool]
        cases h : decode (α := List Bool) n <;> simp
  -- At step `i`, query `B` on `(decListNat a).getD i 0` and cons the Boolean result onto `acc`.
  let getAt : ℕ → ℕ → ℕ := fun a i => (decListNat a)[i]?.getD 0
  have hGetAtPrim : Primrec₂ getAt := by
    have hOpt : Primrec₂ (fun a i : ℕ => (decListNat a)[i]?) :=
      Primrec.list_getElem?.comp (hDecListNat.comp Primrec.fst) Primrec.snd
    exact (Primrec.option_casesOn hOpt (Primrec.const 0) Primrec.snd.to₂).of_eq fun p => by
      dsimp only [getAt]
      cases h : (decListNat p.1)[p.2]? <;> simp
  let consBit : ℕ → ℕ → ℕ := fun bit acc =>
    encode ((decide (bit = 1)) :: decListBool acc)
  have hConsBitPrim : Primrec₂ consBit :=
    Primrec.encode.comp <| Primrec.list_cons.comp
      ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).decide)
      (hDecListBool.comp Primrec.snd)
  let stepFn : ℕ → ℕ → ℕ → ℕ := fun a i acc => consBit (charNat B (getAt a i)) acc
  have hStepRec : Nat.RecursiveIn O (fun p =>
      Part.some (stepFn (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1
        (Nat.unpair (Nat.unpair p).2).2)) := by
    have hQuery : Nat.RecursiveIn O (fun p =>
        Part.some (getAt (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1)) :=
      natRecursiveIn_of_computable <| hGetAtPrim.to_comp.comp
        (Primrec.fst.comp Primrec.unpair).to_comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp
    have hAns : Nat.RecursiveIn O (fun p =>
        Part.some (charNat B (getAt (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1))) :=
      natRecursiveIn_comp_tot hOracle hQuery
    have hAcc : Nat.RecursiveIn O (fun p => Part.some (Nat.unpair (Nat.unpair p).2).2) :=
      natRecursiveIn_of_computable
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp
    have hConsUnp : Nat.RecursiveIn O (fun q =>
        Part.some (consBit (Nat.unpair q).1 (Nat.unpair q).2)) :=
      natRecursiveIn_of_computable <| hConsBitPrim.to_comp.comp
        (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp
    exact (natRecursiveIn_comp_tot hConsUnp (natRecursiveIn_pair_tot hAns hAcc)).of_eq fun p => by
      simp [stepFn, Nat.unpair_pair]
  have hBaseRec : Nat.RecursiveIn O (fun _ : ℕ => Part.some (encode ([] : List Bool))) :=
    natRecursiveIn_of_computable (Computable.const (encode ([] : List Bool)))
  have hPrec := natRecursiveIn_prec_tot hBaseRec hStepRec
  -- Feed `(encode (q x).reverse, (q x).reverse.length)` into `hPrec`.
  have hRevQ : Computable (fun x : ℕ => (q x).reverse) :=
    Primrec.list_reverse.to_comp.comp hq
  have hFeed : Nat.RecursiveIn O (fun x =>
      Part.some (Nat.pair (encode (q x).reverse) (q x).reverse.length)) :=
    natRecursiveIn_of_computable <| primrec₂_natPair.to_comp.comp
      (Primrec.encode.to_comp.comp hRevQ) (Primrec.list_length.to_comp.comp hRevQ)
  have hEncAns := natRecursiveIn_comp_tot hPrec hFeed
  -- Final evaluator: decode the answer list and evaluate `eval x`.
  let finish : ℕ → ℕ := fun p =>
    if eval (Nat.unpair p).1 (decListBool (Nat.unpair p).2) then 1 else 0
  have hFinishComp : Computable finish := by
    have hEv : Computable (fun p : ℕ => eval (Nat.unpair p).1 (decListBool (Nat.unpair p).2)) :=
      heval.comp (Primrec.fst.comp Primrec.unpair).to_comp
        (hDecListBool.to_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp)
    exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)).to_comp.comp hEv |>.of_eq fun _ => rfl
  have hIdRec : Nat.RecursiveIn O (fun x => Part.some x) :=
    natRecursiveIn_of_computable Computable.id
  refine (natRecursiveIn_comp_tot (natRecursiveIn_of_computable hFinishComp)
    (natRecursiveIn_pair_tot hIdRec hEncAns)).of_eq fun x => ?_
  congr 1
  simp only [finish, Nat.unpair_pair]
  -- Prove the loop invariant: after `k ≤ l.length` steps, the accumulator encodes
  -- `((l.take k).reverse).map (charBool B)`.
  have hInv : ∀ (l : List ℕ) (k : ℕ), k ≤ l.length →
      Nat.rec (motive := fun _ => ℕ) (encode ([] : List Bool))
        (fun i acc => stepFn (encode l) i acc) k =
      encode (((l.take k).reverse).map (charBool B)) := by
    intro l k
    induction k with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      change stepFn (encode l) m (Nat.rec (motive := fun _ => ℕ) (encode ([] : List Bool))
        (fun i acc => stepFn (encode l) i acc) m) = _
      rw [ih (Nat.le_of_succ_le hm)]
      have hDecN : decListNat (encode l) = l := by simp [decListNat]
      have hDecB : decListBool (encode (((l.take m).reverse).map (charBool B))) =
          ((l.take m).reverse).map (charBool B) := by simp [decListBool]
      have hGet : getAt (encode l) m = l[m]'(Nat.lt_of_succ_le hm) := by
        simp [getAt, hDecN, List.getElem?_eq_getElem (Nat.lt_of_succ_le hm)]
      have hTake : l.take (m + 1) = l.take m ++ [l[m]'(Nat.lt_of_succ_le hm)] :=
        List.take_add_one (i := m) (l := l) ▸ by
          simp [List.getElem?_eq_getElem (Nat.lt_of_succ_le hm)]
      simp only [stepFn, consBit, hDecB, hGet, hTake, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, charBool]
  have hAtLen := hInv (q x).reverse (q x).reverse.length le_rfl
  rw [List.take_length, List.reverse_reverse] at hAtLen
  rw [hAtLen]
  have hDecFinal : decListBool (encode ((q x).map (charBool B))) = (q x).map (charBool B) := by
    simp [decListBool]
  rw [hDecFinal]
  unfold charNat
  by_cases hx : x ∈ A
  · simp [hx, (hSpec x).mp hx]
  · have hF : eval x ((q x).map (charBool B)) = false := by
      cases h : eval x ((q x).map (charBool B)) with
      | false => rfl
      | true => exact absurd ((hSpec x).mpr h) hx
    simp [hx, hF]

/-! ## Section 2: Post (1944) Non-`tt`-Completeness of Hypersimple Sets -/

/-- Helper: computes the maximum element of a list of natural numbers (0 for the empty list). -/
def listMax (xs : List ℕ) : ℕ :=
  xs.foldl max 0

/-- Every element of `xs` is at most `listMax xs`. -/
theorem le_listMax {xs : List ℕ} {y : ℕ} (hy : y ∈ xs) : y ≤ listMax xs := by
  have hAcc : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ z ∈ l, z ≤ l.foldl max a := by
    intro l
    induction l with
    | nil =>
      intro a
      exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons x rest ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a x)
      refine ⟨le_trans (le_max_left a x) h1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact le_trans (le_max_right a z) h1
      · exact h2 z hrest
  exact (hAcc xs 0).2 y hy

/-- `listMax` is primitive recursive. -/
theorem primrec_listMax : Primrec listMax := by
  have hMax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    (Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd)
      Primrec.snd Primrec.fst).of_eq fun p => by simp [max_def]
  exact Primrec.list_foldl Primrec.id (Primrec.const 0)
    (hMax.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- **Post (1944) Non-`tt`-Completeness of Hypersimple Sets:**
No hypersimple set `H` is truth-table complete for RE (`¬ TTRed K H`). -/
theorem not_ttRed_K_of_isHypersimple {H : Set ℕ} (hHyp : IsHypersimple H) :
    ¬ TTRed K H := by
  rintro ⟨q, eval, hq, heval, hSpec⟩
  -- Parameterized Kleene fixed point: for `(b, m)`, construct an index `eIdx b m` with
  -- `eIdx b m ∈ K ↔ eval (eIdx b m) ((q (eIdx b m)).map (fun y => if y < b then m.testBit y else true)) = false`.
  let diag : ℕ → ℕ → ℕ := fun u x => encode ((decodeCode u).curry (Nat.pair u x))
  have hDiagPrim : Primrec₂ diag :=
    Primrec.encode.comp <| Code.primrec₂_curry.comp
      (primrec_decodeCode.comp Primrec.fst) (primrec₂_natPair.comp Primrec.fst Primrec.snd)
  let simOracle : (ℕ × ℕ) → ℕ → Bool := fun bm y =>
    if y < bm.1 then bm.2.testBit y else true
  have hSimOraclePrim : Primrec₂ simOracle :=
    Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.snd (Primrec.fst.comp Primrec.fst))
      (primrec₂_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const true)
  -- Helper: mapping `simOracle bm` over a list `l : List ℕ` is primitive recursive in `(bm, l)`.
  let mapSim : (ℕ × ℕ) × List ℕ → List Bool := fun p => p.2.map (simOracle p.1)
  have hMapSimPrim : Primrec mapSim := by
    have hFold : Primrec (fun p : (ℕ × ℕ) × List ℕ =>
        p.2.foldr (fun y acc => simOracle p.1 y :: acc) ([] : List Bool)) :=
      Primrec.list_foldr Primrec.snd (Primrec.const ([] : List Bool))
        (Primrec.list_cons.comp
          (hSimOraclePrim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)).to₂
    refine hFold.of_eq fun p => ?_
    rcases p with ⟨bm, l⟩
    dsimp only [mapSim]
    induction l with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.foldr_cons, List.map_cons]
      exact congrArg (simOracle bm y :: ·) ih
  -- Build a `Partrec` function whose code `c` gives the parameterized fixed point `eIdx b m`.
  have hBodyPart : Partrec (fun p : ℕ =>
      let ux := (Nat.unpair p).1
      let u := (Nat.unpair ux).1
      let x := (Nat.unpair ux).2
      let bm := Nat.unpair x
      let idx := diag u x
      let v := eval idx (mapSim (bm, q idx))
      if v = false then Part.some (0 : ℕ) else Part.none) := by
    have hU : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair p).1).1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
    have hX : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair p).1).2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
    have hIdx : Primrec (fun p : ℕ => diag (Nat.unpair (Nat.unpair p).1).1
        (Nat.unpair (Nat.unpair p).1).2) :=
      hDiagPrim.comp hU hX
    have hV : Computable (fun p : ℕ =>
        let ux := (Nat.unpair p).1
        let u := (Nat.unpair ux).1
        let x := (Nat.unpair ux).2
        let idx := diag u x
        eval idx (mapSim (Nat.unpair x, q idx))) :=
      heval.comp hIdx.to_comp
        (hMapSimPrim.to_comp.comp ((Primrec.unpair.comp hX).to_comp.pair (hq.comp hIdx.to_comp)))
    have hCond : Computable (fun p : ℕ =>
        let ux := (Nat.unpair p).1
        let u := (Nat.unpair ux).1
        let x := (Nat.unpair ux).2
        let idx := diag u x
        decide (eval idx (mapSim (Nat.unpair x, q idx)) = false)) :=
      Primrec.eq.decide.to_comp.comp hV (Computable.const false)
    exact (Partrec.cond hCond (Computable.const (0 : ℕ)).partrec Partrec.none).of_eq fun p => by
      dsimp only
      cases eval (diag (Nat.unpair (Nat.unpair p).1).1 (Nat.unpair (Nat.unpair p).1).2)
        (mapSim (Nat.unpair (Nat.unpair (Nat.unpair p).1).2,
          q (diag (Nat.unpair (Nat.unpair p).1).1 (Nat.unpair (Nat.unpair p).1).2))) <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hBodyPart)
  let u₀ : ℕ := encode c
  let eIdx : ℕ → ℕ → ℕ := fun b m => diag u₀ (Nat.pair b m)
  have hEIdxPrim : Primrec₂ eIdx :=
    hDiagPrim.comp (Primrec.const u₀) primrec₂_natPair
  have hEIdxSpec : ∀ b m : ℕ,
      eIdx b m ∈ K ↔ eval (eIdx b m) ((q (eIdx b m)).map (simOracle (b, m))) = false := by
    intro b m
    simp only [K, Set.mem_ofPred_eq, eIdx, diag, u₀, phi_encode, decodeCode_encode,
      Code.eval_curry, hc, Nat.unpair_pair, mapSim]
    cases h : eval (encode (c.curry (Nat.pair (encode c) (Nat.pair b m))))
      ((q (encode (c.curry (Nat.pair (encode c) (Nat.pair b m))))).map (simOracle (b, m))) <;> simp
  -- For every threshold `b`, some `m < 2^b` has a query `y ∈ q (eIdx b m)` with `b ≤ y` and `y ∈ Hᶜ`.
  have hHitsAbove : ∀ b : ℕ, ∃ m < 2 ^ b, ∃ y ∈ q (eIdx b m), b ≤ y ∧ y ∈ Hᶜ := by
    intro b
    let D : Finset ℕ := (Finset.range b).filter (fun y => charBool H y)
    let mStar : ℕ := finsetCode D
    have hmLt : mStar < 2 ^ b := finsetCode_lt_two_pow fun y hy =>
      Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    refine ⟨mStar, hmLt, ?_⟩
    by_contra hNone
    push Not at hNone
    -- Every `y ∈ q (eIdx b mStar)` satisfies `simOracle (b, mStar) y = charBool H y`.
    have hMapEq : (q (eIdx b mStar)).map (simOracle (b, mStar)) =
        (q (eIdx b mStar)).map (charBool H) := by
      refine List.map_congr_left fun y hy => ?_
      by_cases hyb : y < b
      · simp only [simOracle, hyb, ite_true]
        apply Bool.eq_iff_iff.mpr
        rw [← mem_decodeFinset_iff, decodeFinset_finsetCode]
        simp [D, hyb]
      · have hyGe : b ≤ y := Nat.le_of_not_lt hyb
        have hyH : y ∈ H := by
          by_contra hNotH
          exact hNone y hy hyGe hNotH
        simp [simOracle, hyb, hyH]
    have h1 : eIdx b mStar ∈ K ↔
        eval (eIdx b mStar) ((q (eIdx b mStar)).map (charBool H)) = true :=
      hSpec (eIdx b mStar)
    have h2 : eIdx b mStar ∈ K ↔
        eval (eIdx b mStar) ((q (eIdx b mStar)).map (charBool H)) = false := by
      rw [← hMapEq]
      exact hEIdxSpec b mStar
    cases hv : eval (eIdx b mStar) ((q (eIdx b mStar)).map (charBool H))
    · have := h2.mpr hv
      exact Bool.noConfusion (hv.symm.trans (h1.mp this))
    · have := h1.mpr hv
      exact Bool.noConfusion (hv.symm.trans (h2.mp this))
  -- Compute an upper bound `nextBound b` strictly exceeding `b` and every query in `q (eIdx b m)`
  -- for all `m < 2 ^ b`.
  let maxOver : ℕ → ℕ → ℕ := fun b k =>
    Nat.rec (motive := fun _ => ℕ) b (fun m acc => max acc (listMax (q (eIdx b m)))) k
  have hMaxPrim : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    (Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd)
      Primrec.snd Primrec.fst).of_eq fun p => by simp [max_def]
  have hMaxOverComp : Computable₂ maxOver := by
    have hStep : Computable₂ (fun (b : ℕ) (p : ℕ × ℕ) => max p.2 (listMax (q (eIdx b p.1)))) :=
      hMaxPrim.to_comp.comp (Computable.snd.comp Computable.snd)
        (primrec_listMax.to_comp.comp
          (hq.comp (hEIdxPrim.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))))
    have hPart : Partrec (fun r : ℕ × ℕ =>
        Nat.rec (motive := fun _ => Part ℕ) (Part.some r.1)
          (fun m ih => ih.bind fun acc => Part.some (max acc (listMax (q (eIdx r.1 m))))) r.2) :=
      Partrec.nat_rec Computable.snd Computable.fst.partrec
        (hStep.comp (Computable.fst.comp Computable.fst) Computable.snd).partrec.to₂
    refine hPart.of_eq_tot fun r => ?_
    induction r.2 with
    | zero => exact Part.mem_some _
    | succ k ih =>
      change max (maxOver r.1 k) (listMax (q (eIdx r.1 k))) ∈
        (Nat.rec (motive := fun _ => Part ℕ) (Part.some r.1)
          (fun m ih => ih.bind fun acc => Part.some (max acc (listMax (q (eIdx r.1 m))))) k).bind
          (fun acc => Part.some (max acc (listMax (q (eIdx r.1 k)))))
      rw [Part.mem_bind_iff]
      exact ⟨maxOver r.1 k, ih, Part.mem_some _⟩
  have hMaxOverGe : ∀ b k : ℕ, b ≤ maxOver b k ∧ ∀ m < k, listMax (q (eIdx b m)) ≤ maxOver b k := by
    intro b k
    induction k with
    | zero => exact ⟨le_rfl, fun _ hm => by omega⟩
    | succ j ih =>
      change b ≤ max (maxOver b j) (listMax (q (eIdx b j))) ∧
        ∀ m < j + 1, listMax (q (eIdx b m)) ≤ max (maxOver b j) (listMax (q (eIdx b j)))
      refine ⟨le_trans ih.1 (le_max_left _ _), fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact le_trans (ih.2 m hlt) (le_max_left _ _)
      · exact le_max_right _ _
  let nextBound : ℕ → ℕ := fun b => maxOver b (2 ^ b) + 1
  have hNextBoundComp : Computable nextBound :=
    Primrec.succ.to_comp.comp
      (hMaxOverComp.comp Computable.id primrec_two_pow.to_comp)
  let seq : ℕ → ℕ := Nat.rec 0 fun _ b => nextBound b
  have hSeqComp : Computable seq :=
    computable_nat_rec₁ 0 (fun _ b => nextBound b) (hNextBoundComp.comp Computable.snd)
  have hSeqStrict : StrictMono seq := strictMono_nat_of_lt_succ fun n => by
    change seq n < maxOver (seq n) (2 ^ seq n) + 1
    have hGe := (hMaxOverGe (seq n) (2 ^ seq n)).1
    omega
  -- Construct a `StrongArray` of intervals `Ico (seq n) (seq (n + 1))` hitting `Hᶜ`.
  have hCodeComp : Computable (fun n : ℕ => 2 ^ seq (n + 1) - 2 ^ seq n) :=
    Primrec.nat_sub.to_comp.comp
      (primrec_two_pow.to_comp.comp (hSeqComp.comp Primrec.succ.to_comp))
      (primrec_two_pow.to_comp.comp hSeqComp)
  have hDecode : ∀ n : ℕ, decodeFinset (2 ^ seq (n + 1) - 2 ^ seq n) =
      Finset.Ico (seq n) (seq (n + 1)) := fun n => by
    rw [← finsetCode_Ico (le_of_lt (hSeqStrict (Nat.lt_succ_self n))), decodeFinset_finsetCode]
  let F : StrongArray := {
    code := fun n => 2 ^ seq (n + 1) - 2 ^ seq n
    computable := hCodeComp
    pairwiseDisjoint := fun i j hij => by
      rw [hDecode i, hDecode j, Finset.disjoint_left]
      intro y hyi hyj
      simp only [Finset.mem_Ico] at hyi hyj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : seq (i + 1) ≤ seq j := hSeqStrict.monotone (Nat.succ_le_of_lt hlt)
        omega
      · have hle : seq (j + 1) ≤ seq i := hSeqStrict.monotone (Nat.succ_le_of_lt hgt)
        omega
  }
  apply hHyp.2.2 F
  intro n
  obtain ⟨m, hmLt, y, hyQ, hyGe, hyHc⟩ := hHitsAbove (seq n)
  refine ⟨y, ?_, hyHc⟩
  rw [hDecode n, Finset.mem_Ico]
  have hyLeMax : y ≤ listMax (q (eIdx (seq n) m)) := le_listMax hyQ
  have hMaxLe : listMax (q (eIdx (seq n) m)) ≤ maxOver (seq n) (2 ^ seq n) :=
    (hMaxOverGe (seq n) (2 ^ seq n)).2 m hmLt
  change seq n ≤ y ∧ y < maxOver (seq n) (2 ^ seq n) + 1
  omega

/-- Immediate consequence: the halting set `K` does NOT truth-table reduce to
`dekkerDeficiencyK`. -/
theorem not_ttRed_K_dekkerDeficiencyK : ¬ TTRed K dekkerDeficiencyK :=
  not_ttRed_K_of_isHypersimple dekkerDeficiencyK_spec.1

/-! ## Section 3: Constructive `tt`-Complete Simple Set (Separating `≤_m ⊊ ≤_tt` and `Hypersimple ⊊ Simple`) -/

/-- Starting index of the `n`-th disjoint block `B_n` of size `n + 2`:
`blockStart 0 = 0`, `blockStart (n + 1) = blockStart n + (n + 2)`. -/
def blockStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockStart n + (n + 2)

/-- `blockStart` is strictly increasing. -/
theorem blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun n => by
    change blockStart n < blockStart n + (n + 2)
    omega

/-- `blockStart n ≥ n` for all `n : ℕ`. -/
theorem le_blockStart (n : ℕ) : n ≤ blockStart n :=
  blockStart_strictMono.id_le n

/-- `blockStart` is primitive recursive. -/
theorem primrec_blockStart : Primrec blockStart := by
  have h := Primrec.nat_rec₁ (f := fun n acc : ℕ => acc + (n + 2)) (0 : ℕ)
    (Primrec.nat_add.comp Primrec.snd (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)))
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih =>
    change Nat.rec 0 (fun n acc => acc + (n + 2)) k + (k + 2) = blockStart k + (k + 2)
    rw [ih]

/-- For every `y : ℕ`, there exists a block index `n` with `y < blockStart (n + 1)`. -/
theorem exists_blockOf (y : ℕ) : ∃ n : ℕ, y < blockStart (n + 1) :=
  ⟨y, lt_of_le_of_lt (le_blockStart y) (blockStart_strictMono (Nat.lt_succ_self y))⟩

/-- The unique block index `blockOf y` such that `blockStart (blockOf y) ≤ y < blockStart (blockOf y + 1)`. -/
def blockOf (y : ℕ) : ℕ :=
  Nat.find (exists_blockOf y)

/-- Bounds characterizing `blockOf y`. -/
theorem blockOf_bounds (y : ℕ) :
    blockStart (blockOf y) ≤ y ∧ y < blockStart (blockOf y + 1) := by
  refine ⟨?_, Nat.find_spec (exists_blockOf y)⟩
  cases h : blockOf y with
  | zero => simp [blockStart]
  | succ k =>
    have hlt : k < blockOf y := by omega
    have hNot : ¬ y < blockStart (k + 1) := Nat.find_min (exists_blockOf y) hlt
    omega

/-- Uniqueness of `blockOf`: if `blockStart n ≤ y < blockStart (n + 1)`, then `blockOf y = n`. -/
theorem blockOf_eq_of_bounds {y n : ℕ} (h1 : blockStart n ≤ y) (h2 : y < blockStart (n + 1)) :
    blockOf y = n := by
  have ⟨hb1, hb2⟩ := blockOf_bounds y
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : blockStart (blockOf y + 1) ≤ blockStart n :=
      blockStart_strictMono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have : blockStart (n + 1) ≤ blockStart (blockOf y) :=
      blockStart_strictMono.monotone (Nat.succ_le_of_lt hgt)
    omega

/-- `blockOf` is computable. -/
theorem computable_blockOf : Computable blockOf := by
  have hPred : PrimrecPred (fun p : ℕ × ℕ => p.1 < blockStart (p.2 + 1)) :=
    PrimrecRel.comp Primrec.nat_lt Primrec.fst
      (primrec_blockStart.comp (Primrec.succ.comp Primrec.snd))
  exact Computable.find hPred.computablePred exists_blockOf

/-- The `n`-th block `blockList n = [blockStart n, ..., blockStart n + n + 1]` of length `n + 2`. -/
def blockList (n : ℕ) : List ℕ :=
  (List.range (n + 2)).map (fun i => blockStart n + i)

/-- `blockList` is primitive recursive. -/
theorem primrec_blockList : Primrec blockList := by
  have hFold : Primrec (fun n : ℕ =>
      (List.range (n + 2)).foldr (fun i acc => (blockStart n + i) :: acc) ([] : List ℕ)) :=
    Primrec.list_foldr (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))
      (Primrec.const ([] : List ℕ))
      (Primrec.list_cons.comp
        (Primrec.nat_add.comp (primrec_blockStart.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine hFold.of_eq fun n => ?_
  have hGen : ∀ l : List ℕ,
      l.foldr (fun i acc => (blockStart n + i) :: acc) [] = l.map (fun i => blockStart n + i) := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.foldr_cons, List.map_cons]
      exact congrArg ((blockStart n + x) :: ·) ih
  exact hGen (List.range (n + 2))

/-- Membership in `blockList n` is equivalent to `blockStart n ≤ y < blockStart (n + 1)`. -/
theorem mem_blockList_iff (n y : ℕ) :
    y ∈ blockList n ↔ blockStart n ≤ y ∧ y < blockStart (n + 1) := by
  simp only [blockList, List.mem_map, List.mem_range]
  change (∃ a < n + 2, blockStart n + a = y) ↔ blockStart n ≤ y ∧ y < blockStart n + (n + 2)
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨y - blockStart n, by omega, by omega⟩

/-- Partial recursive witness function for `ttCompleteSimpleSet`: on index `e`, searches for the
least `(k, y)` with `y ∈ WStage k e` and `blockStart e ≤ y`, returning `y`. -/
def ttSimpleWitness (e : ℕ) : Part ℕ :=
  (Nat.rfind fun p : ℕ =>
    Part.some ((phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome &&
      decide (blockStart e ≤ (Nat.unpair p).2))).map fun p => (Nat.unpair p).2

/-- `ttSimpleWitness` is partial recursive. -/
theorem partrec_ttSimpleWitness : Partrec ttSimpleWitness := by
  have hPred : Primrec₂ (fun e p : ℕ =>
      (phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome &&
        decide (blockStart e ≤ (Nat.unpair p).2)) := by
    have h1 : Primrec₂ (fun e p : ℕ => (phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome) :=
      Primrec.option_isSome.comp <| primrec_phiN.comp <|
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair Primrec.fst).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
    have h2 : Primrec₂ (fun e p : ℕ => decide (blockStart e ≤ (Nat.unpair p).2)) :=
      (PrimrecRel.comp Primrec.nat_le
        (primrec_blockStart.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).decide
    exact Primrec.and.comp h1 h2
  exact (Partrec.rfind hPred.to_comp.partrec.to₂).map
    ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd)

/-- Every witness `y ∈ ttSimpleWitness e` lies in `W e` and satisfies `blockStart e ≤ y`
(hence `e ≤ blockOf y`). -/
theorem ttSimpleWitness_spec {e y : ℕ} (hy : y ∈ ttSimpleWitness e) :
    y ∈ W e ∧ blockStart e ≤ y ∧ e ≤ blockOf y := by
  simp only [ttSimpleWitness, Part.mem_map_iff] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  have hSpec : ((phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome &&
      decide (blockStart e ≤ (Nat.unpair p).2)) = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec hp)).symm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hSpec
  have hle : e ≤ blockOf (Nat.unpair p).2 := by
    by_contra hGt
    push Not at hGt
    have h1 : blockStart (blockOf (Nat.unpair p).2 + 1) ≤ blockStart e :=
      blockStart_strictMono.monotone (Nat.succ_le_of_lt hGt)
    have h2 := (blockOf_bounds (Nat.unpair p).2).2
    omega
  exact ⟨WStage_subset_W _ e hSpec.1, hSpec.2, hle⟩

/-- Whenever `W e` contains some `y ≥ blockStart e`, `ttSimpleWitness e` halts. -/
theorem ttSimpleWitness_dom_of_exists {e y : ℕ} (hyW : y ∈ W e) (hge : blockStart e ≤ y) :
    (ttSimpleWitness e).Dom := by
  obtain ⟨k, hk⟩ := (mem_W_iff_exists_stage e y).mp hyW
  have hk' : (phiN k e y).isSome = true := hk
  let pred : ℕ →. Bool := fun p =>
    Part.some ((phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome &&
      decide (blockStart e ≤ (Nat.unpair p).2))
  have hDom : (Nat.rfind pred).Dom := by
    rw [Nat.rfind_dom]
    refine ⟨Nat.pair k y, ?_, fun _ => trivial⟩
    rw [Part.mem_some_iff]
    exact Eq.symm (by simp [Nat.unpair_pair, hk', hge])
  refine Part.dom_iff_mem.mpr ⟨(Nat.unpair ((Nat.rfind pred).get hDom)).2, ?_⟩
  change _ ∈ (Nat.rfind pred).map fun p => (Nat.unpair p).2
  rw [Part.mem_map_iff]
  exact ⟨(Nat.rfind pred).get hDom, Part.get_mem hDom, rfl⟩

/-- **Constructive `tt`-Complete Simple Set (`ttCompleteSimpleSet`):**
Contains the entire block `B_x` whenever `x ∈ K`, plus at most one witness from each `W e`
in `⋃_{n ≥ e} B_n`. -/
def ttCompleteSimpleSet : Set ℕ :=
  { y : ℕ | blockOf y ∈ K } ∪ { y : ℕ | ∃ e : ℕ, y ∈ ttSimpleWitness e }

/-- `ttCompleteSimpleSet` is recursively enumerable. -/
theorem ttCompleteSimpleSet_isRE : IsRE ttCompleteSimpleSet := by
  have hLeft : IsRE { y : ℕ | blockOf y ∈ K } :=
    ManyOneRed.isRE_of ⟨blockOf, computable_blockOf, fun _ => Iff.rfl⟩ K_isRE
  have hRight : IsRE { y : ℕ | ∃ e : ℕ, y ∈ ttSimpleWitness e } :=
    isRE_range_partrec partrec_ttSimpleWitness
  exact isRE_union hLeft hRight

/-- Exact conjunctive block characterization: `x ∈ K ↔ ∀ y ∈ blockList x, y ∈ ttCompleteSimpleSet`. -/
theorem mem_K_iff_block_subset_ttCompleteSimpleSet (x : ℕ) :
    x ∈ K ↔ ∀ y ∈ blockList x, y ∈ ttCompleteSimpleSet := by
  constructor
  · intro hxK y hy
    have hB := (mem_blockList_iff x y).mp hy
    exact Or.inl (show blockOf y ∈ K by rw [blockOf_eq_of_bounds hB.1 hB.2]; exact hxK)
  · intro hAll
    by_contra hxNotK
    -- Every `y ∈ Finset.Ico (blockStart x) (blockStart (x + 1))` must enter via some
    -- `ttSimpleWitness e` with `e ≤ x`, giving at most `x + 1` elements in a block of size `x + 2`.
    let B : Finset ℕ := Finset.Ico (blockStart x) (blockStart (x + 1))
    have hEx : ∀ y ∈ B, ∃ e < x + 1, y ∈ ttSimpleWitness e := by
      intro y hy
      have hBounds := Finset.mem_Ico.mp hy
      have hIn : y ∈ ttCompleteSimpleSet := hAll y ((mem_blockList_iff x y).mpr hBounds)
      have hBlk : blockOf y = x := blockOf_eq_of_bounds hBounds.1 hBounds.2
      rcases hIn with hLeft | ⟨e, he⟩
      · exact absurd (hBlk ▸ hLeft) hxNotK
      · have hle : e ≤ blockOf y := (ttSimpleWitness_spec he).2.2
        exact ⟨e, by omega, he⟩
    classical
    let pick : ℕ → ℕ := fun y => if h : y ∈ B then Classical.choose (hEx y h) else 0
    have hInj : Set.InjOn pick (B : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have h1 : y₁ ∈ B := Finset.mem_coe.mp hy₁
      have h2 : y₂ ∈ B := Finset.mem_coe.mp hy₂
      have hw₁ : y₁ ∈ ttSimpleWitness (pick y₁) := by
        have hp : pick y₁ = Classical.choose (hEx y₁ h1) := by simp [pick, h1]
        rw [hp]
        exact (Classical.choose_spec (hEx y₁ h1)).2
      have hw₂ : y₂ ∈ ttSimpleWitness (pick y₂) := by
        have hp : pick y₂ = Classical.choose (hEx y₂ h2) := by simp [pick, h2]
        rw [hp]
        exact (Classical.choose_spec (hEx y₂ h2)).2
      rw [hEq] at hw₁
      exact Part.mem_unique hw₁ hw₂
    have hImg : B.image pick ⊆ Finset.range (x + 1) := by
      intro e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      have hp : pick y = Classical.choose (hEx y hy) := by simp [pick, hy]
      rw [hp, Finset.mem_range]
      exact (Classical.choose_spec (hEx y hy)).1
    have hCard : B.card ≤ x + 1 := by
      calc
        B.card = (B.image pick).card := (Finset.card_image_of_injOn hInj).symm
        _ ≤ (Finset.range (x + 1)).card := Finset.card_le_card hImg
        _ = x + 1 := Finset.card_range (x + 1)
    have hBCard : B.card = x + 2 := by
      simp only [B, Nat.card_Ico, blockStart]
      omega
    omega

/-- `K` is truth-table reducible to `ttCompleteSimpleSet` (via a conjunctive truth table over
`blockList x`). -/
theorem K_ttRed_ttCompleteSimpleSet : TTRed K ttCompleteSimpleSet := by
  have hAllPrim : Primrec (fun bs : List Bool => bs.all id) := by
    have hFold : Primrec (fun bs : List Bool => bs.foldr (fun b acc => b && acc) true) :=
      Primrec.list_foldr Primrec.id (Primrec.const true)
        (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    refine hFold.of_eq fun bs => ?_
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.foldr_cons, List.all_cons, id_eq]
      rw [ih]
  refine ⟨blockList, fun _ bs => bs.all id, primrec_blockList.to_comp,
    hAllPrim.to_comp.comp Computable.snd, fun x => ?_⟩
  rw [mem_K_iff_block_subset_ttCompleteSimpleSet x]
  simp [List.all_eq_true]

/-- `ttCompleteSimpleSet` is simple (RE, infinite complement via `Kᶜ`, meets every infinite RE set). -/
theorem ttCompleteSimpleSet_isSimple : IsSimple ttCompleteSimpleSet := by
  refine (isSimple_iff ttCompleteSimpleSet).mpr ⟨ttCompleteSimpleSet_isRE, ?_, ?_⟩
  · -- Infinite complement: each `x ∈ Kᶜ` contributes a witness `y_x ∈ blockList x ∩ S_ttᶜ`.
    have hPick : ∀ x : ℕ, x ∈ Kᶜ → ∃ y ∈ blockList x, y ∈ ttCompleteSimpleSetᶜ := by
      intro x hx
      by_contra hAll
      push Not at hAll
      exact hx ((mem_K_iff_block_subset_ttCompleteSimpleSet x).mpr fun y hy => by
        by_contra hNot
        exact hAll y hy hNot)
    classical
    let witness : ℕ → ℕ := fun x =>
      if h : x ∈ Kᶜ then Classical.choose (hPick x h) else 0
    have hInj : Set.InjOn witness Kᶜ := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have h1 : witness x₁ ∈ blockList x₁ := by
        have hp : witness x₁ = Classical.choose (hPick x₁ hx₁) := by
          dsimp only [witness]
          split_ifs
          rfl
        rw [hp]
        exact (Classical.choose_spec (hPick x₁ hx₁)).1
      have h2 : witness x₂ ∈ blockList x₂ := by
        have hp : witness x₂ = Classical.choose (hPick x₂ hx₂) := by
          dsimp only [witness]
          split_ifs
          rfl
        rw [hp]
        exact (Classical.choose_spec (hPick x₂ hx₂)).1
      have hb₁ := (mem_blockList_iff x₁ (witness x₁)).mp h1
      have hb₂ := (mem_blockList_iff x₂ (witness x₂)).mp h2
      rw [← blockOf_eq_of_bounds hb₁.1 hb₁.2, hEq, blockOf_eq_of_bounds hb₂.1 hb₂.2]
    have hImgSub : witness '' Kᶜ ⊆ ttCompleteSimpleSetᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      have hp : witness x = Classical.choose (hPick x hx) := by
        dsimp only [witness]
        split_ifs
        rfl
      rw [hp]
      exact (Classical.choose_spec (hPick x hx)).2
    exact (K_compl_infinite.image hInj).mono hImgSub
  · -- Meets every infinite RE set `W e`.
    intro E hRE hInf
    obtain ⟨e, rfl⟩ := hRE
    have hExists : ∃ y ∈ W e, blockStart e ≤ y := by
      by_contra hAll
      push Not at hAll
      exact hInf ((Finset.range (blockStart e)).finite_toSet.subset fun y hy =>
        Finset.mem_range.mpr (hAll y hy))
    obtain ⟨y, hyW, hge⟩ := hExists
    have hDom := ttSimpleWitness_dom_of_exists hyW hge
    let z := (ttSimpleWitness e).get hDom
    have hzMem : z ∈ ttSimpleWitness e := Part.get_mem hDom
    exact ⟨z, (ttSimpleWitness_spec hzMem).1, Or.inr ⟨e, hzMem⟩⟩

/-- `ttCompleteSimpleSet` is NOT many-one complete for RE (`¬ ManyOneRed K ttCompleteSimpleSet`). -/
theorem not_manyOneRed_K_ttCompleteSimpleSet : ¬ ManyOneRed K ttCompleteSimpleSet :=
  not_manyOneRed_K_of_isSimple ttCompleteSimpleSet_isSimple

/-- `ttCompleteSimpleSet` is simple yet NOT hypersimple (strict inclusion `Hypersimple ⊊ Simple`). -/
theorem ttCompleteSimpleSet_not_isHypersimple : ¬ IsHypersimple ttCompleteSimpleSet := fun hHyp =>
  not_ttRed_K_of_isHypersimple hHyp K_ttRed_ttCompleteSimpleSet

/-! ## Section 4: Flagship Theorem 3 — Strict `≤_m ⊊ ≤_tt ⊊ ≤_T` Separation on RE Sets -/

/-- **Flagship Theorem 3 (Post 1944 & Dekker 1954 Strict Reducibility & Structural Separation):**
1. Implication chain `ManyOneRed → TTRed → TuringRed` on all sets of natural numbers.
2. Strict `≤_m ⊊ ≤_tt` on RE sets (`K ≤_tt ttCompleteSimpleSet` and `¬ K ≤_m ttCompleteSimpleSet`).
3. Strict `≤_tt ⊊ ≤_T` on RE sets (`K ≤_T dekkerDeficiencyK`, in fact `dekkerDeficiencyK ≡_T K`,
   yet `¬ K ≤_tt dekkerDeficiencyK`).
4. Strict structural hierarchy inside RE:
   `ComputableRE ⊊ Hypersimple ⊊ Simple ⊊ NonComputableRE`. -/
theorem post_dekker_reducibility_separation_on_re :
    -- (1) General implication chain
    ((∀ A B : Set ℕ, ManyOneRed A B → TTRed A B) ∧
     (∀ A B : Set ℕ, TTRed A B → TuringRed A B)) ∧
    -- (2) Strict `≤_m ⊊ ≤_tt` on RE sets
    (IsRE K ∧ IsRE ttCompleteSimpleSet ∧
      TTRed K ttCompleteSimpleSet ∧ ¬ ManyOneRed K ttCompleteSimpleSet) ∧
    -- (3) Strict `≤_tt ⊊ ≤_T` on RE sets (Dekker 1954 + Post 1944)
    (IsRE K ∧ IsRE dekkerDeficiencyK ∧
      TuringEquiv dekkerDeficiencyK K ∧ ¬ TTRed K dekkerDeficiencyK) ∧
    -- (4) Structural hierarchy inside RE: Hypersimple ⊊ Simple ⊊ NonComputableRE
    ((∀ S : Set ℕ, IsHypersimple S → IsSimple S) ∧
     IsHypersimple dekkerDeficiencyK ∧
     (IsSimple ttCompleteSimpleSet ∧ ¬ IsHypersimple ttCompleteSimpleSet) ∧
     (IsRE K ∧ ¬ ComputablePred (fun x : ℕ => x ∈ K) ∧ ¬ IsSimple K)) := by
  refine ⟨⟨fun _ _ h => h.toTTRed, fun _ _ h => h.toTuringRed⟩,
    ⟨K_isRE, ttCompleteSimpleSet_isRE, K_ttRed_ttCompleteSimpleSet,
      not_manyOneRed_K_ttCompleteSimpleSet⟩,
    ⟨K_isRE, dekkerDeficiencyK_spec.1.1, dekkerDeficiencyK_spec.2,
      not_ttRed_K_dekkerDeficiencyK⟩,
    ⟨fun _ h => isSimple_of_isHypersimple h, dekkerDeficiencyK_spec.1,
      ⟨ttCompleteSimpleSet_isSimple, ttCompleteSimpleSet_not_isHypersimple⟩,
      ⟨K_isRE, K_not_computable, fun hKSimp =>
        not_manyOneRed_K_of_isSimple hKSimp (ManyOneRed.refl K)⟩⟩⟩

/-! ## Section 5: Kernel-Verified Concrete Finite-Prefix Deficiency-Set Witnesses -/

/-- Executable finite-prefix deficiency indicator: returns a list of Booleans marking `true`
at every index `i` where some later element in the prefix is strictly smaller. -/
def deficiencyPrefix : List ℕ → List Bool
  | [] => []
  | x :: xs => (xs.any (fun y => decide (y < x))) :: deficiencyPrefix xs

/-- Concrete 6-element prefix `[5, 2, 7, 3, 4, 6]` with deficient stages `{0, 2}` and true stages
`{1, 3, 4, 5}`. -/
def samplePrefix : List ℕ :=
  [5, 2, 7, 3, 4, 6]

/-- Kernel-verified (`rfl`) evaluation of `deficiencyPrefix` on `samplePrefix`:
stages `0` (`5 > 2`) and `2` (`7 > 3`) are deficient, while `1, 3, 4, 5` are true stages. -/
theorem deficiencyPrefix_samplePrefix :
    deficiencyPrefix samplePrefix = [true, false, true, false, false, false] :=
  rfl

/-- Concrete total injective extension `sampleEnum : ℕ → ℕ` of `samplePrefix`, mapping `n ≥ 6`
to `n + 10` (strictly above all prefix values). -/
def sampleEnum : ℕ → ℕ
  | 0 => 5
  | 1 => 2
  | 2 => 7
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | n + 6 => n + 10

/-- Kernel-verified concrete witness classifying stages `0..5` of `sampleEnum` into deficient
indices `{0, 2}` vs. true stages `{1, 3, 4, 5}`. -/
theorem sampleEnum_deficiency_witness :
    0 ∈ deficiencySet sampleEnum ∧
    1 ∉ deficiencySet sampleEnum ∧
    2 ∈ deficiencySet sampleEnum ∧
    3 ∉ deficiencySet sampleEnum ∧
    4 ∉ deficiencySet sampleEnum ∧
    5 ∉ deficiencySet sampleEnum := by
  refine ⟨⟨1, by decide, by decide⟩, ?_, ⟨3, by decide, by decide⟩, ?_, ?_, ?_⟩
  · rintro ⟨m, hm, hlt⟩
    match m with
    | 0 | 1 => omega
    | 2 | 3 | 4 | 5 => simp [sampleEnum] at hlt
    | k + 6 => simp [sampleEnum] at hlt
  · rintro ⟨m, hm, hlt⟩
    match m with
    | 0 | 1 | 2 | 3 => omega
    | 4 | 5 => simp [sampleEnum] at hlt
    | k + 6 =>
      simp [sampleEnum] at hlt
      omega
  · rintro ⟨m, hm, hlt⟩
    match m with
    | 0 | 1 | 2 | 3 | 4 => omega
    | 5 => simp [sampleEnum] at hlt
    | k + 6 =>
      simp [sampleEnum] at hlt
      omega
  · rintro ⟨m, hm, hlt⟩
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 => omega
    | k + 6 =>
      simp [sampleEnum] at hlt
      omega

end PNP.Dekker54
