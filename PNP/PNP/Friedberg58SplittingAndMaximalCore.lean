/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Friedberg58UniqueEnumCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Friedberg (1958) Theorems I & II: RE Decomposition and Maximal RE Sets

This module formalizes **Theorem I** (Decomposition / Splitting of Non-Computable RE Sets) and
**Theorem II** (Existence of a Maximal RE Set) of:

- **Richard M. Friedberg**, *Three theorems on recursive enumeration. I. Decomposition.
  II. Maximal set. III. Enumeration without duplication*, Journal of Symbolic Logic
  23(3):309–316 (1958), `doi:10.2307/2964290`.

## Main Components

1. **Injective computable enumeration (`Section 1`):**
   Every infinite RE set `A` admits a computable injective enumeration `f : ℕ → ℕ` with
   `Set.range f = A` (`exists_computable_inj_enum_of_infinite_isRE`).
2. **Friedberg Theorem I — RE Decomposition / Splitting (`Section 2`):**
   Constructive priority splitting `splitB0 f`, `splitB1 f` of any non-computable RE set `A`
   into two disjoint non-computable RE sets `B₀, B₁` with `B₀ ∪ B₁ = A`, `B₀ ∩ B₁ = ∅`, and
   Friedberg's strong splitting property: for every RE set `R` disjoint from `Bᵢ`, `R \ A` is RE
   (`friedberg58_theorem_i_splitting`).
3. **Friedberg Theorem II — Maximal RE Set (`Section 3`):**
   Constructive `e`-state movable-marker construction (`eState`, `maximalShifts`, `markerPos`,
   `friedbergMaximalSet`) proving `IsMaximal friedbergMaximalSet`: `friedbergMaximalSet` is RE,
   co-infinite, and for every RE set `R`, either `R ∩ Mᶜ` is finite or `Mᶜ \ R` is finite
   (`friedberg58_theorem_ii_maximal`).
4. **Structural hierarchy (`Section 4`):**
   Canonical finite-set bitmask encoding `decodeFinset`, strong arrays, `IsSimple`,
   `IsHyperimmune`, `IsHypersimple`, `ManyOneRed`, and the full chain
   `IsMaximal M → IsHypersimple M → IsSimple M → ¬ ComputablePred (· ∈ M) ∧ ¬ ManyOneRed K M`.
-/

namespace PNP.Friedberg58

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Injective Computable Enumeration of Infinite RE Sets -/

/-- Boolean membership test on `List ℕ` via `List.foldl`. -/
def listMemNat (xs : List ℕ) (x : ℕ) : Bool :=
  xs.foldl (fun acc y => acc || decide (y = x)) false

/-- Exact specification of `listMemNat`. -/
theorem listMemNat_eq_true_iff (xs : List ℕ) (x : ℕ) :
    listMemNat xs x = true ↔ x ∈ xs := by
  have hGen : ∀ (l : List ℕ) (b : Bool),
      l.foldl (fun acc y => acc || decide (y = x)) b = true ↔ b = true ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons a tl ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      tauto
  rw [listMemNat, hGen]
  simp

/-- `listMemNat` is primitive recursive. -/
theorem primrec_listMemNat : Primrec fun p : List ℕ × ℕ => listMemNat p.1 p.2 := by
  unfold listMemNat
  have hStep : Primrec₂ fun (p : List ℕ × ℕ) (q : Bool × ℕ) => q.1 || decide (q.2 = p.2) := by
    have hx := Primrec.snd.comp (Primrec.fst (α := List ℕ × ℕ) (β := Bool × ℕ))
    have hacc := Primrec.fst.comp (Primrec.snd (α := List ℕ × ℕ) (β := Bool × ℕ))
    have hy := Primrec.snd.comp (Primrec.snd (α := List ℕ × ℕ) (β := Bool × ℕ))
    exact (Primrec.or.comp hacc (Primrec.eq.comp hy hx).decide).to₂
  exact Primrec.list_foldl Primrec.fst (Primrec.const false) hStep

/-- Every infinite RE set admits a computable injective total enumeration `f : ℕ → ℕ`
with `Set.range f = A`. -/
theorem exists_computable_inj_enum_of_infinite_isRE {A : Set ℕ}
    (hRE : IsRE A) (hInf : A.Infinite) :
    ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ Set.range f = A := by
  obtain ⟨e, he⟩ := hRE
  -- Predicate: `p = Nat.pair s x` witnesses `x ∈ WStage e s` and `x ∉ seen`.
  let P : List ℕ → ℕ → Prop :=
    fun seen p => WStageBool e p.unpair.1 p.unpair.2 = true ∧ p.unpair.2 ∉ seen
  have : DecidableRel P := fun _ _ => inferInstance
  have hPComp : ComputablePred (fun q : List ℕ × ℕ => P q.1 q.2) := by
    have h1 : Primrec fun q : List ℕ × ℕ => WStageBool e q.2.unpair.1 q.2.unpair.2 :=
      primrec_WStageBool.comp
        (((Primrec.const e).pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have h2 : Primrec fun q : List ℕ × ℕ => !listMemNat q.1 q.2.unpair.2 :=
      Primrec.not.comp
        (primrec_listMemNat.comp
          (Primrec.fst.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
    refine ComputablePred.computable_iff.mpr ⟨fun q =>
        WStageBool e q.2.unpair.1 q.2.unpair.2 && !listMemNat q.1 q.2.unpair.2,
      (Primrec.and.comp h1 h2).to_comp, ?_⟩
    funext ⟨seen, p⟩
    simp only [P, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      listMemNat_eq_true_iff]
  have hEx : ∀ seen : List ℕ, ∃ p : ℕ, P seen p := by
    intro seen
    have hDiff : (A \ { x : ℕ | x ∈ seen }).Infinite :=
      hInf.sdiff (Set.Finite.subset (Finset.finite_toSet seen.toFinset) fun x hx => by
        simpa using hx)
    obtain ⟨x, hxA, hxNot⟩ := hDiff.nonempty
    obtain ⟨s, hs⟩ := (mem_W_iff_exists_WStage e x).mp (he.symm ▸ hxA)
    refine ⟨Nat.pair s x, ?_⟩
    simpa [P, Nat.unpair_pair] using And.intro hs hxNot
  let nextPair : List ℕ → ℕ := fun seen => Nat.find (hEx seen)
  let nextElem : List ℕ → ℕ := fun seen => (nextPair seen).unpair.2
  have hNextPairComp : Computable nextPair := Computable.find hPComp hEx
  have hNextElemComp : Computable nextElem :=
    (Primrec.snd.comp Primrec.unpair).to_comp.comp hNextPairComp
  let enumPrefix : ℕ → List ℕ :=
    fun n => Nat.rec ([] : List ℕ) (fun _ seen => seen ++ [nextElem seen]) n
  have hPrefixStep : Computable₂ fun (_ : ℕ) (q : ℕ × List ℕ) => q.2 ++ [nextElem q.2] := by
    have h1 : Computable fun p : ℕ × (ℕ × List ℕ) => p.2.2 ++ [nextElem p.2.2] :=
      Primrec.list_concat.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (hNextElemComp.comp (Computable.snd.comp Computable.snd))
    exact h1.to₂
  have hPrefixComp : Computable enumPrefix :=
    Computable.nat_rec Computable.id (Computable.const ([] : List ℕ)) hPrefixStep
  let f : ℕ → ℕ := fun n => nextElem (enumPrefix n)
  have hfComp : Computable f := hNextElemComp.comp hPrefixComp
  have hPrefixSucc : ∀ n, enumPrefix (n + 1) = enumPrefix n ++ [f n] := fun _ => rfl
  have hMemPrefix : ∀ {i j : ℕ}, i < j → f i ∈ enumPrefix j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ k ih =>
      rw [hPrefixSucc, List.mem_append, List.mem_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr rfl
  have hfNotMem : ∀ n, f n ∉ enumPrefix n :=
    fun n => (Nat.find_spec (hEx (enumPrefix n))).2
  have hfInA : ∀ n, f n ∈ A := fun n =>
    he ▸ WStage_subset_W e _ (Nat.find_spec (hEx (enumPrefix n))).1
  have hfInj : Function.Injective f := by
    intro i j hEq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hEq ▸ hMemPrefix hlt) (hfNotMem j)
    · rfl
    · exact absurd (hEq.symm ▸ hMemPrefix hgt) (hfNotMem i)
  refine ⟨f, hfComp, hfInj, ?_⟩
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact hfInA n
  · intro hxA
    obtain ⟨s, hs⟩ := (mem_W_iff_exists_WStage e x).mp (he.symm ▸ hxA)
    let p₀ := Nat.pair s x
    have hp0W : WStageBool e p₀.unpair.1 p₀.unpair.2 = true := by
      simpa [p₀, Nat.unpair_pair] using hs
    have hxMem : x ∈ enumPrefix (p₀ + 1) := by
      by_contra hxNot
      have hxNotEarlier : ∀ i ≤ p₀, x ∉ enumPrefix i := by
        intro i hi hIn
        have hSub : ∀ a b, a ≤ b → ∀ y ∈ enumPrefix a, y ∈ enumPrefix b := by
          intro a b hab
          induction b, hab using Nat.le_induction with
          | base => exact fun _ hy => hy
          | succ k _ ih => intro y hy; rw [hPrefixSucc]; exact List.mem_append_left _ (ih y hy)
        exact hxNot (hSub i (p₀ + 1) (by omega) x hIn)
      -- Each `i ≤ p₀` has `nextPair (enumPrefix i) ≤ p₀`, and all are pairwise distinct!
      let g : ℕ → ℕ := fun i => nextPair (enumPrefix i)
      have hgLe : ∀ i ∈ Finset.range (p₀ + 1), g i ∈ Finset.range (p₀ + 1) := by
        intro i hi
        rw [Finset.mem_range, Nat.lt_succ_iff] at hi ⊢
        refine Nat.find_min' (hEx (enumPrefix i)) ⟨hp0W, ?_⟩
        simpa [p₀, Nat.unpair_pair] using hxNotEarlier i hi
      have hgInj : Set.InjOn g (Finset.range (p₀ + 1) : Set ℕ) := by
        intro i _ j _ hEq
        have hfEq : f i = f j := congrArg (fun z => z.unpair.2) hEq
        exact hfInj hfEq
      have hSurj : Finset.image g (Finset.range (p₀ + 1)) = Finset.range (p₀ + 1) :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr hgLe)
          (by rw [Finset.card_image_of_injOn hgInj])
      have hp0In : p₀ ∈ Finset.image g (Finset.range (p₀ + 1)) := by
        rw [hSurj, Finset.mem_range]; omega
      obtain ⟨i, hi, hgi⟩ := Finset.mem_image.mp hp0In
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      have hfi : f i = x := by
        have := congrArg (fun z => z.unpair.2) hgi
        simpa [f, nextElem, g, p₀, Nat.unpair_pair] using this
      exact hxNot (hfi ▸ hMemPrefix (Nat.lt_succ_of_le hi))
    have hInPrefixEx : ∀ n, x ∈ enumPrefix n → ∃ i < n, f i = x := by
      intro n
      induction n with
      | zero => simp [enumPrefix]
      | succ k ih =>
        rw [hPrefixSucc, List.mem_append, List.mem_singleton]
        rintro (h | rfl)
        · obtain ⟨i, hi, rfl⟩ := ih h
          exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    obtain ⟨i, _, rfl⟩ := hInPrefixEx (p₀ + 1) hxMem
    exact ⟨i, rfl⟩

/-! ## Section 2: Friedberg (1958) Theorem I — RE Decomposition / Splitting -/

/-- Selects the least unsatisfied requirement `r ≤ s` such that `f s ∈ WStage (r / 2) s`. -/
def splitPickReq (f : ℕ → ℕ) (s : ℕ) (sat : List ℕ) : Option ℕ :=
  (List.range (s + 1)).foldr
    (fun r acc => if !listMemNat sat r && WStageBool (r / 2) s (f s) then some r else acc)
    none

/-- Exact specification of `splitPickReq`. -/
theorem splitPickReq_spec (f : ℕ → ℕ) (s : ℕ) (sat : List ℕ) :
    (∀ r, splitPickReq f s sat = some r →
      r ≤ s ∧ r ∉ sat ∧ WStageBool (r / 2) s (f s) = true ∧
      ∀ r' < r, r' ∈ sat ∨ WStageBool (r' / 2) s (f s) = false) ∧
    (splitPickReq f s sat = none →
      ∀ r ≤ s, r ∈ sat ∨ WStageBool (r / 2) s (f s) = false) := by
  let cond : ℕ → Bool := fun r => !listMemNat sat r && WStageBool (r / 2) s (f s)
  have hFold : ∀ n : ℕ,
      (∀ r, (List.range n).foldr (fun r acc => if cond r then some r else acc) none = some r →
        r < n ∧ cond r = true ∧ ∀ r' < r, cond r' = false) ∧
      ((List.range n).foldr (fun r acc => if cond r then some r else acc) none = none →
        ∀ r < n, cond r = false) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      cases hk : cond k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun r hr => ?_, fun hNone r hr => ?_⟩
        · obtain ⟨h1, h2, h3⟩ := ih.1 r hr
          exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact ih.2 hNone r hlt
          · exact hk
      · simp only [↓reduceIte]
        have hGen : ∀ (l : List ℕ) (d : ℕ),
            (l.foldr (fun r acc => if cond r then some r else acc) (some d) =
              match l.foldr (fun r acc => if cond r then some r else acc) none with
              | some r => some r
              | none => some d) := by
          intro l d
          induction l with
          | nil => rfl
          | cons a tl ihl =>
            simp only [List.foldr_cons]
            cases ha : cond a
            · simp [ihl]
            · simp
        rw [hGen (List.range k) k]
        cases hPrev : (List.range k).foldr (fun r acc => if cond r then some r else acc) none with
        | some r0 =>
          refine ⟨fun r hr => ?_, fun h => by cases h⟩
          simp only [Option.some.injEq] at hr
          subst hr
          obtain ⟨h1, h2, h3⟩ := ih.1 r0 hPrev
          exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
        | none =>
          refine ⟨fun r hr => ?_, fun h => by cases h⟩
          simp only [Option.some.injEq] at hr
          subst hr
          exact ⟨Nat.lt_succ_self k, hk, fun r' hr' => ih.2 hPrev r' hr'⟩
  have hCondTrue : ∀ r, cond r = true ↔ r ∉ sat ∧ WStageBool (r / 2) s (f s) = true := by
    intro r
    simp only [cond, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      listMemNat_eq_true_iff]
  have hCondFalse : ∀ r, cond r = false ↔ r ∈ sat ∨ WStageBool (r / 2) s (f s) = false := by
    intro r
    cases hc : cond r
    · simp only [true_iff]
      by_contra hNot
      push Not at hNot
      have hW : WStageBool (r / 2) s (f s) = true := Bool.eq_true_of_not_eq_false hNot.2
      have hT := (hCondTrue r).mpr ⟨hNot.1, hW⟩
      rw [hc] at hT; cases hT
    · simp only [Bool.true_eq_false, false_iff, not_or]
      have ⟨h1, h2⟩ := (hCondTrue r).mp hc
      exact ⟨h1, by simp [h2]⟩
  obtain ⟨h1, h2⟩ := hFold (s + 1)
  refine ⟨fun r hr => ?_, fun hNone r hr => (hCondFalse r).mp (h2 hNone r (Nat.lt_succ_of_le hr))⟩
  obtain ⟨hLt, hT, hMin⟩ := h1 r hr
  obtain ⟨hNotSat, hW⟩ := (hCondTrue r).mp hT
  exact ⟨Nat.lt_succ_iff.mp hLt, hNotSat, hW, fun r' hr' => (hCondFalse r').mp (hMin r' hr')⟩

/-- Stage-`s` state `(sat, lastSide)` of Friedberg's Theorem I priority splitting. -/
def splitState (f : ℕ → ℕ) : ℕ → List ℕ × Bool
  | 0 => ([], false)
  | s + 1 =>
      let prev := splitState f s
      match splitPickReq f s prev.1 with
      | none => (prev.1, false)
      | some r => (r :: prev.1, decide (r % 2 = 1))

/-- Which half `f s` is placed into: `false` for `B₀`, `true` for `B₁`. -/
def splitSide (f : ℕ → ℕ) (s : ℕ) : Bool :=
  (splitState f (s + 1)).2

/-- The list of requirements already satisfied before stage `s`. -/
def splitSat (f : ℕ → ℕ) (s : ℕ) : List ℕ :=
  (splitState f s).1

/-- `splitState f` is computable whenever `f` is computable. -/
theorem computable_splitState {f : ℕ → ℕ} (hf : Computable f) :
    Computable (splitState f) := by
  let pickAux : (ℕ × ℕ) × List ℕ → Option ℕ := fun q =>
    (List.range (q.1.1 + 1)).foldr
      (fun r acc => if !listMemNat q.2 r && WStageBool (r / 2) q.1.1 q.1.2 then some r else acc)
      none
  have hPickAuxPrim : Primrec pickAux := by
    unfold pickAux
    have hStep : Primrec₂ fun (p : (ℕ × ℕ) × List ℕ) (q : ℕ × Option ℕ) =>
        if !listMemNat p.2 q.1 && WStageBool (q.1 / 2) p.1.1 p.1.2 then some q.1 else q.2 := by
      have hS := Primrec.fst.comp (Primrec.fst.comp
        (Primrec.fst (α := (ℕ × ℕ) × List ℕ) (β := ℕ × Option ℕ)))
      have hX := Primrec.snd.comp (Primrec.fst.comp
        (Primrec.fst (α := (ℕ × ℕ) × List ℕ) (β := ℕ × Option ℕ)))
      have hSat := Primrec.snd.comp
        (Primrec.fst (α := (ℕ × ℕ) × List ℕ) (β := ℕ × Option ℕ))
      have hR := Primrec.fst.comp
        (Primrec.snd (α := (ℕ × ℕ) × List ℕ) (β := ℕ × Option ℕ))
      have hAcc := Primrec.snd.comp
        (Primrec.snd (α := (ℕ × ℕ) × List ℕ) (β := ℕ × Option ℕ))
      have hDiv := Primrec.nat_div.comp hR (Primrec.const 2)
      have hCondB := Primrec.and.comp
        (Primrec.not.comp (primrec_listMemNat.comp (hSat.pair hR)))
        (primrec_WStageBool.comp ((hDiv.pair hS).pair hX))
      have hCond : PrimrecPred fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ) =>
          (!listMemNat q.1.2 q.2.1 && WStageBool (q.2.1 / 2) q.1.1.1 q.1.1.2) = true :=
        ⟨inferInstance, hCondB.of_eq fun _ => by simp⟩
      have hBody : Primrec fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ) =>
          if !listMemNat q.1.2 q.2.1 && WStageBool (q.2.1 / 2) q.1.1.1 q.1.1.2 then
            some q.2.1
          else q.2.2 :=
        (Primrec.ite hCond (Primrec.option_some.comp hR) hAcc).of_eq fun q => by
          cases (!listMemNat q.1.2 q.2.1 && WStageBool (q.2.1 / 2) q.1.1.1 q.1.1.2) <;> simp
      exact hBody.to₂
    exact Primrec.list_foldr
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const (none : Option ℕ)) hStep
  have hPick : Computable fun p : ℕ × List ℕ => splitPickReq f p.1 p.2 :=
    (hPickAuxPrim.to_comp.comp ((Computable.fst.pair (hf.comp Computable.fst)).pair
      Computable.snd)).of_eq fun _ => rfl
  let stepAux : Option ℕ × List ℕ → List ℕ × Bool := fun q =>
    match q.1 with
    | none => (q.2, false)
    | some r => (r :: q.2, decide (r % 2 = 1))
  have hStepAuxPrim : Primrec stepAux := by
    unfold stepAux
    have hSome : Primrec₂ fun (q : Option ℕ × List ℕ) (r : ℕ) =>
        (r :: q.2, decide (r % 2 = 1)) := by
      have hSat := Primrec.snd.comp (Primrec.fst (α := Option ℕ × List ℕ) (β := ℕ))
      have hR := Primrec.snd (α := Option ℕ × List ℕ) (β := ℕ)
      have hCons := Primrec.list_cons.comp hR hSat
      have hMod := (Primrec.eq.comp (Primrec.nat_mod.comp hR (Primrec.const 2))
        (Primrec.const 1)).decide
      exact (hCons.pair hMod).to₂
    exact (Primrec.option_casesOn Primrec.fst (Primrec.snd.pair (Primrec.const false)) hSome).of_eq
      fun q => by cases q.1 <;> rfl
  have hStep : Computable₂ fun (_ : ℕ) (q : ℕ × (List ℕ × Bool)) =>
      stepAux (splitPickReq f q.1 q.2.1, q.2.1) := by
    have h1 : Computable fun p : ℕ × (ℕ × (List ℕ × Bool)) =>
        stepAux (splitPickReq f p.2.1 p.2.2.1, p.2.2.1) :=
      hStepAuxPrim.to_comp.comp
        ((hPick.comp ((Computable.fst.comp Computable.snd).pair
          (Computable.fst.comp (Computable.snd.comp Computable.snd)))).pair
          (Computable.fst.comp (Computable.snd.comp Computable.snd)))
    exact h1.to₂
  exact (Computable.nat_rec Computable.id (Computable.const (([] : List ℕ), false)) hStep).of_eq
    fun s => by
      induction s with
      | zero => rfl
      | succ s ih =>
        dsimp only [id_eq] at ih
        change stepAux (splitPickReq f s _, _) = splitState f (s + 1)
        rw [ih]
        rfl

/-- First Friedberg splitting half `B₀ := { f s | splitSide f s = false }`. -/
def splitB0 (f : ℕ → ℕ) : Set ℕ :=
  { x : ℕ | ∃ s : ℕ, f s = x ∧ splitSide f s = false }

/-- Second Friedberg splitting half `B₁ := { f s | splitSide f s = true }`. -/
def splitB1 (f : ℕ → ℕ) : Set ℕ :=
  { x : ℕ | ∃ s : ℕ, f s = x ∧ splitSide f s = true }

/-- `splitB0 f` is RE whenever `f` is computable. -/
theorem splitB0_isRE {f : ℕ → ℕ} (hf : Computable f) : IsRE (splitB0 f) := by
  have hSide : Computable (splitSide f) :=
    Computable.snd.comp ((computable_splitState hf).comp (Primrec.succ.to_comp))
  have hPred : Computable fun p : ℕ × ℕ => decide (f p.2 = p.1) && !splitSide f p.2 :=
    Primrec.and.to_comp.comp
      ((Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.comp
        ((hf.comp Computable.snd).pair Computable.fst))
      (Primrec.not.to_comp.comp (hSide.comp Computable.snd))
  have hEq : splitB0 f = { x : ℕ | ∃ s : ℕ, (decide (f s = x) && !splitSide f s) = true } := by
    ext x
    simp [splitB0]
  rw [hEq]
  exact isRE_of_exists_computable_bool hPred

/-- `splitB1 f` is RE whenever `f` is computable. -/
theorem splitB1_isRE {f : ℕ → ℕ} (hf : Computable f) : IsRE (splitB1 f) := by
  have hSide : Computable (splitSide f) :=
    Computable.snd.comp ((computable_splitState hf).comp (Primrec.succ.to_comp))
  have hPred : Computable fun p : ℕ × ℕ => decide (f p.2 = p.1) && splitSide f p.2 :=
    Primrec.and.to_comp.comp
      ((Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.comp
        ((hf.comp Computable.snd).pair Computable.fst))
      (hSide.comp Computable.snd)
  have hEq : splitB1 f = { x : ℕ | ∃ s : ℕ, (decide (f s = x) && splitSide f s) = true } := by
    ext x
    simp [splitB1]
  rw [hEq]
  exact isRE_of_exists_computable_bool hPred

/-- `splitB0 f ∪ splitB1 f = Set.range f`. -/
theorem splitB0_union_splitB1 (f : ℕ → ℕ) : splitB0 f ∪ splitB1 f = Set.range f := by
  ext x
  simp only [Set.mem_union, splitB0, splitB1, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro (⟨s, rfl, _⟩ | ⟨s, rfl, _⟩) <;> exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    cases h : splitSide f s
    · exact Or.inl ⟨s, rfl, h⟩
    · exact Or.inr ⟨s, rfl, h⟩

/-- When `f` is injective, `splitB0 f` and `splitB1 f` are disjoint. -/
theorem splitB0_inter_splitB1 {f : ℕ → ℕ} (hfInj : Function.Injective f) :
    splitB0 f ∩ splitB1 f = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, splitB0, splitB1, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨s0, rfl, h0⟩ ⟨s1, hEq, h1⟩
  have hsEq : s1 = s0 := hfInj hEq
  subst hsEq
  rw [h0] at h1
  cases h1

/-- Monotonicity of satisfied requirements `splitSat f`. -/
private theorem splitSat_mono (f : ℕ → ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    ∀ r ∈ splitSat f s₁, r ∈ splitSat f s₂ := by
  induction s₂, hs using Nat.le_induction with
  | base => exact fun _ hr => hr
  | succ k _ ih =>
    intro r hr
    have hMem := ih r hr
    simp only [splitSat, splitState]
    cases splitPickReq f k (splitState f k).1 with
    | none => exact hMem
    | some r0 => exact List.mem_cons_of_mem r0 hMem

/-- Every requirement `r` is picked by `splitPickReq` at most once across all stages. -/
private theorem splitPickReq_at_most_once (f : ℕ → ℕ) {s₁ s₂ r : ℕ}
    (h1 : splitPickReq f s₁ (splitSat f s₁) = some r)
    (h2 : splitPickReq f s₂ (splitSat f s₂) = some r) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · have hInNext : r ∈ splitSat f (s₁ + 1) := by
      change r ∈ (match splitPickReq f s₁ (splitSat f s₁) with
        | none => ((splitState f s₁).1, false)
        | some r0 => (r0 :: (splitState f s₁).1, decide (r0 % 2 = 1))).1
      rw [h1]
      exact List.mem_cons_self
    have hInS2 : r ∈ splitSat f s₂ := splitSat_mono f hlt r hInNext
    exact absurd hInS2 ((splitPickReq_spec f s₂ (splitSat f s₂)).1 r h2).2.1
  · rfl
  · have hInNext : r ∈ splitSat f (s₂ + 1) := by
      change r ∈ (match splitPickReq f s₂ (splitSat f s₂) with
        | none => ((splitState f s₂).1, false)
        | some r0 => (r0 :: (splitState f s₂).1, decide (r0 % 2 = 1))).1
      rw [h2]
      exact List.mem_cons_self
    have hInS1 : r ∈ splitSat f s₁ := splitSat_mono f hgt r hInNext
    exact absurd hInS1 ((splitPickReq_spec f s₁ (splitSat f s₁)).1 r h1).2.1

/-- Core strong Friedberg splitting lemma: for any RE set `W e` disjoint from `splitB0 f`
(when `side = false`) or `splitB1 f` (when `side = true`), `W e \ Set.range f` is RE. -/
theorem friedberg_splitting_disjoint_re {f : ℕ → ℕ} (hfComp : Computable f)
    (side : Bool) (e : ℕ)
    (hDisj : W e ∩ (if side then splitB1 f else splitB0 f) = ∅) :
    IsRE (W e \ Set.range f) := by
  let rStar : ℕ := 2 * e + (if side then 1 else 0)
  have hrDiv : rStar / 2 = e := by cases side <;> simp [rStar]; omega
  have hrMod : decide (rStar % 2 = 1) = side := by cases side <;> simp [rStar]
  -- Requirement `rStar` is NEVER picked at any stage `s`!
  have hNever : ∀ s : ℕ, splitPickReq f s (splitSat f s) ≠ some rStar := by
    intro s hPick
    have hW := ((splitPickReq_spec f s (splitSat f s)).1 rStar hPick).2.2.1
    rw [hrDiv] at hW
    have hInW : f s ∈ W e := WStage_subset_W e s hW
    have hSideEq : splitSide f s = side := by
      change (match splitPickReq f s (splitSat f s) with
        | none => ((splitState f s).1, false)
        | some r => (r :: (splitState f s).1, decide (r % 2 = 1))).2 = side
      rw [hPick]
      exact hrMod
    have hInB : f s ∈ (if side then splitB1 f else splitB0 f) := by
      cases side <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact ⟨s, rfl, hSideEq⟩
    have hMemEmpty : f s ∈ (∅ : Set ℕ) := hDisj ▸ ⟨hInW, hInB⟩
    exact Set.notMem_empty (f s) hMemEmpty
  -- Since each `r < rStar` is picked at most once, there is `s₀ ≥ rStar` after which
  -- no requirement `r < rStar` is ever picked.
  have hBound : ∃ s₀ ≥ rStar, ∀ s ≥ s₀, ∀ r < rStar,
      splitPickReq f s (splitSat f s) ≠ some r := by
    classical
    let stageOf : ℕ → ℕ := fun r =>
      if h : ∃ s, splitPickReq f s (splitSat f s) = some r then Classical.choose h + 1 else 0
    refine ⟨max rStar ((Finset.range rStar).sup stageOf), le_max_left _ _, fun s hs r hr hPick => ?_⟩
    have hEx : ∃ t, splitPickReq f t (splitSat f t) = some r := ⟨s, hPick⟩
    have hChosen := Classical.choose_spec hEx
    have hsEq : s = Classical.choose hEx := splitPickReq_at_most_once f hPick hChosen
    have hLe : stageOf r ≤ (Finset.range rStar).sup stageOf :=
      Finset.le_sup (f := stageOf) (Finset.mem_range.mpr hr)
    have hStEq : stageOf r = Classical.choose hEx + 1 := by simp [stageOf, hEx]
    have hsGe : stageOf r ≤ s := le_trans hLe (le_trans (le_max_right _ _) hs)
    omega
  obtain ⟨s₀, hs0Ge, hNoLower⟩ := hBound
  -- Also `rStar` is never in `splitSat f s` for any `s`.
  have hrNotSat : ∀ s : ℕ, rStar ∉ splitSat f s := by
    intro s
    induction s with
    | zero => simp [splitSat, splitState]
    | succ k ih =>
      simp only [splitSat, splitState]
      cases hP : splitPickReq f k (splitState f k).1 with
      | none => exact ih
      | some r =>
        simp only [List.mem_cons, not_or]
        exact ⟨fun hEq => hNever k (hEq ▸ hP), ih⟩
  -- Define the RE set `C := { x | ∃ s, WStageBool e s x = true ∧ ∀ t ≤ s, f t ≠ x }`.
  let C : Set ℕ := { x : ℕ | ∃ s : ℕ, WStageBool e s x = true ∧ ∀ t ≤ s, f t ≠ x }
  have hCRE : IsRE C := by
    -- Compute `notSeenUpTo s x := (List.range (s + 1)).foldl (fun acc t => acc && decide (f t ≠ x)) true`.
    -- Even cleaner: build `prefVals s := (List.range (s + 1)).map f` via `Computable.nat_rec`!
    let prefVals : ℕ → List ℕ := fun s =>
      Nat.rec [f 0] (fun k acc => acc ++ [f (k + 1)]) s
    have hPrefStep : Computable₂ fun (_ : ℕ) (q : ℕ × List ℕ) => q.2 ++ [f (q.1 + 1)] := by
      have h1 : Computable fun p : ℕ × (ℕ × List ℕ) => p.2.2 ++ [f (p.2.1 + 1)] :=
        Primrec.list_concat.to_comp.comp
          (Computable.snd.comp Computable.snd)
          (hfComp.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
      exact h1.to₂
    have hPrefComp : Computable prefVals :=
      Computable.nat_rec Computable.id (Computable.const [f 0]) hPrefStep
    have hPrefSpec : ∀ s x, x ∈ prefVals s ↔ ∃ t ≤ s, f t = x := by
      intro s x
      induction s with
      | zero => simp [prefVals, eq_comm]
      | succ k ih =>
        change x ∈ prefVals k ++ [f (k + 1)] ↔ ∃ t ≤ k + 1, f t = x
        rw [List.mem_append, List.mem_singleton, ih]
        constructor
        · rintro (⟨t, ht, rfl⟩ | rfl)
          · exact ⟨t, Nat.le_succ_of_le ht, rfl⟩
          · exact ⟨k + 1, le_rfl, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          rcases Nat.le_succ_iff.mp ht with hle | rfl
          · exact Or.inl ⟨t, hle, rfl⟩
          · exact Or.inr rfl
    have hPred : Computable fun p : ℕ × ℕ =>
        WStageBool e p.2 p.1 && !listMemNat (prefVals p.2) p.1 :=
      Primrec.and.to_comp.comp
        (primrec_WStageBool.to_comp.comp
          (((Computable.const e).pair Computable.snd).pair Computable.fst))
        (Primrec.not.to_comp.comp
          (primrec_listMemNat.to_comp.comp ((hPrefComp.comp Computable.snd).pair Computable.fst)))
    have hCEq : C = { x : ℕ | ∃ s : ℕ,
        (WStageBool e s x && !listMemNat (prefVals s) x) = true } := by
      ext x
      simp only [C, Set.mem_ofPred_eq, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, listMemNat_eq_true_iff, hPrefSpec, not_exists, not_and]
    rw [hCEq]
    exact isRE_of_exists_computable_bool hPred
  -- Show `C ∩ Set.range f` is finite (contained in `f '' { t | t < s₀ }`).
  have hFin : (C ∩ Set.range f).Finite := by
    refine Set.Finite.subset ((Finset.range s₀).finite_toSet.image f) ?_
    rintro x ⟨⟨s, hsW, hsNot⟩, ⟨t, rfl⟩⟩
    refine ⟨t, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hGe
    have htGe : s₀ ≤ t := Nat.le_of_not_lt hGe
    have hsLtT : s < t := by
      by_contra hLe
      exact hsNot t (Nat.le_of_not_lt hLe) rfl
    have hWt : WStageBool (rStar / 2) t (f t) = true := by
      rw [hrDiv]; exact WStageBool_mono (Nat.le_of_lt hsLtT) hsW
    cases hPick : splitPickReq f t (splitSat f t) with
    | none =>
      rcases (splitPickReq_spec f t (splitSat f t)).2 hPick rStar (le_trans hs0Ge htGe) with
        hIn | hF
      · exact hrNotSat t hIn
      · rw [hWt] at hF; cases hF
    | some r =>
      rcases lt_trichotomy r rStar with hlt | rfl | hgt
      · exact hNoLower t htGe r hlt hPick
      · exact hNever t hPick
      · rcases ((splitPickReq_spec f t (splitSat f t)).1 r hPick).2.2.2 rStar hgt with hIn | hF
        · exact hrNotSat t hIn
        · rw [hWt] at hF; cases hF
  -- Finally, `W e \ Set.range f = C \ (C ∩ Set.range f)`.
  have hDiffEq : W e \ Set.range f = C \ (C ∩ Set.range f) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and]
    constructor
    · rintro ⟨hxW, hxNot⟩
      obtain ⟨s, hs⟩ := (mem_W_iff_exists_WStage e x).mp hxW
      exact ⟨⟨s, hs, fun t _ hEq => hxNot ⟨t, hEq⟩⟩, fun _ => hxNot⟩
    · rintro ⟨hxC, hNot⟩
      have hxNot : x ∉ Set.range f := hNot hxC
      obtain ⟨s, hs, _⟩ := hxC
      exact ⟨WStage_subset_W e s hs, hxNot⟩
  rw [hDiffEq]
  exact isRE_sdiff_finite hCRE hFin

/-- **Friedberg (1958) Theorem I (RE Decomposition / Splitting Theorem):**
Every non-computable RE set `A` decomposes into two disjoint non-computable RE sets `B₀, B₁`
(`B₀ ∪ B₁ = A`, `B₀ ∩ B₁ = ∅`) satisfying Friedberg's strong splitting property: for every
RE set `R` disjoint from `Bᵢ`, `R \ A` is RE. -/
theorem friedberg58_theorem_i_splitting {A : Set ℕ}
    (hARE : IsRE A) (hANonComp : ¬ ComputablePred (fun x : ℕ => x ∈ A)) :
    ∃ B₀ B₁ : Set ℕ,
      IsRE B₀ ∧ IsRE B₁ ∧
      B₀ ∪ B₁ = A ∧ B₀ ∩ B₁ = ∅ ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ B₀) ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ B₁) ∧
      (∀ R : Set ℕ, IsRE R → R ∩ B₀ = ∅ → IsRE (R \ A)) ∧
      (∀ R : Set ℕ, IsRE R → R ∩ B₁ = ∅ → IsRE (R \ A)) := by
  have hAInf : A.Infinite := fun hFin => hANonComp (computablePred_of_finite hFin)
  obtain ⟨f, hfComp, hfInj, hfRange⟩ := exists_computable_inj_enum_of_infinite_isRE hARE hAInf
  refine ⟨splitB0 f, splitB1 f, splitB0_isRE hfComp, splitB1_isRE hfComp,
    by rw [splitB0_union_splitB1, hfRange], splitB0_inter_splitB1 hfInj, ?_, ?_, ?_, ?_⟩
  · intro hB0Comp
    have hComplRE : IsRE (splitB0 f)ᶜ := ((computablePred_iff_isRE_and_compl _).mp hB0Comp).2
    obtain ⟨e, he⟩ := hComplRE
    have hDisj : W e ∩ (if false then splitB1 f else splitB0 f) = ∅ := by
      simp [he, Set.compl_inter_self]
    have hDiff := friedberg_splitting_disjoint_re hfComp false e hDisj
    have hAComplEq : Aᶜ = W e \ Set.range f := by
      rw [he, hfRange]
      ext x
      simp only [Set.mem_compl_iff, Set.mem_sdiff, iff_and_self]
      intro hxNotA hxB0
      have hSub : splitB0 f ⊆ Set.range f := by
        rw [← splitB0_union_splitB1]; exact Set.subset_union_left
      exact hxNotA (hfRange ▸ hSub hxB0)
    rw [← hAComplEq] at hDiff
    exact hANonComp ((computablePred_iff_isRE_and_compl A).mpr ⟨hARE, hDiff⟩)
  · intro hB1Comp
    have hComplRE : IsRE (splitB1 f)ᶜ := ((computablePred_iff_isRE_and_compl _).mp hB1Comp).2
    obtain ⟨e, he⟩ := hComplRE
    have hDisj : W e ∩ (if true then splitB1 f else splitB0 f) = ∅ := by
      simp [he, Set.compl_inter_self]
    have hDiff := friedberg_splitting_disjoint_re hfComp true e hDisj
    have hAComplEq : Aᶜ = W e \ Set.range f := by
      rw [he, hfRange]
      ext x
      simp only [Set.mem_compl_iff, Set.mem_sdiff, iff_and_self]
      intro hxNotA hxB1
      have hSub : splitB1 f ⊆ Set.range f := by
        rw [← splitB0_union_splitB1]; exact Set.subset_union_right
      exact hxNotA (hfRange ▸ hSub hxB1)
    rw [← hAComplEq] at hDiff
    exact hANonComp ((computablePred_iff_isRE_and_compl A).mpr ⟨hARE, hDiff⟩)
  · rintro R ⟨e, rfl⟩ hDisj
    rw [← hfRange]
    exact friedberg_splitting_disjoint_re hfComp false e (by simpa using hDisj)
  · rintro R ⟨e, rfl⟩ hDisj
    rw [← hfRange]
    exact friedberg_splitting_disjoint_re hfComp true e (by simpa using hDisj)

/-! ## Section 3: Friedberg (1958) Theorem II — Constructive Maximal RE Set -/

/-- Monotone bounded `ℕ → ℕ` sequences eventually stabilize. -/
theorem monotone_bounded_stabilizes {g : ℕ → ℕ} {B : ℕ}
    (hMono : Monotone g) (hBd : ∀ s, g s < B) :
    ∃ s₀, ∀ s ≥ s₀, g s = g s₀ := by
  suffices ∀ k s, B - g s ≤ k → ∃ s₀ ≥ s, ∀ t ≥ s₀, g t = g s₀ by
    obtain ⟨s₀, _, hs₀⟩ := this B 0 (Nat.sub_le _ _)
    exact ⟨s₀, hs₀⟩
  intro k
  induction k with
  | zero =>
    intro s hs
    have := hBd s
    omega
  | succ k ih =>
    intro s hs
    by_cases hAll : ∀ t ≥ s, g t = g s
    · exact ⟨s, le_rfl, hAll⟩
    · push Not at hAll
      obtain ⟨t, ht, hne⟩ := hAll
      have hlt : g s < g t := lt_of_le_of_ne (hMono ht) (Ne.symm hne)
      obtain ⟨s₀, hs₀, hStab⟩ := ih t (by omega)
      exact ⟨s₀, le_trans ht hs₀, hStab⟩

/-- The `e`-state `σ(e, x, s) = ∑_{i=0}^{e} 2^{e-i} · 1_{x ∈ W_{i, s}}`, defined recursively
so that higher priority indices `i` occupy more significant bits. -/
def eState : ℕ → ℕ → ℕ → ℕ
  | 0, x, s => if WStageBool 0 s x then 1 else 0
  | e + 1, x, s => 2 * eState e x s + (if WStageBool (e + 1) s x then 1 else 0)

/-- `eState e x s` is strictly bounded by `2 ^ (e + 1)`. -/
theorem eState_lt_pow (e x s : ℕ) : eState e x s < 2 ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [eState, zero_add, pow_one]
    cases WStageBool 0 s x <;> simp
  | succ e ih =>
    simp only [eState, pow_succ]
    cases WStageBool (e + 1) s x <;> simp <;> omega

/-- `eState e x s` is monotone in the stage `s`. -/
theorem eState_mono_stage (e x : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    eState e x s₁ ≤ eState e x s₂ := by
  induction e with
  | zero =>
    simp only [eState]
    cases h1 : WStageBool 0 s₁ x
    · simp
    · simp [WStageBool_mono hs h1]
  | succ e ih =>
    simp only [eState]
    cases h1 : WStageBool (e + 1) s₁ x
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
    · simp only [↓reduceIte, WStageBool_mono hs h1]; omega

/-- Lexicographic prefix dominance: a strict inequality in `e₁`-states persists to all
`e₂ ≥ e₁`. -/
theorem eState_prefix_lt {e₁ e₂ x y s : ℕ} (hle : e₁ ≤ e₂)
    (hlt : eState e₁ x s < eState e₁ y s) :
    eState e₂ x s < eState e₂ y s := by
  induction e₂, hle using Nat.le_induction with
  | base => exact hlt
  | succ k _ ih =>
    simp only [eState]
    cases WStageBool (k + 1) s x <;> cases WStageBool (k + 1) s y <;> simp <;> omega

/-- Equal `e`-states at two stages `s₁, s₂` for two elements `x, y` imply identical stage
memberships in `W_0, …, W_e`. -/
theorem eState_eq_imp_WStageBool_eq_gen {e x y s₁ s₂ : ℕ}
    (hEq : eState e x s₁ = eState e y s₂) :
    ∀ i ≤ e, WStageBool i s₁ x = WStageBool i s₂ y := by
  induction e with
  | zero =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simp only [eState] at hEq
    cases h1 : WStageBool 0 s₁ x <;> cases h2 : WStageBool 0 s₂ y <;> simp [h1, h2] at hEq ⊢
  | succ e ih =>
    intro i hi
    simp only [eState] at hEq
    have hLast : (if WStageBool (e + 1) s₁ x = true then 1 else 0) =
        (if WStageBool (e + 1) s₂ y = true then 1 else 0) := by
      cases h1 : WStageBool (e + 1) s₁ x <;> cases h2 : WStageBool (e + 1) s₂ y <;>
        simp [h1, h2] at hEq ⊢ <;> omega
    have hPrev : eState e x s₁ = eState e y s₂ := by omega
    rcases Nat.le_succ_iff.mp hi with hle | rfl
    · exact ih hPrev i hle
    · cases h1 : WStageBool (e + 1) s₁ x <;> cases h2 : WStageBool (e + 1) s₂ y <;>
        simp [h1, h2] at hLast ⊢

/-- Equal `e`-states imply identical stage-`s` memberships in `W_0, …, W_e`. -/
theorem eState_eq_imp_WStageBool_eq {e x y s : ℕ}
    (hEq : eState e x s = eState e y s) :
    ∀ i ≤ e, WStageBool i s x = WStageBool i s y :=
  eState_eq_imp_WStageBool_eq_gen hEq

/-- `eState` is primitive recursive in `((e, x), s)`. -/
theorem primrec_eState : Primrec fun p : (ℕ × ℕ) × ℕ => eState p.1.1 p.1.2 p.2 := by
  have hBase : Primrec fun p : (ℕ × ℕ) × ℕ => if WStageBool 0 p.2 p.1.2 then 1 else 0 := by
    have hCond : PrimrecPred fun p : (ℕ × ℕ) × ℕ => WStageBool 0 p.2 p.1.2 = true :=
      ⟨inferInstance, (primrec_WStageBool.comp
        (((Primrec.const 0).pair Primrec.snd).pair (Primrec.snd.comp Primrec.fst))).of_eq
        fun _ => by simp⟩
    exact (Primrec.ite hCond (Primrec.const 1) (Primrec.const 0)).of_eq fun p => by
      cases WStageBool 0 p.2 p.1.2 <;> simp
  have hStep : Primrec₂ fun (p : (ℕ × ℕ) × ℕ) (q : ℕ × ℕ) =>
      2 * q.2 + (if WStageBool (q.1 + 1) p.2 p.1.2 then 1 else 0) := by
    have hp := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ × ℕ)
    have hk := Primrec.fst.comp (Primrec.snd (α := (ℕ × ℕ) × ℕ) (β := ℕ × ℕ))
    have hacc := Primrec.snd.comp (Primrec.snd (α := (ℕ × ℕ) × ℕ) (β := ℕ × ℕ))
    have hW := primrec_WStageBool.comp
      (((Primrec.succ.comp hk).pair (Primrec.snd.comp hp)).pair
        (Primrec.snd.comp (Primrec.fst.comp hp)))
    have hCond : PrimrecPred fun r : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        WStageBool (r.2.1 + 1) r.1.2 r.1.1.2 = true :=
      ⟨inferInstance, hW.of_eq fun _ => by simp⟩
    have hBit : Primrec fun r : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        if WStageBool (r.2.1 + 1) r.1.2 r.1.1.2 then 1 else 0 :=
      (Primrec.ite hCond (Primrec.const 1) (Primrec.const 0)).of_eq fun r => by
        cases WStageBool (r.2.1 + 1) r.1.2 r.1.1.2 <;> simp
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hacc) hBit).to₂
  have hRec := Primrec.nat_rec' (Primrec.fst.comp Primrec.fst) hBase hStep
  refine hRec.of_eq fun p => ?_
  rcases p with ⟨⟨e, x⟩, s⟩
  induction e with
  | zero => rfl
  | succ k ih => simpa [eState] using ih

/-- Applies a chronological (newest-first) list of marker shifts `(e, d)` to position `n`. -/
def applyShifts (shifts : List (ℕ × ℕ)) (n : ℕ) : ℕ :=
  shifts.foldl (fun k p => if k < p.1 then k else k + p.2) n

/-- `applyShifts` on an empty shift list is the identity. -/
@[simp]
theorem applyShifts_nil (n : ℕ) : applyShifts [] n = n := rfl

/-- `applyShifts` prepends a single shift by pre-composing `(if n < e then n else n + d)`. -/
@[simp]
theorem applyShifts_cons (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (n : ℕ) :
    applyShifts (p :: rest) n = applyShifts rest (if n < p.1 then n else n + p.2) := rfl

/-- `applyShifts` is primitive recursive. -/
theorem primrec_applyShifts : Primrec fun q : List (ℕ × ℕ) × ℕ => applyShifts q.1 q.2 := by
  unfold applyShifts
  have hStep : Primrec₂ fun (_ : List (ℕ × ℕ) × ℕ) (r : ℕ × (ℕ × ℕ)) =>
      if r.1 < r.2.1 then r.1 else r.1 + r.2.2 := by
    have hk := Primrec.fst.comp (Primrec.snd (α := List (ℕ × ℕ) × ℕ) (β := ℕ × (ℕ × ℕ)))
    have hp := Primrec.snd.comp (Primrec.snd (α := List (ℕ × ℕ) × ℕ) (β := ℕ × (ℕ × ℕ)))
    have hCond := PrimrecRel.comp Primrec.nat_lt hk (Primrec.fst.comp hp)
    exact (Primrec.ite hCond hk (Primrec.nat_add.comp hk (Primrec.snd.comp hp))).to₂
  exact Primrec.list_foldl Primrec.fst Primrec.snd hStep

/-- Every shift list defines a strictly increasing map `ℕ → ℕ`. -/
theorem applyShifts_strictMono (shifts : List (ℕ × ℕ)) : StrictMono (applyShifts shifts) := by
  induction shifts with
  | nil => exact strictMono_id
  | cons p rest ih =>
    intro a b hab
    simp only [applyShifts_cons]
    refine ih ?_
    split_ifs <;> omega

/-- Marker positions always satisfy `n ≤ applyShifts shifts n`. -/
theorem le_applyShifts (shifts : List (ℕ × ℕ)) (n : ℕ) : n ≤ applyShifts shifts n :=
  (applyShifts_strictMono shifts).id_le n

/-- Searches for the least `j` with `e < j ≤ s` strictly improving the `e`-state of marker `e`. -/
def findBetterJ (shifts : List (ℕ × ℕ)) (s e : ℕ) : Option ℕ :=
  (List.range (s + 1)).foldr
    (fun j acc =>
      if e < j ∧ eState e (applyShifts shifts e) s < eState e (applyShifts shifts j) s then
        some j
      else acc)
    none

/-- Exact specification of `findBetterJ`. -/
theorem findBetterJ_spec (shifts : List (ℕ × ℕ)) (s e : ℕ) :
    (∀ j, findBetterJ shifts s e = some j →
      e < j ∧ j ≤ s ∧ eState e (applyShifts shifts e) s < eState e (applyShifts shifts j) s) ∧
    (findBetterJ shifts s e = none →
      ∀ j, e < j → j ≤ s →
        eState e (applyShifts shifts j) s ≤ eState e (applyShifts shifts e) s) := by
  let P : ℕ → Prop := fun j =>
    e < j ∧ eState e (applyShifts shifts e) s < eState e (applyShifts shifts j) s
  have hFold : ∀ n : ℕ,
      (∀ j, (List.range n).foldr (fun j acc => if P j then some j else acc) none = some j →
        j < n ∧ P j) ∧
      ((List.range n).foldr (fun j acc => if P j then some j else acc) none = none →
        ∀ j < n, ¬ P j) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      by_cases hk : P k
      · simp only [hk, ↓reduceIte]
        have hGen : ∀ (l : List ℕ) (d : ℕ),
            (l.foldr (fun j acc => if P j then some j else acc) (some d) =
              match l.foldr (fun j acc => if P j then some j else acc) none with
              | some j => some j
              | none => some d) := by
          intro l d
          induction l with
          | nil => rfl
          | cons a tl ihl =>
            simp only [List.foldr_cons]
            by_cases ha : P a <;> simp [ha, ihl]
        rw [hGen]
        cases hPrev : (List.range k).foldr (fun j acc => if P j then some j else acc) none with
        | some j0 =>
          refine ⟨fun j hj => ?_, fun h => by cases h⟩
          simp only [Option.some.injEq] at hj; subst hj
          obtain ⟨h1, h2⟩ := ih.1 j0 hPrev
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        | none =>
          refine ⟨fun j hj => ?_, fun h => by cases h⟩
          simp only [Option.some.injEq] at hj; subst hj
          exact ⟨Nat.lt_succ_self k, hk⟩
      · simp only [hk, ↓reduceIte]
        refine ⟨fun j hj => ?_, fun hNone j hj => ?_⟩
        · obtain ⟨h1, h2⟩ := ih.1 j hj
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact ih.2 hNone j hlt
          · exact hk
  obtain ⟨h1, h2⟩ := hFold (s + 1)
  refine ⟨fun j hj => ?_, fun hNone j hgt hle => ?_⟩
  · obtain ⟨hLt, hP⟩ := h1 j hj
    exact ⟨hP.1, Nat.lt_succ_iff.mp hLt, hP.2⟩
  · have hNot := h2 hNone j (Nat.lt_succ_of_le hle)
    simp only [P, not_and, not_lt] at hNot
    exact hNot hgt

/-- `findBetterJ` is primitive recursive. -/
theorem primrec_findBetterJ :
    Primrec fun q : (List (ℕ × ℕ) × ℕ) × ℕ => findBetterJ q.1.1 q.1.2 q.2 := by
  unfold findBetterJ
  have hStep : Primrec₂ fun (p : (List (ℕ × ℕ) × ℕ) × ℕ) (q : ℕ × Option ℕ) =>
      if p.2 < q.1 ∧ eState p.2 (applyShifts p.1.1 p.2) p.1.2 <
          eState p.2 (applyShifts p.1.1 q.1) p.1.2 then
        some q.1
      else q.2 := by
    have hSh := Primrec.fst.comp (Primrec.fst.comp
      (Primrec.fst (α := (List (ℕ × ℕ) × ℕ) × ℕ) (β := ℕ × Option ℕ)))
    have hS := Primrec.snd.comp (Primrec.fst.comp
      (Primrec.fst (α := (List (ℕ × ℕ) × ℕ) × ℕ) (β := ℕ × Option ℕ)))
    have hE := Primrec.snd.comp
      (Primrec.fst (α := (List (ℕ × ℕ) × ℕ) × ℕ) (β := ℕ × Option ℕ))
    have hJ := Primrec.fst.comp
      (Primrec.snd (α := (List (ℕ × ℕ) × ℕ) × ℕ) (β := ℕ × Option ℕ))
    have hAcc := Primrec.snd.comp
      (Primrec.snd (α := (List (ℕ × ℕ) × ℕ) × ℕ) (β := ℕ × Option ℕ))
    have hAe := primrec_applyShifts.comp (hSh.pair hE)
    have hAj := primrec_applyShifts.comp (hSh.pair hJ)
    have hSe := primrec_eState.comp ((hE.pair hAe).pair hS)
    have hSj := primrec_eState.comp ((hE.pair hAj).pair hS)
    have hC1 := (PrimrecRel.comp Primrec.nat_lt hE hJ).decide
    have hC2 := (PrimrecRel.comp Primrec.nat_lt hSe hSj).decide
    have hCond : PrimrecPred fun r : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × Option ℕ) =>
        r.1.2 < r.2.1 ∧
        eState r.1.2 (applyShifts r.1.1.1 r.1.2) r.1.1.2 <
          eState r.1.2 (applyShifts r.1.1.1 r.2.1) r.1.1.2 :=
      ⟨inferInstance, (Primrec.and.comp hC1 hC2).of_eq fun _ => by simp⟩
    exact (Primrec.ite hCond (Primrec.option_some.comp hJ) hAcc).to₂
  exact Primrec.list_foldr
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.const (none : Option ℕ)) hStep

/-- Picks the least marker `e < s` that can improve its `e`-state at stage `s`, returning
`some (e, j - e)`. -/
def maxShiftPick (shifts : List (ℕ × ℕ)) (s : ℕ) : Option (ℕ × ℕ) :=
  (List.range s).foldr
    (fun e acc =>
      match findBetterJ shifts s e with
      | some j => some (e, j - e)
      | none => acc)
    none

/-- Exact specification of `maxShiftPick`. -/
theorem maxShiftPick_spec (shifts : List (ℕ × ℕ)) (s : ℕ) :
    (∀ e d, maxShiftPick shifts s = some (e, d) →
      e < s ∧ 0 < d ∧ e + d ≤ s ∧
      eState e (applyShifts shifts e) s < eState e (applyShifts shifts (e + d)) s) ∧
    (maxShiftPick shifts s = none →
      ∀ e < s, ∀ j, e < j → j ≤ s →
        eState e (applyShifts shifts j) s ≤ eState e (applyShifts shifts e) s) := by
  have hFold : ∀ n : ℕ,
      (∀ e d, (List.range n).foldr
          (fun e acc => match findBetterJ shifts s e with | some j => some (e, j - e) | none => acc)
          none = some (e, d) →
        e < n ∧ ∃ j, findBetterJ shifts s e = some j ∧ d = j - e) ∧
      ((List.range n).foldr
          (fun e acc => match findBetterJ shifts s e with | some j => some (e, j - e) | none => acc)
          none = none →
        ∀ e < n, findBetterJ shifts s e = none) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      cases hk : findBetterJ shifts s k with
      | none =>
        refine ⟨fun e d hEq => ?_, fun hNone e he => ?_⟩
        · obtain ⟨h1, h2⟩ := ih.1 e d hEq
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
          · exact ih.2 hNone e hlt
          · exact hk
      | some jk =>
        have hGen : ∀ (l : List ℕ) (p : ℕ × ℕ),
            (l.foldr
              (fun e acc => match findBetterJ shifts s e with | some j => some (e, j - e) | none => acc)
              (some p) =
            match l.foldr
              (fun e acc => match findBetterJ shifts s e with | some j => some (e, j - e) | none => acc)
              none with
            | some q => some q
            | none => some p) := by
          intro l p
          induction l with
          | nil => rfl
          | cons a tl ihl =>
            simp only [List.foldr_cons]
            cases findBetterJ shifts s a <;> simp [ihl]
        rw [hGen]
        cases hPrev : (List.range k).foldr
            (fun e acc => match findBetterJ shifts s e with | some j => some (e, j - e) | none => acc)
            none with
        | some q =>
          refine ⟨fun e d hEq => ?_, fun h => by cases h⟩
          simp only [Option.some.injEq] at hEq
          rcases q with ⟨qe, qd⟩
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          obtain ⟨h1, h2⟩ := ih.1 qe qd hPrev
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        | none =>
          refine ⟨fun e d hEq => ?_, fun h => by cases h⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact ⟨Nat.lt_succ_self k, jk, hk, rfl⟩
  obtain ⟨h1, h2⟩ := hFold s
  refine ⟨fun e d hEq => ?_, fun hNone e he j hgt hle => ?_⟩
  · obtain ⟨hLt, j, hj, rfl⟩ := h1 e d hEq
    obtain ⟨hjGt, hjLe, hjState⟩ := (findBetterJ_spec shifts s e).1 j hj
    have hAdd : e + (j - e) = j := Nat.add_sub_of_le (Nat.le_of_lt hjGt)
    refine ⟨hLt, by omega, by omega, ?_⟩
    rw [hAdd]
    exact hjState
  · exact (findBetterJ_spec shifts s e).2 (h2 hNone e he) j hgt hle

/-- `maxShiftPick` is primitive recursive. -/
theorem primrec_maxShiftPick :
    Primrec fun q : List (ℕ × ℕ) × ℕ => maxShiftPick q.1 q.2 := by
  unfold maxShiftPick
  have hStep : Primrec₂ fun (p : List (ℕ × ℕ) × ℕ) (q : ℕ × Option (ℕ × ℕ)) =>
      match findBetterJ p.1 p.2 q.1 with
      | some j => some (q.1, j - q.1)
      | none => q.2 := by
    have hQ := Primrec.fst (α := List (ℕ × ℕ) × ℕ) (β := ℕ × Option (ℕ × ℕ))
    have hE := Primrec.fst.comp (Primrec.snd (α := List (ℕ × ℕ) × ℕ) (β := ℕ × Option (ℕ × ℕ)))
    have hAcc := Primrec.snd.comp (Primrec.snd (α := List (ℕ × ℕ) × ℕ) (β := ℕ × Option (ℕ × ℕ)))
    have hOpt := primrec_findBetterJ.comp (hQ.pair hE)
    have hSome : Primrec₂ fun (r : (List (ℕ × ℕ) × ℕ) × (ℕ × Option (ℕ × ℕ))) (j : ℕ) =>
        some (r.2.1, j - r.2.1) :=
      (Primrec.option_some.comp
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.nat_sub.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))).to₂
    have hBody : Primrec fun r : (List (ℕ × ℕ) × ℕ) × (ℕ × Option (ℕ × ℕ)) =>
        match findBetterJ r.1.1 r.1.2 r.2.1 with
        | some j => some (r.2.1, j - r.2.1)
        | none => r.2.2 :=
      (Primrec.option_casesOn hOpt hAcc hSome).of_eq fun r => by
        cases findBetterJ r.1.1 r.1.2 r.2.1 <;> rfl
    exact hBody.to₂
  exact Primrec.list_foldr (Primrec.list_range.comp Primrec.snd)
    (Primrec.const (none : Option (ℕ × ℕ))) hStep

/-- Chronological shift history `maximalShifts s` of Friedberg's Theorem II construction. -/
def maximalShifts : ℕ → List (ℕ × ℕ)
  | 0 => []
  | s + 1 =>
      match maxShiftPick (maximalShifts s) s with
      | none => maximalShifts s
      | some p => p :: maximalShifts s

/-- `maximalShifts` is primitive recursive in the stage `s`. -/
theorem primrec_maximalShifts : Primrec maximalShifts := by
  have hStep : Primrec₂ fun (s : ℕ) (sh : List (ℕ × ℕ)) =>
      match maxShiftPick sh s with
      | none => sh
      | some p => p :: sh := by
    have hO := primrec_maxShiftPick.comp (Primrec.snd.pair Primrec.fst)
    have hSome : Primrec₂ fun (q : ℕ × List (ℕ × ℕ)) (p : ℕ × ℕ) => p :: q.2 :=
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
    have hBody : Primrec fun q : ℕ × List (ℕ × ℕ) =>
        match maxShiftPick q.2 q.1 with
        | none => q.2
        | some p => p :: q.2 :=
      (Primrec.option_casesOn hO Primrec.snd hSome).of_eq fun q => by
        cases maxShiftPick q.2 q.1 <;> simp
    exact hBody.to₂
  have hRec := Primrec.nat_rec₁ ([] : List (ℕ × ℕ)) hStep
  refine hRec.of_eq fun s => ?_
  induction s with
  | zero => rfl
  | succ s ih => simp [maximalShifts, ih]

/-- Position of the `n`-th movable marker at stage `s`. -/
def markerPos (s n : ℕ) : ℕ :=
  applyShifts (maximalShifts s) n

/-- `markerPos` is primitive recursive. -/
theorem primrec_markerPos : Primrec fun p : ℕ × ℕ => markerPos p.1 p.2 :=
  primrec_applyShifts.comp ((primrec_maximalShifts.comp Primrec.fst).pair Primrec.snd)

/-- Marker positions are strictly increasing in `n` at every stage `s`. -/
theorem markerPos_strictMono (s : ℕ) : StrictMono (markerPos s) :=
  applyShifts_strictMono (maximalShifts s)

/-- `n ≤ markerPos s n` for all `s, n`. -/
theorem le_markerPos (s n : ℕ) : n ≤ markerPos s n :=
  le_applyShifts (maximalShifts s) n

/-- The range of `markerPos` shrinks monotonically with stage `s`. -/
theorem markerPos_range_antitone {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    Set.range (markerPos s₂) ⊆ Set.range (markerPos s₁) := by
  induction s₂, hs using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k _ ih =>
    refine Set.Subset.trans ?_ ih
    rintro x ⟨n, rfl⟩
    simp only [markerPos, maximalShifts]
    cases h : maxShiftPick (maximalShifts k) k with
    | none => exact ⟨n, rfl⟩
    | some p => exact ⟨if n < p.1 then n else n + p.2, rfl⟩

/-- Friedberg's constructive maximal RE set `M`: elements eventually dropped from the
movable-marker list. -/
def friedbergMaximalSet : Set ℕ :=
  { x : ℕ | ∃ s : ℕ, ∀ n ≤ x, markerPos s n ≠ x }

/-- `friedbergMaximalSet` is recursively enumerable. -/
theorem friedbergMaximalSet_isRE : IsRE friedbergMaximalSet := by
  let pred : ℕ → ℕ → Bool := fun x s =>
    (List.range (x + 1)).foldl (fun acc n => acc && decide (markerPos s n ≠ x)) true
  have hPredPrim : Primrec fun p : ℕ × ℕ => pred p.1 p.2 := by
    have hStep : Primrec₂ fun (p : ℕ × ℕ) (q : Bool × ℕ) =>
        q.1 && decide (markerPos p.2 q.2 ≠ p.1) := by
      have hX := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := Bool × ℕ))
      have hS := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := Bool × ℕ))
      have hAcc := Primrec.fst.comp (Primrec.snd (α := ℕ × ℕ) (β := Bool × ℕ))
      have hN := Primrec.snd.comp (Primrec.snd (α := ℕ × ℕ) (β := Bool × ℕ))
      have hNe : Primrec fun q : (ℕ × ℕ) × (Bool × ℕ) => decide (markerPos q.1.2 q.2.2 ≠ q.1.1) :=
        (Primrec.not.comp
          (Primrec.eq.comp (primrec_markerPos.comp (hS.pair hN)) hX).decide).of_eq fun _ => by simp
      exact (Primrec.and.comp hAcc hNe).to₂
    exact Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
      (Primrec.const true) hStep
  have hPredSpec : ∀ x s, pred x s = true ↔ ∀ n ≤ x, markerPos s n ≠ x := by
    intro x s
    have hGen : ∀ (l : List ℕ) (b : Bool),
        l.foldl (fun acc n => acc && decide (markerPos s n ≠ x)) b = true ↔
          b = true ∧ ∀ n ∈ l, markerPos s n ≠ x := by
      intro l
      induction l with
      | nil => intro b; simp
      | cons a tl ih =>
        intro b
        simp only [List.foldl_cons, ih, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
          forall_eq_or_imp, and_assoc]
    exact (hGen (List.range (x + 1)) true).trans (by simp [List.mem_range])
  have hEq : friedbergMaximalSet = { x : ℕ | ∃ s : ℕ, pred x s = true } := by
    ext x
    simp [friedbergMaximalSet, hPredSpec]
  rw [hEq]
  exact isRE_of_exists_computable_bool hPredPrim.to_comp

/-- For every `e`, eventually no shift of index `≤ e` ever occurs again. -/
theorem maximalShifts_no_shift_le (e : ℕ) :
    ∃ s₀, ∀ s ≥ s₀, ∀ e' d, maxShiftPick (maximalShifts s) s = some (e', d) → e < e' := by
  induction e with
  | zero =>
    let g : ℕ → ℕ := fun s => eState 0 (markerPos s 0) s
    have hMono : Monotone g := by
      refine monotone_nat_of_le_succ fun s => ?_
      simp only [g, markerPos, maximalShifts]
      cases h : maxShiftPick (maximalShifts s) s with
      | none => exact eState_mono_stage 0 _ (Nat.le_succ s)
      | some p =>
        rcases p with ⟨e', d⟩
        by_cases he' : 0 < e'
        · simp only [applyShifts_cons, he', ↓reduceIte]
          exact eState_mono_stage 0 _ (Nat.le_succ s)
        · have he0 : e' = 0 := by omega
          subst he0
          have hLt := ((maxShiftPick_spec (maximalShifts s) s).1 0 d h).2.2.2
          simp only [applyShifts_cons, lt_self_iff_false, ↓reduceIte, zero_add] at hLt ⊢
          exact le_trans (Nat.le_of_lt hLt) (eState_mono_stage 0 _ (Nat.le_succ s))
    obtain ⟨s₀, hs₀⟩ := monotone_bounded_stabilizes hMono (fun s => eState_lt_pow 0 _ s)
    refine ⟨s₀, fun s hs e' d hPick => ?_⟩
    by_contra hLe
    have he0 : e' = 0 := by omega
    subst he0
    have hLt := ((maxShiftPick_spec (maximalShifts s) s).1 0 d hPick).2.2.2
    have hNext : g (s + 1) > g s := by
      simp only [g, markerPos, maximalShifts, hPick, applyShifts_cons, lt_self_iff_false,
        ↓reduceIte, zero_add] at hLt ⊢
      exact lt_of_lt_of_le hLt (eState_mono_stage 0 _ (Nat.le_succ s))
    have hEq1 := hs₀ s hs
    have hEq2 := hs₀ (s + 1) (Nat.le_succ_of_le hs)
    omega
  | succ e ih =>
    obtain ⟨s₀, hs₀⟩ := ih
    let g : ℕ → ℕ := fun k => eState (e + 1) (markerPos (s₀ + k) (e + 1)) (s₀ + k)
    have hMono : Monotone g := by
      refine monotone_nat_of_le_succ fun k => ?_
      have hGe : s₀ + k ≥ s₀ := Nat.le_add_right s₀ k
      simp only [g, markerPos, maximalShifts]
      cases h : maxShiftPick (maximalShifts (s₀ + k)) (s₀ + k) with
      | none => exact eState_mono_stage (e + 1) _ (Nat.le_succ _)
      | some p =>
        rcases p with ⟨e', d⟩
        have he'Gt : e < e' := hs₀ (s₀ + k) hGe e' d h
        by_cases hGt : e + 1 < e'
        · simp only [applyShifts_cons, hGt, ↓reduceIte]
          exact eState_mono_stage (e + 1) _ (Nat.le_succ _)
        · have he'Eq : e' = e + 1 := by omega
          subst he'Eq
          have hLt := ((maxShiftPick_spec (maximalShifts (s₀ + k)) (s₀ + k)).1 (e + 1) d h).2.2.2
          simp only [applyShifts_cons, lt_self_iff_false, ↓reduceIte]
          exact le_trans (Nat.le_of_lt hLt) (eState_mono_stage (e + 1) _ (Nat.le_succ _))
    obtain ⟨k₀, hk₀⟩ := monotone_bounded_stabilizes hMono (fun k => eState_lt_pow (e + 1) _ _)
    refine ⟨s₀ + k₀, fun s hs e' d hPick => ?_⟩
    have he'Gt : e < e' := hs₀ s (by omega) e' d hPick
    by_contra hLe
    have he'Eq : e' = e + 1 := by omega
    subst he'Eq
    let k := s - s₀
    have hsEq : s₀ + k = s := by omega
    have hkGe : k ≥ k₀ := by omega
    have hLt := ((maxShiftPick_spec (maximalShifts s) s).1 (e + 1) d hPick).2.2.2
    have hGk : g k = eState (e + 1) (markerPos s (e + 1)) s := by
      simp [g, hsEq]
    have hGk1 : g (k + 1) = eState (e + 1) (applyShifts (maximalShifts s) (e + 1 + d)) (s + 1) := by
      have hs1 : s₀ + (k + 1) = s + 1 := by omega
      simp [g, hs1, hsEq, markerPos, maximalShifts, hPick]
    have hStrict : g k < g (k + 1) := by
      rw [hGk, hGk1]
      exact lt_of_lt_of_le hLt (eState_mono_stage (e + 1) _ (Nat.le_succ s))
    have hEq1 := hk₀ k hkGe
    have hEq2 := hk₀ (k + 1) (Nat.le_succ_of_le hkGe)
    omega

/-- Every marker `e` eventually reaches a permanent resting position. -/
theorem markerPos_stabilizes (e : ℕ) :
    ∃ s₀, ∀ s ≥ s₀, markerPos s e = markerPos s₀ e := by
  obtain ⟨s₀, hs₀⟩ := maximalShifts_no_shift_le e
  refine ⟨s₀, fun s hs => ?_⟩
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    simp only [markerPos, maximalShifts]
    cases h : maxShiftPick (maximalShifts k) k with
    | none => rfl
    | some p =>
      rcases p with ⟨e', d⟩
      have hGt : e < e' := hs₀ k hk e' d h
      simp [applyShifts_cons, hGt]

/-- The final permanent position `a_e^*` of marker `e`. -/
noncomputable def limitMarker (e : ℕ) : ℕ :=
  markerPos (Classical.choose (markerPos_stabilizes e)) e

/-- After its stabilization stage, `markerPos s e = limitMarker e`. -/
theorem markerPos_eq_limitMarker (e : ℕ) :
    ∃ s₀, ∀ s ≥ s₀, markerPos s e = limitMarker e :=
  ⟨Classical.choose (markerPos_stabilizes e), Classical.choose_spec (markerPos_stabilizes e)⟩

/-- `limitMarker` is strictly increasing. -/
theorem limitMarker_strictMono : StrictMono limitMarker := by
  intro a b hab
  obtain ⟨sa, hsa⟩ := markerPos_eq_limitMarker a
  obtain ⟨sb, hsb⟩ := markerPos_eq_limitMarker b
  let s := max sa sb
  rw [← hsa s (le_max_left _ _), ← hsb s (le_max_right _ _)]
  exact markerPos_strictMono s hab

/-- `Set.range limitMarker` equals `friedbergMaximalSetᶜ`. -/
theorem range_limitMarker_eq_compl : Set.range limitMarker = friedbergMaximalSetᶜ := by
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    simp only [Set.mem_compl_iff, friedbergMaximalSet, Set.mem_ofPred_eq, not_exists, not_forall,
      Classical.not_not]
    intro s
    obtain ⟨s₀, hs₀⟩ := markerPos_eq_limitMarker e
    let s' := max s s₀
    have hInS' : limitMarker e ∈ Set.range (markerPos s') :=
      ⟨e, hs₀ s' (le_max_right _ _)⟩
    obtain ⟨n, hn⟩ := markerPos_range_antitone (le_max_left s s₀) hInS'
    exact ⟨n, hn ▸ le_markerPos s n, hn⟩
  · intro hxCompl
    simp only [Set.mem_compl_iff, friedbergMaximalSet, Set.mem_ofPred_eq, not_exists, not_forall,
      Classical.not_not] at hxCompl
    classical
    let stabFn : ℕ → ℕ := fun n => Classical.choose (markerPos_stabilizes n)
    let sAll : ℕ := (Finset.range (x + 1)).sup stabFn
    obtain ⟨n, hnLe, hnEq⟩ := hxCompl sAll
    refine ⟨n, ?_⟩
    have hsLe : stabFn n ≤ sAll :=
      Finset.le_sup (f := stabFn) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnLe))
    rw [← hnEq]
    exact (Classical.choose_spec (markerPos_stabilizes n) sAll hsLe).symm

/-- The complement of `friedbergMaximalSet` is infinite. -/
theorem friedbergMaximalSet_compl_infinite : friedbergMaximalSetᶜ.Infinite := by
  rw [← range_limitMarker_eq_compl]
  exact Set.infinite_range_of_injective limitMarker_strictMono.injective

/-- For fixed `e, x`, the `e`-state `eState e x s` eventually stabilizes to its final value. -/
theorem eState_stabilizes (e x : ℕ) :
    ∃ s₀, ∀ s ≥ s₀, eState e x s = eState e x s₀ :=
  monotone_bounded_stabilizes (fun _ _ h => eState_mono_stage e x h) (eState_lt_pow e x)

/-- The final (limit) `e`-state of `x`. -/
noncomputable def finalEState (e x : ℕ) : ℕ :=
  eState e x (Classical.choose (eState_stabilizes e x))

/-- `eState e x s ≤ finalEState e x` at every stage `s`. -/
theorem eState_le_finalEState (e x s : ℕ) : eState e x s ≤ finalEState e x := by
  let s₀ := Classical.choose (eState_stabilizes e x)
  have hStab := Classical.choose_spec (eState_stabilizes e x)
  have h1 := eState_mono_stage e x (le_max_left s s₀)
  have h2 : eState e x (max s s₀) = finalEState e x := hStab (max s s₀) (le_max_right s s₀)
  rw [← h2]
  exact h1

/-- `finalEState e x < 2 ^ (e + 1)`. -/
theorem finalEState_lt_pow (e x : ℕ) : finalEState e x < 2 ^ (e + 1) :=
  eState_lt_pow e x _

/-- If two elements have the same final `e`-state, they agree on membership in `W i` for all `i ≤ e`. -/
theorem finalEState_eq_imp_mem_W_iff {e x y : ℕ}
    (hEq : finalEState e x = finalEState e y) :
    ∀ i ≤ e, (x ∈ W i ↔ y ∈ W i) := by
  intro i hi
  let sx := Classical.choose (eState_stabilizes e x)
  let sy := Classical.choose (eState_stabilizes e y)
  have hSpecX := Classical.choose_spec (eState_stabilizes e x)
  have hSpecY := Classical.choose_spec (eState_stabilizes e y)
  have hMemStab : ∀ z, (∀ s ≥ max sx sy, eState e z s = finalEState e z) →
      (z ∈ W i ↔ WStageBool i (max sx sy) z = true) := by
    intro z hz
    constructor
    · intro hzW
      obtain ⟨s, hs⟩ := (mem_W_iff_exists_WStage i z).mp hzW
      let s' := max s (max sx sy)
      have hEqS : eState e z s' = eState e z (max sx sy) := by
        rw [hz s' (le_max_right _ _), hz (max sx sy) le_rfl]
      have hBool := eState_eq_imp_WStageBool_eq_gen hEqS i hi
      exact hBool ▸ WStageBool_mono (le_max_left _ _) hs
    · intro hB; exact WStage_subset_W i _ hB
  have hXStab : ∀ s ≥ max sx sy, eState e x s = finalEState e x :=
    fun s hs => hSpecX s (le_trans (le_max_left _ _) hs)
  have hYStab : ∀ s ≥ max sx sy, eState e y s = finalEState e y :=
    fun s hs => hSpecY s (le_trans (le_max_right _ _) hs)
  rw [hMemStab x hXStab, hMemStab y hYStab]
  have hEqAt : eState e x (max sx sy) = eState e y (max sx sy) := by
    rw [hXStab (max sx sy) le_rfl, hYStab (max sx sy) le_rfl, hEq]
  rw [eState_eq_imp_WStageBool_eq hEqAt i hi]

/-- **Friedberg's Ultimate Constant `e`-State Lemma:** for every `e`, there exists `N` and `β`
such that all limit markers `limitMarker n` with `n ≥ N` have the exact same final `e`-state `β`. -/
theorem friedbergMaximalSet_eState_eventually_const (e : ℕ) :
    ∃ N β : ℕ, ∀ n ≥ N, finalEState e (limitMarker n) = β := by
  classical
  -- Consider the finite set of `e`-states attained infinitely often on `{ n ≥ e }`.
  let infVals : Finset ℕ :=
    (Finset.range (2 ^ (e + 1))).filter (fun v =>
      { n : ℕ | e ≤ n ∧ finalEState e (limitMarker n) = v }.Infinite)
  have hNonempty : infVals.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hEachFin : ∀ v < 2 ^ (e + 1),
        { n : ℕ | e ≤ n ∧ finalEState e (limitMarker n) = v }.Finite := by
      intro v hv
      by_contra hInf
      have hMem : v ∈ infVals :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hInf⟩
      rw [hEmpty] at hMem
      exact Finset.notMem_empty v hMem
    have hUnionFin : (⋃ v ∈ (Finset.range (2 ^ (e + 1)) : Set ℕ),
        { n : ℕ | e ≤ n ∧ finalEState e (limitMarker n) = v }).Finite :=
      Set.Finite.biUnion (Finset.range (2 ^ (e + 1))).finite_toSet fun v hv =>
        hEachFin v (Finset.mem_range.mp hv)
    have hSub : { n : ℕ | e ≤ n } ⊆ ⋃ v ∈ (Finset.range (2 ^ (e + 1)) : Set ℕ),
        { n : ℕ | e ≤ n ∧ finalEState e (limitMarker n) = v } := by
      intro n hn
      exact Set.mem_biUnion (Finset.mem_range.mpr (finalEState_lt_pow e (limitMarker n)))
        ⟨hn, rfl⟩
    have hTailInf : { n : ℕ | e ≤ n }.Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k => e + k)
        (fun a b h => by dsimp only at h; omega) (fun k => Nat.le_add_right e k)
    exact hTailInf (hUnionFin.subset hSub)
  let β : ℕ := infVals.max' hNonempty
  have hBetaMem : β ∈ infVals := Finset.max'_mem infVals hNonempty
  have hBetaInf : { n : ℕ | e ≤ n ∧ finalEState e (limitMarker n) = β }.Infinite :=
    (Finset.mem_filter.mp hBetaMem).2
  -- All values `v > β` are attained only finitely often on `{ n ≥ e }`.
  have hAboveFin : { n : ℕ | e ≤ n ∧ β < finalEState e (limitMarker n) }.Finite := by
    have hSub : { n : ℕ | e ≤ n ∧ β < finalEState e (limitMarker n) } ⊆
        ⋃ v ∈ (((Finset.range (2 ^ (e + 1))).filter (fun v => β < v)) : Set ℕ),
          { n : ℕ | e ≤ n ∧ finalEState e (limitMarker n) = v } := by
      intro n ⟨hn, hgt⟩
      exact Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (finalEState_lt_pow e (limitMarker n)), hgt⟩)
        ⟨hn, rfl⟩
    refine Set.Finite.subset ?_ hSub
    refine Set.Finite.biUnion
      ((Finset.range (2 ^ (e + 1))).filter (fun v => β < v)).finite_toSet fun v hv => ?_
    by_contra hInf
    have hvMem : v ∈ infVals :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hInf⟩
    have hLe : v ≤ β := Finset.le_max' infVals v hvMem
    have hGt : β < v := (Finset.mem_filter.mp hv).2
    omega
  -- Pick `N ≥ e` strictly above every element of the finite set `hAboveFin`.
  let N : ℕ := max e (hAboveFin.toFinset.sup id + 1)
  refine ⟨N, β, fun n hn => ?_⟩
  have hnGeE : e ≤ n := le_trans (le_max_left _ _) hn
  have hLeBeta : finalEState e (limitMarker n) ≤ β := by
    by_contra hGt
    have hMem : n ∈ hAboveFin.toFinset :=
      hAboveFin.mem_toFinset.mpr ⟨hnGeE, Nat.lt_of_not_ge hGt⟩
    have hLeSup : n ≤ hAboveFin.toFinset.sup id := Finset.le_sup (f := id) hMem
    have hGtSup : hAboveFin.toFinset.sup id < n := lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (le_max_right _ _) hn)
    omega
  by_contra hNe
  have hLtBeta : finalEState e (limitMarker n) < β := lt_of_le_of_ne hLeBeta hNe
  -- Since `β` is attained infinitely often, pick `m > n` with `finalEState e (limitMarker m) = β`.
  have hTailBeta : ({ m : ℕ | e ≤ m ∧ finalEState e (limitMarker m) = β } \
      (Finset.range (n + 1) : Set ℕ)).Infinite :=
    hBetaInf.sdiff (Finset.range (n + 1)).finite_toSet
  obtain ⟨m, ⟨_, hmBeta⟩, hmNotLt⟩ := hTailBeta.nonempty
  have hmGtN : n < m := by
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hmNotLt
    omega
  -- Pick stage `s` past `m`, past stabilization of all markers `≤ m`, and past `eState e (limitMarker m)`.
  obtain ⟨sNoShift, hsNoShift⟩ := maximalShifts_no_shift_le m
  obtain ⟨sn, hsn⟩ := markerPos_eq_limitMarker n
  obtain ⟨sm, hsm⟩ := markerPos_eq_limitMarker m
  let sEm := Classical.choose (eState_stabilizes e (limitMarker m))
  have hEmSpec := Classical.choose_spec (eState_stabilizes e (limitMarker m))
  let s : ℕ := max (max (m + 1) sNoShift) (max (max sn sm) sEm)
  have hsGtM : m < s := lt_of_lt_of_le (Nat.lt_succ_self m)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hPosN : markerPos s n = limitMarker n :=
    hsn s (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hPosM : markerPos s m = limitMarker m :=
    hsm s (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hStateM : eState e (markerPos s m) s = β := by
    rw [hPosM, ← hmBeta]
    exact hEmSpec s (le_trans (le_max_right _ _) (le_max_right _ _))
  have hStateN : eState e (markerPos s n) s < eState e (markerPos s m) s := by
    rw [hPosN, hStateM]
    exact lt_of_le_of_lt (eState_le_finalEState e (limitMarker n) s) hLtBeta
  have hStateN_at_n : eState n (markerPos s n) s < eState n (markerPos s m) s :=
    eState_prefix_lt hnGeE hStateN
  -- Therefore `maxShiftPick (maximalShifts s) s` cannot be `none`, and must move some `e' ≤ n < m`!
  cases hPick : maxShiftPick (maximalShifts s) s with
  | none =>
    have hLe := (maxShiftPick_spec (maximalShifts s) s).2 hPick n (lt_trans hmGtN hsGtM) m
      hmGtN (Nat.le_of_lt hsGtM)
    exact absurd hStateN_at_n (Nat.not_lt.mpr hLe)
  | some p =>
    rcases p with ⟨e', d⟩
    have hGtM : m < e' := hsNoShift s (le_trans (le_max_right _ _) (le_max_left _ _)) e' d hPick
    -- Wait: `maxShiftPick` picks the LEAST `e' < s` with `findBetterJ ≠ none`!
    -- Since `e' > m > n`, we must have `findBetterJ (maximalShifts s) s n = none`, contradicting `hStateN_at_n`!
    -- Let's prove `findBetterJ` is non-none for `n`, which forces `maxShiftPick` to return `e' ≤ n`!
    have hPickLe : ∀ (k : ℕ), n < k →
        (List.range k).foldr
          (fun i acc => match findBetterJ (maximalShifts s) s i with
            | some j => some (i, j - i) | none => acc) none = some (e', d) →
        findBetterJ (maximalShifts s) s n ≠ none → e' ≤ n := by
      intro k
      induction k with
      | zero => omega
      | succ r ihr =>
        intro hnLt hFold hNonNone
        rw [List.range_succ, List.foldr_append] at hFold
        simp only [List.foldr_cons, List.foldr_nil] at hFold
        have hGen : ∀ (l : List ℕ) (init : Option (ℕ × ℕ)),
            (l.foldr
              (fun i acc => match findBetterJ (maximalShifts s) s i with
                | some j => some (i, j - i) | none => acc) init =
            match l.foldr
              (fun i acc => match findBetterJ (maximalShifts s) s i with
                | some j => some (i, j - i) | none => acc) none with
            | some q => some q
            | none => init) := by
          intro l init
          induction l with
          | nil => rfl
          | cons a tl ihl =>
            simp only [List.foldr_cons]
            cases findBetterJ (maximalShifts s) s a <;> simp [ihl]
        rw [hGen] at hFold
        rcases Nat.lt_succ_iff_lt_or_eq.mp hnLt with hlt | rfl
        · cases hPrev : (List.range r).foldr
              (fun i acc => match findBetterJ (maximalShifts s) s i with
                | some j => some (i, j - i) | none => acc) none with
          | some q =>
            rw [hPrev] at hFold
            simp only [Option.some.injEq] at hFold; subst hFold
            exact ihr hlt hPrev hNonNone
          | none =>
            -- Impossible since `n < r` and `findBetterJ ... n ≠ none`!
            exfalso
            have hAllNone : ∀ l : List ℕ,
                l.foldr (fun i acc => match findBetterJ (maximalShifts s) s i with
                  | some j => some (i, j - i) | none => acc) none = none →
                ∀ i ∈ l, findBetterJ (maximalShifts s) s i = none := by
              intro l
              induction l with
              | nil => intro _ _ h; simp at h
              | cons a tl ihl =>
                simp only [List.foldr_cons]
                cases ha : findBetterJ (maximalShifts s) s a
                · intro hTl i hi
                  rcases List.mem_cons.mp hi with rfl | hmem
                  · exact ha
                  · exact ihl hTl i hmem
                · intro h; cases h
            exact hNonNone (hAllNone (List.range r) hPrev n (List.mem_range.mpr hlt))
        · cases hPrev : (List.range n).foldr
              (fun i acc => match findBetterJ (maximalShifts s) s i with
                | some j => some (i, j - i) | none => acc) none with
          | some q =>
            rw [hPrev] at hFold
            simp only [Option.some.injEq] at hFold
            rcases q with ⟨qe, qd⟩
            simp only [Prod.mk.injEq] at hFold
            obtain ⟨rfl, rfl⟩ := hFold
            have hInRange : ∀ l : List ℕ, ∀ p : ℕ × ℕ,
                l.foldr (fun i acc => match findBetterJ (maximalShifts s) s i with
                  | some j => some (i, j - i) | none => acc) none = some p → p.1 ∈ l := by
              intro l
              induction l with
              | nil => intro _ h; cases h
              | cons a tl ihl =>
                intro p hp
                simp only [List.foldr_cons] at hp
                cases ha : findBetterJ (maximalShifts s) s a
                · rw [ha] at hp; exact List.mem_cons_of_mem a (ihl p hp)
                · rw [ha] at hp; simp only [Option.some.injEq] at hp; subst hp
                  exact List.mem_cons_self
            exact Nat.le_of_lt (List.mem_range.mp (hInRange (List.range n) (qe, qd) hPrev))
          | none =>
            rw [hPrev] at hFold
            cases hnFB : findBetterJ (maximalShifts s) s n with
            | none => exact absurd hnFB hNonNone
            | some jn =>
              rw [hnFB] at hFold
              simp only [Option.some.injEq, Prod.mk.injEq] at hFold
              omega
    have hFBNonNone : findBetterJ (maximalShifts s) s n ≠ none := by
      intro hNone
      have hLe := (findBetterJ_spec (maximalShifts s) s n).2 hNone m hmGtN (Nat.le_of_lt hsGtM)
      exact absurd hStateN_at_n (Nat.not_lt.mpr hLe)
    have he'LeN : e' ≤ n := hPickLe s (lt_trans hmGtN hsGtM) hPick hFBNonNone
    omega

/-- A set `M : Set ℕ` is a **maximal RE set** if `M` is RE, `Mᶜ` is infinite, and every RE
set `R` intersects `Mᶜ` either finitely or co-finitely (making `M` a coatom of `ℰ / Fin`). -/
def IsMaximal (M : Set ℕ) : Prop :=
  IsRE M ∧ Mᶜ.Infinite ∧ ∀ R : Set ℕ, IsRE R → (R ∩ Mᶜ).Finite ∨ (Mᶜ \ R).Finite

/-- **Friedberg (1958) Theorem II (Existence of a Maximal RE Set):**
`friedbergMaximalSet` is a maximal RE set. -/
theorem friedberg58_theorem_ii_maximal : IsMaximal friedbergMaximalSet := by
  refine ⟨friedbergMaximalSet_isRE, friedbergMaximalSet_compl_infinite, ?_⟩
  rintro R ⟨e, rfl⟩
  obtain ⟨N, β, hConst⟩ := friedbergMaximalSet_eState_eventually_const e
  let pref : Set ℕ := limitMarker '' (Finset.range N : Set ℕ)
  have hPrefFin : pref.Finite := (Finset.range N).finite_toSet.image limitMarker
  by_cases hMem : limitMarker N ∈ W e
  · right
    refine hPrefFin.subset ?_
    rintro x ⟨hxCompl, hxNotW⟩
    rw [← range_limitMarker_eq_compl] at hxCompl
    obtain ⟨n, rfl⟩ := hxCompl
    by_cases hn : n < N
    · exact ⟨n, Finset.mem_range.mpr hn, rfl⟩
    · exfalso
      have hEq : finalEState e (limitMarker n) = finalEState e (limitMarker N) := by
        rw [hConst n (Nat.le_of_not_lt hn), hConst N le_rfl]
      exact hxNotW ((finalEState_eq_imp_mem_W_iff hEq e le_rfl).mpr hMem)
  · left
    refine hPrefFin.subset ?_
    rintro x ⟨hxW, hxCompl⟩
    rw [← range_limitMarker_eq_compl] at hxCompl
    obtain ⟨n, rfl⟩ := hxCompl
    by_cases hn : n < N
    · exact ⟨n, Finset.mem_range.mpr hn, rfl⟩
    · exfalso
      have hEq : finalEState e (limitMarker n) = finalEState e (limitMarker N) := by
        rw [hConst n (Nat.le_of_not_lt hn), hConst N le_rfl]
      exact hMem ((finalEState_eq_imp_mem_W_iff hEq e le_rfl).mp hxW)

/-! ## Section 4: Structural Hierarchy (`Maximal → Hypersimple → Simple`) -/

/-- Decodes a natural number `code` as the finite set of bit positions where `code` has bit `1`. -/
def decodeFinset (code : ℕ) : Finset ℕ :=
  (Finset.range code).filter (fun x => code.testBit x)

/-- Membership in `decodeFinset code` is equivalent to `code.testBit x = true`. -/
theorem mem_decodeFinset_iff (code x : ℕ) :
    x ∈ decodeFinset code ↔ code.testBit x = true := by
  simp only [decodeFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hBit
  have hGe : 2 ^ x ≤ code := Nat.ge_two_pow_of_testBit hBit
  exact lt_of_lt_of_le Nat.lt_two_pow_self hGe

/-- `n ↦ 2 ^ n` is primitive recursive. -/
theorem primrec_two_pow : Primrec fun n : ℕ => 2 ^ n := by
  have hStep : Primrec₂ fun (_ : ℕ) (acc : ℕ) => 2 * acc :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  exact (Primrec.nat_rec₁ 1 hStep).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simp [pow_succ', ih]

/-- `Nat.testBit` is primitive recursive via `(k / 2 ^ x) % 2 = 1`. -/
theorem primrec_testBit : Primrec fun p : ℕ × ℕ => p.1.testBit p.2 := by
  have hPow : Primrec fun p : ℕ × ℕ => 2 ^ p.2 := primrec_two_pow.comp Primrec.snd
  have hDiv := Primrec.nat_div.comp Primrec.fst hPow
  have hMod := Primrec.nat_mod.comp hDiv (Primrec.const 2)
  refine ((Primrec.eq.comp hMod (Primrec.const 1)).decide).of_eq fun ⟨k, x⟩ => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]

/-- A **strong array** is a computable sequence `f : ℕ → ℕ` of canonical bitmask indices
denoting pairwise-disjoint nonempty finite sets `decodeFinset (f n)`. -/
def IsStrongArray (f : ℕ → ℕ) : Prop :=
  Computable f ∧
  (∀ n, (decodeFinset (f n)).Nonempty) ∧
  (∀ i j, i ≠ j → Disjoint (decodeFinset (f i)) (decodeFinset (f j)))

/-- A set `A : Set ℕ` is **hyperimmune** if it is infinite and no strong array intersects `A`
in every block. -/
def IsHyperimmune (A : Set ℕ) : Prop :=
  A.Infinite ∧
  ¬ ∃ f : ℕ → ℕ, IsStrongArray f ∧ ∀ n, ∃ x ∈ decodeFinset (f n), x ∈ A

/-- A set `M : Set ℕ` is **hypersimple** if it is RE and its complement is hyperimmune. -/
def IsHypersimple (M : Set ℕ) : Prop :=
  IsRE M ∧ IsHyperimmune Mᶜ

/-- A set `M : Set ℕ` is **simple** if it is RE, co-infinite, and its complement contains no
infinite RE subset. -/
def IsSimple (M : Set ℕ) : Prop :=
  IsRE M ∧ Mᶜ.Infinite ∧ ∀ R : Set ℕ, IsRE R → R ⊆ Mᶜ → R.Finite

/-- Many-one reducibility `A ≤_m B`: there is a total computable `h : ℕ → ℕ` with
`∀ x, x ∈ A ↔ h x ∈ B`. -/
def ManyOneRed (A B : Set ℕ) : Prop :=
  ∃ h : ℕ → ℕ, Computable h ∧ ∀ x : ℕ, x ∈ A ↔ h x ∈ B

/-- Every maximal RE set is hypersimple (`IsMaximal M → IsHypersimple M`). -/
theorem isHypersimple_of_isMaximal {M : Set ℕ} (hM : IsMaximal M) : IsHypersimple M := by
  refine ⟨hM.1, hM.2.1, ?_⟩
  rintro ⟨f, ⟨hfComp, _, hfDisj⟩, hfHit⟩
  -- Form the RE union `R := ⋃ k, decodeFinset (f (2 * k))` of even-indexed blocks.
  let R : Set ℕ := { x : ℕ | ∃ k : ℕ, (f (2 * k)).testBit x = true }
  have hRRE : IsRE R := by
    have h2k : Computable fun p : ℕ × ℕ => 2 * p.2 :=
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp
    have hPred : Computable fun p : ℕ × ℕ => (f (2 * p.2)).testBit p.1 :=
      primrec_testBit.to_comp.comp ((hfComp.comp h2k).pair Computable.fst)
    exact isRE_of_exists_computable_bool hPred
  -- `R ∩ Mᶜ` is infinite (contains one witness from each even block `2 * k`).
  have hEvenInf : (R ∩ Mᶜ).Infinite := by
    classical
    let xOf : ℕ → ℕ := fun k => Classical.choose (hfHit (2 * k))
    have hxSpec : ∀ k, xOf k ∈ decodeFinset (f (2 * k)) ∧ xOf k ∈ Mᶜ :=
      fun k => Classical.choose_spec (hfHit (2 * k))
    have hxInj : Function.Injective xOf := by
      intro k₁ k₂ hEq
      by_contra hNe
      have hDis := hfDisj (2 * k₁) (2 * k₂) (by omega)
      exact Finset.disjoint_left.mp hDis (hxSpec k₁).1 (hEq ▸ (hxSpec k₂).1)
    exact Set.infinite_of_injective_forall_mem hxInj fun k =>
      ⟨⟨k, (mem_decodeFinset_iff _ _).mp (hxSpec k).1⟩, (hxSpec k).2⟩
  -- `Mᶜ \ R` is infinite (contains one witness from each odd block `2 * k + 1`).
  have hOddInf : (Mᶜ \ R).Infinite := by
    classical
    let yOf : ℕ → ℕ := fun k => Classical.choose (hfHit (2 * k + 1))
    have hySpec : ∀ k, yOf k ∈ decodeFinset (f (2 * k + 1)) ∧ yOf k ∈ Mᶜ :=
      fun k => Classical.choose_spec (hfHit (2 * k + 1))
    have hyInj : Function.Injective yOf := by
      intro k₁ k₂ hEq
      by_contra hNe
      have hDis := hfDisj (2 * k₁ + 1) (2 * k₂ + 1) (by omega)
      exact Finset.disjoint_left.mp hDis (hySpec k₁).1 (hEq ▸ (hySpec k₂).1)
    refine Set.infinite_of_injective_forall_mem hyInj fun k => ⟨(hySpec k).2, ?_⟩
    rintro ⟨j, hjBit⟩
    have hInEven : yOf k ∈ decodeFinset (f (2 * j)) := (mem_decodeFinset_iff _ _).mpr hjBit
    have hDis := hfDisj (2 * k + 1) (2 * j) (by omega)
    exact Finset.disjoint_left.mp hDis (hySpec k).1 hInEven
  rcases hM.2.2 R hRRE with hFin | hFin
  · exact hEvenInf hFin
  · exact hOddInf hFin

/-- Every hypersimple set is simple (`IsHypersimple M → IsSimple M`). -/
theorem isSimple_of_isHypersimple {M : Set ℕ} (hM : IsHypersimple M) : IsSimple M := by
  refine ⟨hM.1, hM.2.1, fun R hRRE hRSub => ?_⟩
  by_contra hRInf
  obtain ⟨g, hgComp, hgInj, hgRange⟩ := exists_computable_inj_enum_of_infinite_isRE hRRE hRInf
  let f : ℕ → ℕ := fun n => 2 ^ g n
  have hfComp : Computable f := primrec_two_pow.to_comp.comp hgComp
  have hDecPow : ∀ a : ℕ, decodeFinset (2 ^ a) = {a} := by
    intro a
    ext x
    rw [mem_decodeFinset_iff, Finset.mem_singleton, Nat.testBit_two_pow]
    simp [eq_comm]
  have hArr : IsStrongArray f := by
    refine ⟨hfComp, fun n => ?_, fun i j hij => ?_⟩
    · rw [show f n = 2 ^ g n from rfl, hDecPow]; exact Finset.singleton_nonempty _
    · rw [show f i = 2 ^ g i from rfl, show f j = 2 ^ g j from rfl, hDecPow, hDecPow]
      exact Finset.disjoint_singleton.mpr fun hEq => hij (hgInj hEq)
  refine hM.2.2 ⟨f, hArr, fun n => ⟨g n, ?_, hRSub (hgRange ▸ ⟨n, rfl⟩)⟩⟩
  rw [show f n = 2 ^ g n from rfl, hDecPow]
  exact Finset.mem_singleton_self _

/-- No simple set is computable. -/
theorem not_computable_of_isSimple {M : Set ℕ} (hM : IsSimple M) :
    ¬ ComputablePred (fun x : ℕ => x ∈ M) := by
  intro hComp
  have hComplRE : IsRE Mᶜ := ((computablePred_iff_isRE_and_compl M).mp hComp).2
  exact hM.2.1 (hM.2.2 Mᶜ hComplRE Set.Subset.rfl)

/-- **Post (1944) Non-`m`-Completeness of Simple Sets:** no simple set (and hence no
hypersimple or maximal RE set) satisfies `ManyOneRed K M`. -/
theorem not_manyOneRed_K_of_isSimple {M : Set ℕ} (hM : IsSimple M) :
    ¬ ManyOneRed K M := by
  rintro ⟨h, hhComp, hhSpec⟩
  -- Build a partial recursive function `gNat (pair (encode seen) x)` halting iff `h x ∈ seen`.
  let predH : ℕ → ℕ → Bool := fun n _ => listMemNat (ofNat (List ℕ) n.unpair.1) (h n.unpair.2)
  have hPredComp : Computable fun q : ℕ × ℕ => predH q.1 q.2 :=
    primrec_listMemNat.to_comp.comp
      (((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))).to_comp.pair
        (hhComp.comp ((Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to_comp)))
  have hgNat : Partrec (fun n : ℕ => Nat.rfind (boolSearchPFun predH n)) :=
    partrec_rfind_bool hPredComp
  obtain ⟨cg, hcg⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hgNat)
  -- For any list `seen : List ℕ`, `idx seen := encode (Code.curry cg (encode seen))` satisfies
  -- `W (idx seen) = { x | h x ∈ seen }`.
  let idx : List ℕ → ℕ := fun seen => encode (Code.curry cg (encode seen))
  have hIdxComp : Computable idx :=
    (Primrec.encode.comp
      (Code.primrec₂_curry.comp (Primrec.const cg) Primrec.encode)).to_comp
  have hWIdx : ∀ seen x, x ∈ W (idx seen) ↔ h x ∈ seen := by
    intro seen x
    simp only [W, Set.mem_ofPred_eq, idx, phi_encode, Code.eval_curry]
    rw [congrFun hcg (Nat.pair (encode seen) x), rfind_boolSearchPFun_dom]
    simp [predH, Nat.unpair_pair, ofNat_encode, listMemNat_eq_true_iff]
  -- If `seen ⊆ Mᶜ`, then `h (idx seen) ∈ Mᶜ \ seen`!
  have hStepSound : ∀ seen : List ℕ, (∀ y ∈ seen, y ∈ Mᶜ) →
      h (idx seen) ∈ Mᶜ ∧ h (idx seen) ∉ seen := by
    intro seen hSub
    have hNotInW : idx seen ∉ W (idx seen) := by
      intro hInW
      have hInSeen : h (idx seen) ∈ seen := (hWIdx seen (idx seen)).mp hInW
      have hInK : idx seen ∈ K := hInW
      have hInM : h (idx seen) ∈ M := (hhSpec (idx seen)).mp hInK
      exact hSub (h (idx seen)) hInSeen hInM
    have hNotK : idx seen ∉ K := hNotInW
    have hNotM : h (idx seen) ∉ M := fun hm => hNotK ((hhSpec (idx seen)).mpr hm)
    have hNotSeen : h (idx seen) ∉ seen := fun hs => hNotInW ((hWIdx seen (idx seen)).mpr hs)
    exact ⟨hNotM, hNotSeen⟩
  -- Iterate `seen ↦ seen ++ [h (idx seen)]` to produce an infinite RE subset of `Mᶜ`.
  let seq : ℕ → List ℕ := fun n =>
    Nat.rec ([] : List ℕ) (fun _ seen => seen ++ [h (idx seen)]) n
  have hSeqStep : Computable₂ fun (_ : ℕ) (q : ℕ × List ℕ) => q.2 ++ [h (idx q.2)] := by
    have h1 : Computable fun p : ℕ × (ℕ × List ℕ) => p.2.2 ++ [h (idx p.2.2)] :=
      Primrec.list_concat.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (hhComp.comp (hIdxComp.comp (Computable.snd.comp Computable.snd)))
    exact h1.to₂
  have hSeqComp : Computable seq :=
    Computable.nat_rec Computable.id (Computable.const ([] : List ℕ)) hSeqStep
  let elem : ℕ → ℕ := fun n => h (idx (seq n))
  have hElemComp : Computable elem := hhComp.comp (hIdxComp.comp hSeqComp)
  have hSeqSub : ∀ n, ∀ y ∈ seq n, y ∈ Mᶜ := by
    intro n
    induction n with
    | zero => intro _ hy; simp [seq] at hy
    | succ k ih =>
      intro y hy
      change y ∈ seq k ++ [elem k] at hy
      rcases List.mem_append.mp hy with h1 | h2
      · exact ih y h1
      · simp only [List.mem_singleton] at h2; subst h2
        exact (hStepSound (seq k) ih).1
  have hMemSeq : ∀ {i j : ℕ}, i < j → elem i ∈ seq j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ k ih =>
      change elem i ∈ seq k ++ [elem k]
      rw [List.mem_append, List.mem_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr rfl
  have hElemInj : Function.Injective elem := by
    intro i j hEq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hIn : elem j ∈ seq j := hEq ▸ hMemSeq hlt
      exact absurd hIn (hStepSound (seq j) (hSeqSub j)).2
    · rfl
    · have hIn : elem i ∈ seq i := hEq.symm ▸ hMemSeq hgt
      exact absurd hIn (hStepSound (seq i) (hSeqSub i)).2
  have hRangeRE : IsRE (Set.range elem) := by
    have hPred : Computable fun p : ℕ × ℕ => decide (elem p.2 = p.1) :=
      (Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.comp
        ((hElemComp.comp Computable.snd).pair Computable.fst)
    have hEq : Set.range elem = { x : ℕ | ∃ n : ℕ, decide (elem n = x) = true } := by
      ext x; simp [Set.mem_range]
    rw [hEq]
    exact isRE_of_exists_computable_bool hPred
  have hRangeSub : Set.range elem ⊆ Mᶜ := by
    rintro _ ⟨n, rfl⟩
    exact (hStepSound (seq n) (hSeqSub n)).1
  have hRangeInf : (Set.range elem).Infinite := Set.infinite_range_of_injective hElemInj
  exact hRangeInf (hM.2.2 (Set.range elem) hRangeRE hRangeSub)

/-- Complete Friedberg Theorem II structural summary for `friedbergMaximalSet`. -/
theorem friedbergMaximalSet_full_properties :
    IsMaximal friedbergMaximalSet ∧
    IsHypersimple friedbergMaximalSet ∧
    IsSimple friedbergMaximalSet ∧
    ¬ ComputablePred (fun x : ℕ => x ∈ friedbergMaximalSet) ∧
    ¬ ManyOneRed K friedbergMaximalSet := by
  have hMax := friedberg58_theorem_ii_maximal
  have hHyp := isHypersimple_of_isMaximal hMax
  have hSimp := isSimple_of_isHypersimple hHyp
  exact ⟨hMax, hHyp, hSimp, not_computable_of_isSimple hSimp, not_manyOneRed_K_of_isSimple hSimp⟩

end PNP.Friedberg58
