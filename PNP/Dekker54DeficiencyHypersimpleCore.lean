/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.TuringDegree
import PNP.Dekker54SimpleSetAndPostCore

/-!
# Dekker (1954) Deficiency Sets, Hypersimplicity, and Exact Turing Equivalence

This module formalizes J. C. E. Dekker, *A theorem on hypersimple sets*,
Proceedings of the American Mathematical Society 5(5):791–796 (1954),
`doi:10.1090/s0002-9939-1954-0063995-6`:

> **Dekker's Theorem (1954):** Every non-computable recursively enumerable set `A` is
> Turing equivalent to a hypersimple set `deficiencySet f`, where `f : ℕ → ℕ` is any
> injective computable enumeration of `A`.

Building on `PNP.Dekker54SimpleSetAndPostCore` and Mathlib's Kleene oracle computability
(`Mathlib.Computability.RecursiveIn` and `Mathlib.Computability.TuringDegree`), this module
provides:

1. **Injective computable enumerations (`exists_injective_enum_of_infinite_re`):**
   Every infinite RE set `A` admits a total computable bijection `f : ℕ → ℕ` onto `A`
   (`Computable f ∧ Function.Injective f ∧ Set.range f = A`).
2. **Dekker's deficiency set (`deficiencySet f`) and true stages (`IsTrueStage f`):**
   - `deficiencySet f := { n : ℕ | ∃ m : ℕ, n < m ∧ f m < f n }`,
   - `deficiencySet_isRE` and `deficiencySet_compl_infinite`,
   - `deficiencySet_isHypersimple`: whenever `Set.range f = A` is non-computable and `f` is
     injective computable, `deficiencySet f` is hypersimple (any strong array hitting the
     true stages yields a computable upper bound `s x` on the enumeration index of `x`,
     deciding `A`).
3. **Turing reducibility and equivalence on sets (`TuringRed`, `TuringEquiv`):**
   Defined directly via Mathlib's `TuringReducible` (`RecursiveIn`) on `{0, 1}`-valued
   characteristic functions, with total-function combinators (`comp_tot`, `pair_tot`,
   `prec_tot`, `rfind_tot`, `exists_lt_tot`), reflexivity, transitivity, and pullback of
   computability.
4. **Flagship Theorem 2 (`dekker1954_theorem`):**
   Proves both oracle reductions `A ≤_T deficiencySet f` (unbounded search for a true stage
   `s` with `f s > x`, followed by bounded search `k ≤ s`) and `deficiencySet f ≤_T A`
   (bounded search `y < f n` querying the `A`-oracle for values not yet enumerated at `≤ n`),
   and instantiates Dekker's theorem on the halting set `K` to construct the concrete
   hypersimple Turing-complete set `dekkerDeficiencyK ≡_T K`.
-/

namespace PNP.Dekker54

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Injective Computable Enumeration of Infinite RE Sets -/

/-- Every infinite recursively enumerable set `A : Set ℕ` admits an injective total computable
enumeration `f : ℕ → ℕ` with `Set.range f = A`. -/
theorem exists_injective_enum_of_infinite_re {A : Set ℕ} (hRE : IsRE A) (hInf : A.Infinite) :
    ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ Set.range f = A := by
  obtain ⟨e, rfl⟩ := hRE
  -- For every bitmask `mask`, there exists `(k, x)` with `x ∈ WStage k e` and bit `x` unset.
  have hEx : ∀ mask : ℕ, ∃ p : ℕ,
      (phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome = true ∧
        mask.testBit (Nat.unpair p).2 = false := by
    intro mask
    have hNotSub : ¬ W e ⊆ (decodeFinset mask : Set ℕ) := fun hSub =>
      hInf ((decodeFinset mask).finite_toSet.subset hSub)
    obtain ⟨x, hxW, hxNot⟩ := Set.not_subset.mp hNotSub
    obtain ⟨k, hk⟩ := (mem_W_iff_exists_stage e x).mp hxW
    have hBit : mask.testBit x = false := by
      cases h : mask.testBit x with
      | false => rfl
      | true => exact absurd ((mem_decodeFinset_iff mask x).mpr h) hxNot
    have hk' : (phiN k e x).isSome = true := hk
    exact ⟨Nat.pair k x, by simpa [Nat.unpair_pair] using hk',
      by simpa [Nat.unpair_pair] using hBit⟩
  let firstPair : ℕ → ℕ := fun mask => Nat.find (hEx mask)
  have hFirstPairComp : Computable firstPair := by
    have hP1 : PrimrecPred (fun q : ℕ × ℕ =>
        (phiN (Nat.unpair q.2).1 e (Nat.unpair q.2).2).isSome = true) :=
      Primrec.eq.comp
        (Primrec.option_isSome.comp <| primrec_phiN.comp <|
          ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const e)).pair
            (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
        (Primrec.const true)
    have hP2 : PrimrecPred (fun q : ℕ × ℕ => q.1.testBit (Nat.unpair q.2).2 = false) :=
      Primrec.eq.comp
        (primrec₂_testBit.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
        (Primrec.const false)
    exact Computable.find (hP1.and hP2).computablePred hEx
  let firstVal : ℕ → ℕ := fun mask => (Nat.unpair (firstPair mask)).2
  have hFirstValComp : Computable firstVal :=
    (Primrec.snd.comp Primrec.unpair).to_comp.comp hFirstPairComp
  have hFirstSpec : ∀ mask : ℕ,
      firstVal mask ∈ W e ∧ mask.testBit (firstVal mask) = false := fun mask => by
    have h := Nat.find_spec (hEx mask)
    exact ⟨WStage_subset_W _ e h.1, h.2⟩
  -- Maintain `maskBefore n` (bitmask of `{f 0, ..., f (n - 1)}`), with `f n = firstVal (maskBefore n)`.
  let maskBefore : ℕ → ℕ := Nat.rec 0 fun _ m => 2 ^ firstVal m + m
  have hMaskComp : Computable maskBefore :=
    computable_nat_rec₁ 0 (fun _ m => 2 ^ firstVal m + m)
      (Primrec.nat_add.to_comp.comp
        (primrec_two_pow.to_comp.comp (hFirstValComp.comp Computable.snd))
        Computable.snd)
  let f : ℕ → ℕ := fun n => firstVal (maskBefore n)
  have hfComp : Computable f := hFirstValComp.comp hMaskComp
  -- Invariant: `decodeFinset (maskBefore n) = { f i | i < n }`.
  have hMaskMem : ∀ n x : ℕ, x ∈ decodeFinset (maskBefore n) ↔ ∃ i < n, f i = x := by
    intro n
    induction n with
    | zero =>
      intro x
      simp [maskBefore]
    | succ k ih =>
      intro x
      have hFalse : (maskBefore k).testBit (f k) = false := (hFirstSpec (maskBefore k)).2
      rw [mem_decodeFinset_iff]
      change (2 ^ f k + maskBefore k).testBit x = true ↔ _
      rw [testBit_two_pow_add_of_false hFalse x, Bool.or_eq_true, decide_eq_true_eq,
        ← mem_decodeFinset_iff, ih x]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨i, hlt, rfl⟩
        · exact Or.inl rfl
  have hfInj : Function.Injective f := by
    intro i j hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hIn : f j ∈ decodeFinset (maskBefore j) := (hMaskMem j (f j)).mpr ⟨i, hlt, hEq⟩
      have hBit : (maskBefore j).testBit (f j) = true := (mem_decodeFinset_iff _ _).mp hIn
      have hFalse : (maskBefore j).testBit (f j) = false := (hFirstSpec (maskBefore j)).2
      rw [hBit] at hFalse
      exact Bool.noConfusion hFalse
    · have hIn : f i ∈ decodeFinset (maskBefore i) := (hMaskMem i (f i)).mpr ⟨j, hgt, hEq.symm⟩
      have hBit : (maskBefore i).testBit (f i) = true := (mem_decodeFinset_iff _ _).mp hIn
      have hFalse : (maskBefore i).testBit (f i) = false := (hFirstSpec (maskBefore i)).2
      rw [hBit] at hFalse
      exact Bool.noConfusion hFalse
  have hfRange : Set.range f = W e := by
    ext a
    constructor
    · rintro ⟨n, rfl⟩
      exact (hFirstSpec (maskBefore n)).1
    · intro haW
      by_contra haNotRange
      obtain ⟨k, hk⟩ := (mem_W_iff_exists_stage e a).mp haW
      have hk' : (phiN k e a).isSome = true := hk
      let pa : ℕ := Nat.pair k a
      have hPairLe : ∀ n : ℕ, firstPair (maskBefore n) ≤ pa := by
        intro n
        have hNotMem : a ∉ decodeFinset (maskBefore n) := by
          intro hMem
          obtain ⟨i, _, hi⟩ := (hMaskMem n a).mp hMem
          exact haNotRange ⟨i, hi⟩
        have hBit : (maskBefore n).testBit a = false := by
          cases h : (maskBefore n).testBit a with
          | false => rfl
          | true => exact absurd ((mem_decodeFinset_iff _ _).mpr h) hNotMem
        refine Nat.find_min' (hEx (maskBefore n)) ?_
        exact ⟨by simpa [pa, Nat.unpair_pair] using hk', by simpa [pa, Nat.unpair_pair] using hBit⟩
      let seqPair : ℕ → ℕ := fun n => firstPair (maskBefore n)
      have hSeqInj : Function.Injective seqPair := by
        intro i j hEq
        have hfEq : f i = f j := congrArg (fun p => (Nat.unpair p).2) hEq
        exact hfInj hfEq
      have hImg : (Finset.range (pa + 2)).image seqPair ⊆ Finset.range (pa + 1) := by
        intro p hp
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hPairLe n))
      have hCard : pa + 2 ≤ pa + 1 := by
        calc
          pa + 2 = (Finset.range (pa + 2)).card := (Finset.card_range _).symm
          _ = ((Finset.range (pa + 2)).image seqPair).card :=
            (Finset.card_image_of_injective _ hSeqInj).symm
          _ ≤ (Finset.range (pa + 1)).card := Finset.card_le_card hImg
          _ = pa + 1 := Finset.card_range _
      omega
  exact ⟨f, hfComp, hfInj, hfRange⟩

/-! ## Section 2: Dekker's Deficiency Set and Hypersimplicity -/

/-- **Dekker's Deficiency Set (1954):** Given an enumeration `f : ℕ → ℕ`, the set of indices `n`
whose value `f n` is strictly superseded by some later stage `m > n`. -/
def deficiencySet (f : ℕ → ℕ) : Set ℕ :=
  { n : ℕ | ∃ m : ℕ, n < m ∧ f m < f n }

/-- A stage `n` is a true stage of `f` if no later stage `m > n` produces a smaller value. -/
def IsTrueStage (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ m : ℕ, n < m → f n ≤ f m

/-- Complement membership in `deficiencySet f` is equivalent to `IsTrueStage f`. -/
theorem mem_deficiencySet_compl_iff (f : ℕ → ℕ) (n : ℕ) :
    n ∈ (deficiencySet f)ᶜ ↔ IsTrueStage f n := by
  simp only [Set.mem_compl_iff, deficiencySet, Set.mem_ofPred_eq, IsTrueStage]
  constructor
  · intro h m hlt
    by_contra hnot
    push Not at hnot
    exact h ⟨m, hlt, hnot⟩
  · rintro h ⟨m, hlt, hltf⟩
    exact absurd (h m hlt) (not_le_of_gt hltf)

/-- For any computable `f : ℕ → ℕ`, `deficiencySet f` is recursively enumerable. -/
theorem deficiencySet_isRE {f : ℕ → ℕ} (hf : Computable f) : IsRE (deficiencySet f) := by
  have hPred : ComputablePred (fun p : ℕ × ℕ => p.1 < p.2 ∧ f p.2 < f p.1) := by
    have h1 : PrimrecPred (fun p : ℕ × ℕ => p.1 < p.2) :=
      PrimrecRel.comp Primrec.nat_lt Primrec.fst Primrec.snd
    have h2 : ComputablePred (fun p : ℕ × ℕ => f p.2 < f p.1) := by
      have hDec : Computable (fun p : ℕ × ℕ => decide (f p.2 < f p.1)) :=
        Primrec.nat_lt.decide.to_comp.comp
          (hf.comp Computable.snd) (hf.comp Computable.fst)
      exact Computable.computablePred hDec
    have hAnd : Computable (fun p : ℕ × ℕ => decide (p.1 < p.2) && decide (f p.2 < f p.1)) :=
      Primrec.and.to_comp.comp h1.decide.to_comp h2.decide
    refine ComputablePred.computable_iff.mpr ⟨_, hAnd, funext fun p => propext ?_⟩
    simp [Bool.and_eq_true]
  exact isRE_exists_of_computablePred hPred

/-- Every function `f : ℕ → ℕ` has infinitely many true stages, so `(deficiencySet f)ᶜ` is infinite. -/
theorem deficiencySet_compl_infinite (f : ℕ → ℕ) : (deficiencySet f)ᶜ.Infinite := by
  classical
  intro hFin
  let N : ℕ := hFin.toFinset.sup id + 1
  have hExVal : ∃ y : ℕ, ∃ k : ℕ, N ≤ k ∧ f k = y := ⟨f N, N, le_rfl, rfl⟩
  let yMin : ℕ := Nat.find hExVal
  obtain ⟨n, hnGe, hnEq⟩ := Nat.find_spec hExVal
  have hTrue : IsTrueStage f n := by
    intro m hlt
    rw [hnEq]
    exact Nat.find_min' hExVal ⟨m, le_trans hnGe (le_of_lt hlt), rfl⟩
  have hMem : n ∈ hFin.toFinset :=
    hFin.mem_toFinset.mpr ((mem_deficiencySet_compl_iff f n).mpr hTrue)
  have hLe : n ≤ hFin.toFinset.sup id := Finset.le_sup (f := id) hMem
  omega

/-- Bounded search predicate `(x, s) ↦ decide (∃ k ≤ s, f k = x)` is computable when `f` is
computable. -/
theorem computable_bounded_exists_eq {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (fun x s : ℕ => decide (∃ k ≤ s, f k = x)) := by
  -- Use `Nat.rec` over `s` parameterized by `x`: `aux x 0 = decide (f 0 = x)`,
  -- `aux x (s + 1) = aux x s || decide (f (s + 1) = x)`.
  let aux : ℕ → ℕ → Bool := fun x s =>
    Nat.rec (motive := fun _ => Bool) (decide (f 0 = x))
      (fun k acc => acc || decide (f (k + 1) = x)) s
  have hBase : Computable (fun x : ℕ => decide (f 0 = x)) :=
    Primrec.eq.decide.to_comp.comp (Computable.const (f 0)) Computable.id
  have hStep : Computable₂ (fun (x : ℕ) (p : ℕ × Bool) => p.2 || decide (f (p.1 + 1) = x)) := by
    have hEq : Computable (fun q : ℕ × (ℕ × Bool) => decide (f (q.2.1 + 1) = q.1)) :=
      Primrec.eq.decide.to_comp.comp
        (hf.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
        Computable.fst
    exact Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) hEq
  have hPart : Partrec (fun q : ℕ × ℕ =>
      Nat.rec (motive := fun _ => Part Bool) (Part.some (decide (f 0 = q.1)))
        (fun k ih => ih.bind fun b => Part.some (b || decide (f (k + 1) = q.1))) q.2) :=
    Partrec.nat_rec Computable.snd (hBase.comp Computable.fst).partrec
      (hStep.comp (Computable.fst.comp Computable.fst) Computable.snd).partrec.to₂
  have hAuxComp : Computable₂ aux := by
    refine hPart.of_eq_tot fun q => ?_
    induction q.2 with
    | zero => exact Part.mem_some _
    | succ k ih =>
      change (aux q.1 k || decide (f (k + 1) = q.1)) ∈
        (Nat.rec (motive := fun _ => Part Bool) (Part.some (decide (f 0 = q.1)))
          (fun k ih => ih.bind fun b => Part.some (b || decide (f (k + 1) = q.1))) k).bind
          (fun b => Part.some (b || decide (f (k + 1) = q.1)))
      rw [Part.mem_bind_iff]
      exact ⟨aux q.1 k, ih, Part.mem_some _⟩
  refine hAuxComp.of_eq fun q => ?_
  have hEquiv : ∀ s : ℕ, aux q.1 s = decide (∃ k ≤ s, f k = q.1) := by
    intro s
    induction s with
    | zero =>
      simp [aux]
    | succ k ih =>
      change (aux q.1 k || decide (f (k + 1) = q.1)) = _
      rw [ih]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, hfj⟩ | hfk)
        · exact ⟨j, Nat.le_succ_of_le hj, hfj⟩
        · exact ⟨k + 1, le_rfl, hfk⟩
      · rintro ⟨j, hj, hfj⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, hfj⟩
        · exact Or.inr hfj
  exact hEquiv q.2

/-- **Dekker (1954) Hypersimplicity Theorem:** If `A` is a non-computable RE set and `f` is an
injective computable enumeration of `A`, then `deficiencySet f` is hypersimple. -/
theorem deficiencySet_isHypersimple {A : Set ℕ} {f : ℕ → ℕ}
    (hfComp : Computable f) (hfInj : Function.Injective f) (hfRange : Set.range f = A)
    (hNonComp : ¬ ComputablePred (fun x : ℕ => x ∈ A)) :
    IsHypersimple (deficiencySet f) := by
  refine ⟨deficiencySet_isRE hfComp, deficiencySet_compl_infinite f, fun F hHits => hNonComp ?_⟩
  -- Define computable bound `bound x = ∑ i ≤ x + 1, F.code i`.
  let sumCodes : ℕ → ℕ := Nat.rec (F.code 0) fun i acc => acc + F.code (i + 1)
  have hSumComp : Computable sumCodes :=
    computable_nat_rec₁ (F.code 0) (fun i acc => acc + F.code (i + 1))
      (Primrec.nat_add.to_comp.comp Computable.snd
        (F.computable.comp (Primrec.succ.to_comp.comp Computable.fst)))
  have hSumGe : ∀ i n : ℕ, i ≤ n → F.code i ≤ sumCodes n := by
    intro i n
    induction n with
    | zero =>
      intro hi
      have : i = 0 := by omega
      subst this
      exact le_rfl
    | succ m ih =>
      intro hi
      change F.code i ≤ sumCodes m + F.code (m + 1)
      rcases eq_or_lt_of_le hi with rfl | hlt
      · omega
      · have := ih (Nat.lt_succ_iff.mp hlt)
        omega
  let bound : ℕ → ℕ := fun x => sumCodes (x + 1)
  have hBoundComp : Computable bound := hSumComp.comp Primrec.succ.to_comp
  -- Key claim: `x ∈ A ↔ ∃ k ≤ bound x, f k = x`.
  have hChar : ∀ x : ℕ, x ∈ A ↔ ∃ k ≤ bound x, f k = x := by
    intro x
    constructor
    · intro hxA
      rw [← hfRange] at hxA
      obtain ⟨m, hm⟩ := hxA
      classical
      choose t htMem htTrue using hHits
      have htInj : Set.InjOn t (Finset.range (x + 2) : Set ℕ) := by
        intro i _ j _ hEq
        by_contra hne
        exact Finset.disjoint_left.mp (F.pairwiseDisjoint i j hne) (htMem i) (hEq ▸ htMem j)
      have hValsInj : Set.InjOn (fun i => f (t i)) (Finset.range (x + 2) : Set ℕ) := by
        intro i hi j hj hEq
        exact htInj hi hj (hfInj hEq)
      -- Among `x + 2` distinct values `f (t 0), ..., f (t (x + 1))`, some `i < x + 2` has `x < f (t i)`.
      have hExistsGt : ∃ i < x + 2, x < f (t i) := by
        by_contra hAll
        push Not at hAll
        have hSub : (Finset.range (x + 2)).image (fun i => f (t i)) ⊆ Finset.range (x + 1) := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hAll i (Finset.mem_range.mp hi)))
        have hCard : x + 2 ≤ x + 1 := by
          calc
            x + 2 = (Finset.range (x + 2)).card := (Finset.card_range _).symm
            _ = ((Finset.range (x + 2)).image (fun i => f (t i))).card :=
              (Finset.card_image_of_injOn hValsInj).symm
            _ ≤ (Finset.range (x + 1)).card := Finset.card_le_card hSub
            _ = x + 1 := Finset.card_range _
        omega
      obtain ⟨i, hiLt, hGt⟩ := hExistsGt
      have htLe : t i ≤ bound x := by
        have hltCode : t i < F.code i :=
          lt_of_testBit_eq_true ((mem_decodeFinset_iff _ _).mp (htMem i))
        have hCodeLe : F.code i ≤ bound x := hSumGe i (x + 1) (by omega)
        omega
      have hmLe : m ≤ bound x := by
        by_contra hmGt
        push Not at hmGt
        have hTrueStage : IsTrueStage f (t i) := (mem_deficiencySet_compl_iff f (t i)).mp (htTrue i)
        have hGe : f (t i) ≤ f m := hTrueStage m (by omega)
        omega
      exact ⟨m, hmLe, hm⟩
    · rintro ⟨k, _, rfl⟩
      rw [← hfRange]
      exact ⟨k, rfl⟩
  have hDec : Computable (fun x : ℕ => decide (∃ k ≤ bound x, f k = x)) :=
    (computable_bounded_exists_eq hfComp).comp Computable.id hBoundComp
  refine ComputablePred.computable_iff.mpr ⟨_, hDec, funext fun x => propext ?_⟩
  simp [hChar x]

/-! ## Section 3: Turing Reducibility and `Nat.RecursiveIn` Total-Function Combinators -/

/-- `{0, 1}`-valued characteristic function of a set `A : Set ℕ`. -/
noncomputable def charNat (A : Set ℕ) (n : ℕ) : ℕ :=
  @ite ℕ (n ∈ A) (Classical.propDecidable _) 1 0

/-- `charNat A n = 1` iff `n ∈ A`. -/
@[simp]
theorem charNat_eq_one_iff (A : Set ℕ) (n : ℕ) : charNat A n = 1 ↔ n ∈ A := by
  unfold charNat
  split_ifs with h <;> simp [h]

/-- `charNat A n = 0` iff `n ∉ A`. -/
@[simp]
theorem charNat_eq_zero_iff (A : Set ℕ) (n : ℕ) : charNat A n = 0 ↔ n ∉ A := by
  unfold charNat
  split_ifs with h <;> simp [h]

/-- Turing reducibility `A ≤_T B` between subsets of `ℕ`, defined directly via Mathlib's
Kleene oracle reducibility `TuringReducible` on characteristic functions. -/
def TuringRed (A B : Set ℕ) : Prop :=
  TuringReducible (fun n : ℕ => Part.some (charNat A n))
    (fun n : ℕ => Part.some (charNat B n))

/-- Turing equivalence `A ≡_T B`: mutual Turing reducibility `A ≤_T B ∧ B ≤_T A`. -/
def TuringEquiv (A B : Set ℕ) : Prop :=
  TuringRed A B ∧ TuringRed B A

/-- Turing reducibility is reflexive. -/
theorem TuringRed.refl (A : Set ℕ) : TuringRed A A :=
  TuringReducible.refl _

/-- Turing reducibility is transitive. -/
theorem TuringRed.trans {A B C : Set ℕ} (hAB : TuringRed A B) (hBC : TuringRed B C) :
    TuringRed A C :=
  TuringReducible.trans hAB hBC

/-- Turing equivalence is symmetric. -/
theorem TuringEquiv.symm {A B : Set ℕ} (h : TuringEquiv A B) : TuringEquiv B A :=
  ⟨h.2, h.1⟩

/-- Turing equivalence is transitive. -/
theorem TuringEquiv.trans {A B C : Set ℕ} (hAB : TuringEquiv A B) (hBC : TuringEquiv B C) :
    TuringEquiv A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

/-- `ComputablePred (· ∈ A)` is equivalent to `Computable (charNat A)`. -/
theorem computablePred_iff_computable_charNat (A : Set ℕ) :
    ComputablePred (fun n : ℕ => n ∈ A) ↔ Computable (charNat A) := by
  constructor
  · intro hA
    obtain ⟨g, hgComp, hgEq⟩ := ComputablePred.computable_iff.mp hA
    have hConv : Computable (fun n : ℕ => if g n then (1 : ℕ) else 0) :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0) |>.to_comp.comp hgComp |>.of_eq fun n => by
          cases g n <;> simp
    refine hConv.of_eq fun n => ?_
    have hiff : n ∈ A ↔ (g n : Prop) := of_eq (congrFun hgEq n)
    unfold charNat
    cases hg : g n
    · have : n ∉ A := fun h => by simpa [hg] using hiff.mp h
      simp [this]
    · have : n ∈ A := hiff.mpr hg
      simp [this]
  · intro hComp
    have hDec : Computable (fun n : ℕ => decide (charNat A n = 1)) :=
      Primrec.eq.decide.to_comp.comp hComp (Computable.const 1)
    refine ComputablePred.computable_iff.mpr ⟨_, hDec, funext fun n => propext ?_⟩
    simp

/-- Turing reducibility pulls back computability: if `A ≤_T B` and `B` is computable, then `A`
is computable. -/
theorem TuringRed.computable_of {A B : Set ℕ} (hAB : TuringRed A B)
    (hB : ComputablePred (fun n : ℕ => n ∈ B)) :
    ComputablePred (fun n : ℕ => n ∈ A) := by
  have hBPart : Partrec (fun n : ℕ => Part.some (charNat B n)) :=
    ((computablePred_iff_computable_charNat B).mp hB).partrec
  have hAPart : Partrec (fun n : ℕ => Part.some (charNat A n)) :=
    RecursiveIn.partrec_of_oracle (fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]
      exact hBPart) hAB
  exact (computablePred_iff_computable_charNat A).mpr hAPart

/-- Every computable function `f : ℕ → ℕ` is total `Nat.RecursiveIn O`. -/
theorem natRecursiveIn_of_computable {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Computable f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  Nat.Partrec.recursiveIn (Partrec.nat_iff.mp hf.partrec)

/-- Composition of total `Nat.RecursiveIn O` functions. -/
theorem natRecursiveIn_comp_tot {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun n => Part.some (f n)))
    (hg : Nat.RecursiveIn O (fun n => Part.some (g n))) :
    Nat.RecursiveIn O (fun n => Part.some (f (g n))) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun n => by simp

/-- Pairing of total `Nat.RecursiveIn O` functions via `Nat.pair`. -/
theorem natRecursiveIn_pair_tot {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun n => Part.some (f n)))
    (hg : Nat.RecursiveIn O (fun n => Part.some (g n))) :
    Nat.RecursiveIn O (fun n => Part.some (Nat.pair (f n) (g n))) :=
  (Nat.RecursiveIn.pair hf hg).of_eq fun n => by
    ext x
    simp [Seq.seq]

/-- Primitive recursion for total `Nat.RecursiveIn O` functions. -/
theorem natRecursiveIn_prec_tot {O : Set (ℕ →. ℕ)} {base : ℕ → ℕ} {step : ℕ → ℕ → ℕ → ℕ}
    (hbase : Nat.RecursiveIn O (fun a => Part.some (base a)))
    (hstep : Nat.RecursiveIn O (fun p =>
      Part.some (step (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1
        (Nat.unpair (Nat.unpair p).2).2))) :
    Nat.RecursiveIn O (fun p =>
      Part.some (Nat.rec (motive := fun _ => ℕ) (base (Nat.unpair p).1)
        (fun y ih => step (Nat.unpair p).1 y ih) (Nat.unpair p).2)) := by
  refine (Nat.RecursiveIn.prec hbase hstep).of_eq fun p => ?_
  generalize Nat.unpair p = q
  rcases q with ⟨a, n⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ k ih =>
    change (Nat.rec (motive := fun _ => Part ℕ) (Part.some (base a))
      (fun y IH => do
        let i ← IH
        Part.some (step (Nat.unpair (Nat.pair a (Nat.pair y i))).1
          (Nat.unpair (Nat.unpair (Nat.pair a (Nat.pair y i))).2).1
          (Nat.unpair (Nat.unpair (Nat.pair a (Nat.pair y i))).2).2)) k).bind _ = _
    rw [ih]
    simp [Nat.unpair_pair]

/-- Total unbounded minimization (`Nat.find`) for `Nat.RecursiveIn O` functions. -/
theorem natRecursiveIn_rfind_tot {O : Set (ℕ →. ℕ)} {pred : ℕ → ℕ → ℕ}
    (hpred : Nat.RecursiveIn O (fun p => Part.some (pred (Nat.unpair p).1 (Nat.unpair p).2)))
    (hEx : ∀ a : ℕ, ∃ n : ℕ, pred a n = 0) :
    Nat.RecursiveIn O (fun a => Part.some (Nat.find (hEx a))) := by
  refine (Nat.RecursiveIn.rfind hpred).of_eq_tot fun a => ?_
  let g : ℕ →. Bool := fun n =>
    (fun m => decide (m = 0)) <$> Part.some (pred (Nat.unpair (Nat.pair a n)).1
      (Nat.unpair (Nat.pair a n)).2)
  change Nat.find (hEx a) ∈ Nat.rfind g
  rw [Nat.mem_rfind]
  refine ⟨?_, fun {m} hm => ?_⟩
  · simp [g, Nat.unpair_pair, Nat.find_spec (hEx a)]
  · simp only [g, Nat.unpair_pair, Functor.map, Part.map_some, Part.mem_some_iff]
    exact Eq.symm (decide_eq_false (Nat.find_min (hEx a) hm))

/-- `Nat.pair` is primitive recursive as a binary function `ℕ → ℕ → ℕ`. -/
theorem primrec₂_natPair : Primrec₂ Nat.pair :=
  Primrec.encode.comp (Primrec.fst.pair Primrec.snd)

/-- Bounded existential quantification `y < b` for `{0, 1}`-valued total `Nat.RecursiveIn O`
predicates. -/
theorem natRecursiveIn_exists_lt_tot {O : Set (ℕ →. ℕ)} {pred : ℕ → ℕ → ℕ}
    (hpred : Nat.RecursiveIn O (fun p => Part.some (pred (Nat.unpair p).1 (Nat.unpair p).2))) :
    Nat.RecursiveIn O (fun p =>
      Part.some (@ite ℕ (∃ y < (Nat.unpair p).2, pred (Nat.unpair p).1 y = 1)
        (Classical.propDecidable _) 1 0)) := by
  let stepFn : ℕ → ℕ → ℕ → ℕ := fun a y ih =>
    if ih = 1 ∨ pred a y = 1 then 1 else 0
  have hStep : Nat.RecursiveIn O (fun p =>
      Part.some (stepFn (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1
        (Nat.unpair (Nat.unpair p).2).2)) := by
    let comb : ℕ → ℕ := fun q =>
      if (Nat.unpair q).1 = 1 ∨ (Nat.unpair q).2 = 1 then 1 else 0
    have hCombComp : Computable comb := by
      have hP : PrimrecPred (fun q : ℕ => (Nat.unpair q).1 = 1 ∨ (Nat.unpair q).2 = 1) :=
        (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1)).or
          (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1))
      exact (Primrec.ite hP (Primrec.const 1) (Primrec.const 0)).to_comp
    have hIH : Nat.RecursiveIn O (fun p => Part.some (Nat.unpair (Nat.unpair p).2).2) :=
      natRecursiveIn_of_computable
        ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp)
    have hArg : Nat.RecursiveIn O (fun p =>
        Part.some (Nat.pair (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1)) :=
      natRecursiveIn_of_computable
        ((primrec₂_natPair.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).to_comp)
    have hPredVal : Nat.RecursiveIn O (fun p =>
        Part.some (pred (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1)) :=
      (natRecursiveIn_comp_tot hpred hArg).of_eq fun p => by simp [Nat.unpair_pair]
    exact (natRecursiveIn_comp_tot (natRecursiveIn_of_computable hCombComp)
      (natRecursiveIn_pair_tot hIH hPredVal)).of_eq fun p => by
        simp [comb, stepFn, Nat.unpair_pair]
  have hBase : Nat.RecursiveIn O (fun _ : ℕ => Part.some (0 : ℕ)) :=
    natRecursiveIn_of_computable (Computable.const 0)
  refine (natRecursiveIn_prec_tot hBase hStep).of_eq fun p => ?_
  congr 1
  generalize Nat.unpair p = q
  rcases q with ⟨a, b⟩
  dsimp only
  induction b with
  | zero =>
    simp
  | succ k ih =>
    change stepFn a k (Nat.rec (motive := fun _ => ℕ) 0 (fun y ih => stepFn a y ih) k) = _
    rw [ih]
    by_cases hOld : ∃ y < k, pred a y = 1
    · have hNew : ∃ y < k + 1, pred a y = 1 := by
        obtain ⟨y, hy, hp⟩ := hOld
        exact ⟨y, Nat.lt_succ_of_lt hy, hp⟩
      simp only [stepFn, hOld, hNew, ite_true, true_or]
    · by_cases hCur : pred a k = 1
      · have hNew : ∃ y < k + 1, pred a y = 1 := ⟨k, Nat.lt_succ_self k, hCur⟩
        simp only [stepFn, hOld, hCur, hNew, ite_false, ite_true, or_true]
      · have hNotNew : ¬ ∃ y < k + 1, pred a y = 1 := by
          rintro ⟨y, hy, hp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
          · exact hOld ⟨y, hlt, hp⟩
          · exact hCur hp
        simp only [stepFn, hOld, hCur, hNotNew, ite_false]
        simp

/-! ## Section 4: Flagship Theorem 2 — Dekker's Exact Turing Equivalence -/

/-- **Dekker (1954) Reduction Direction 1 (`A ≤_T deficiencySet f`):**
Given `x`, use the `deficiencySet f` oracle to find the least true stage `s` with `x < f s`,
then check whether `∃ k ≤ s, f k = x`. -/
theorem turingRed_of_deficiencySet {A : Set ℕ} {f : ℕ → ℕ}
    (hfComp : Computable f) (hfInj : Function.Injective f) (hfRange : Set.range f = A) :
    TuringRed A (deficiencySet f) := by
  refine RecursiveIn.iff_nat.mpr ?_
  let O : Set (ℕ →. ℕ) := {fun n => Part.some (charNat (deficiencySet f) n)}
  have hOracle : Nat.RecursiveIn O (fun n => Part.some (charNat (deficiencySet f) n)) :=
    Nat.RecursiveIn.oracle _ rfl
  -- Search predicate: `pred x s = 0 ↔ s ∉ deficiencySet f ∧ x < f s`.
  let pred : ℕ → ℕ → ℕ := fun x s =>
    if charNat (deficiencySet f) s = 0 ∧ x < f s then 0 else 1
  have hPredRec : Nat.RecursiveIn O (fun p =>
      Part.some (pred (Nat.unpair p).1 (Nat.unpair p).2)) := by
    let comb : ℕ → ℕ := fun q =>
      if (Nat.unpair q).1 = 0 ∧ (Nat.unpair (Nat.unpair q).2).1 < (Nat.unpair (Nat.unpair q).2).2
      then 0 else 1
    have hCombComp : Computable comb := by
      have hP1 : PrimrecPred (fun q : ℕ => (Nat.unpair q).1 = 0) :=
        Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)
      have hP2 : PrimrecPred (fun q : ℕ =>
          (Nat.unpair (Nat.unpair q).2).1 < (Nat.unpair (Nat.unpair q).2).2) :=
        PrimrecRel.comp Primrec.nat_lt
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      exact (Primrec.ite (hP1.and hP2) (Primrec.const 0) (Primrec.const 1)).to_comp
    have hOAtS : Nat.RecursiveIn O (fun p => Part.some (charNat (deficiencySet f) (Nat.unpair p).2)) :=
      natRecursiveIn_comp_tot hOracle
        (natRecursiveIn_of_computable (Primrec.snd.comp Primrec.unpair).to_comp)
    have hPairXF : Nat.RecursiveIn O (fun p =>
        Part.some (Nat.pair (Nat.unpair p).1 (f (Nat.unpair p).2))) :=
      natRecursiveIn_of_computable
        (primrec₂_natPair.to_comp.comp
          (Primrec.fst.comp Primrec.unpair).to_comp
          (hfComp.comp (Primrec.snd.comp Primrec.unpair).to_comp))
    exact (natRecursiveIn_comp_tot (natRecursiveIn_of_computable hCombComp)
      (natRecursiveIn_pair_tot hOAtS hPairXF)).of_eq fun p => by
        congr 1
        simp only [comb, pred, Nat.unpair_pair]
  -- Existence of a true stage `s` with `x < f s`.
  have hEx : ∀ x : ℕ, ∃ s : ℕ, pred x s = 0 := by
    intro x
    have hImgInf : (f '' (deficiencySet f)ᶜ).Infinite :=
      (deficiencySet_compl_infinite f).image hfInj.injOn
    have hNotSub : ¬ (f '' (deficiencySet f)ᶜ) ⊆ ((Finset.range (x + 1) : Finset ℕ) : Set ℕ) :=
      fun hSub => hImgInf ((Finset.range (x + 1)).finite_toSet.subset hSub)
    obtain ⟨y, ⟨s, hsCompl, rfl⟩, hyNot⟩ := Set.not_subset.mp hNotSub
    have hxLt : x < f s := by
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hyNot
      omega
    refine ⟨s, ?_⟩
    have hZero : charNat (deficiencySet f) s = 0 := (charNat_eq_zero_iff _ _).mpr hsCompl
    simp [pred, hZero, hxLt]
  let stageOf : ℕ → ℕ := fun x => Nat.find (hEx x)
  have hStageRec : Nat.RecursiveIn O (fun x => Part.some (stageOf x)) :=
    natRecursiveIn_rfind_tot hPredRec hEx
  -- Bounded membership check `check (pair x s) = 1 ↔ ∃ k ≤ s, f k = x`.
  let check : ℕ → ℕ := fun q =>
    if decide (∃ k ≤ (Nat.unpair q).2, f k = (Nat.unpair q).1) then 1 else 0
  have hCheckComp : Computable check := by
    have hDec : Computable (fun q : ℕ => decide (∃ k ≤ (Nat.unpair q).2, f k = (Nat.unpair q).1)) :=
      (computable_bounded_exists_eq hfComp).comp
        (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp
    exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)).to_comp.comp hDec |>.of_eq fun q => rfl
  have hIdRec : Nat.RecursiveIn O (fun x => Part.some x) :=
    natRecursiveIn_of_computable Computable.id
  refine (natRecursiveIn_comp_tot (natRecursiveIn_of_computable hCheckComp)
    (natRecursiveIn_pair_tot hIdRec hStageRec)).of_eq fun x => ?_
  congr 1
  have hSpec := Nat.find_spec (hEx x)
  have hCond : charNat (deficiencySet f) (stageOf x) = 0 ∧ x < f (stageOf x) := by
    by_contra hNot
    have : pred x (stageOf x) = 1 := by simp only [pred, hNot, ite_false]
    rw [hSpec] at this
    omega
  have hTrue : IsTrueStage f (stageOf x) :=
    (mem_deficiencySet_compl_iff f (stageOf x)).mp ((charNat_eq_zero_iff _ _).mp hCond.1)
  have hIff : x ∈ A ↔ ∃ k ≤ stageOf x, f k = x := by
    constructor
    · intro hxA
      rw [← hfRange] at hxA
      obtain ⟨m, hm⟩ := hxA
      have hmLe : m ≤ stageOf x := by
        by_contra hmGt
        push Not at hmGt
        have := hTrue m hmGt
        omega
      exact ⟨m, hmLe, hm⟩
    · rintro ⟨k, _, rfl⟩
      rw [← hfRange]
      exact ⟨k, rfl⟩
  simp only [check, Nat.unpair_pair, decide_eq_true_eq]
  unfold charNat
  by_cases hx : x ∈ A
  · simp [hx, hIff.mp hx]
  · have hNot : ¬ ∃ k ≤ stageOf x, f k = x := fun h => hx (hIff.mpr h)
    simp [hx, hNot]

/-- **Dekker (1954) Reduction Direction 2 (`deficiencySet f ≤_T A`):**
Given `n`, use the `A`-oracle in a bounded search over `y < f n` to test whether some `y ∈ A`
has not yet appeared among `f 0, ..., f n`. -/
theorem deficiencySet_turingRed {A : Set ℕ} {f : ℕ → ℕ}
    (hfComp : Computable f) (hfInj : Function.Injective f) (hfRange : Set.range f = A) :
    TuringRed (deficiencySet f) A := by
  refine RecursiveIn.iff_nat.mpr ?_
  let O : Set (ℕ →. ℕ) := {fun n => Part.some (charNat A n)}
  have hOracle : Nat.RecursiveIn O (fun n => Part.some (charNat A n)) :=
    Nat.RecursiveIn.oracle _ rfl
  -- Predicate: `pred n y = 1 ↔ y ∈ A ∧ ¬ ∃ k ≤ n, f k = y`.
  let pred : ℕ → ℕ → ℕ := fun n y =>
    if charNat A y = 1 ∧ decide (∃ k ≤ n, f k = y) = false then 1 else 0
  have hPredRec : Nat.RecursiveIn O (fun p =>
      Part.some (pred (Nat.unpair p).1 (Nat.unpair p).2)) := by
    let comb : ℕ → ℕ := fun q =>
      if (Nat.unpair q).1 = 1 ∧ (Nat.unpair q).2 = 0 then 1 else 0
    have hCombComp : Computable comb := by
      have hP : PrimrecPred (fun q : ℕ => (Nat.unpair q).1 = 1 ∧ (Nat.unpair q).2 = 0) :=
        (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1)).and
          (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0))
      exact (Primrec.ite hP (Primrec.const 1) (Primrec.const 0)).to_comp
    have hOAtY : Nat.RecursiveIn O (fun p => Part.some (charNat A (Nat.unpair p).2)) :=
      natRecursiveIn_comp_tot hOracle
        (natRecursiveIn_of_computable (Primrec.snd.comp Primrec.unpair).to_comp)
    let seenNat : ℕ → ℕ := fun p =>
      if decide (∃ k ≤ (Nat.unpair p).1, f k = (Nat.unpair p).2) then 1 else 0
    have hSeenComp : Computable seenNat := by
      have hDec : Computable (fun p : ℕ =>
          decide (∃ k ≤ (Nat.unpair p).1, f k = (Nat.unpair p).2)) :=
        (computable_bounded_exists_eq hfComp).comp
          (Primrec.snd.comp Primrec.unpair).to_comp (Primrec.fst.comp Primrec.unpair).to_comp
      exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)).to_comp.comp hDec |>.of_eq fun _ => rfl
    exact (natRecursiveIn_comp_tot (natRecursiveIn_of_computable hCombComp)
      (natRecursiveIn_pair_tot hOAtY (natRecursiveIn_of_computable hSeenComp))).of_eq fun p => by
        congr 1
        simp only [comb, pred, seenNat, Nat.unpair_pair]
        cases decide (∃ k ≤ (Nat.unpair p).1, f k = (Nat.unpair p).2) <;>
          simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, and_true,
            and_false, Nat.one_ne_zero]
  have hExLt := natRecursiveIn_exists_lt_tot hPredRec
  have hPairNF : Nat.RecursiveIn O (fun n => Part.some (Nat.pair n (f n))) :=
    natRecursiveIn_of_computable (primrec₂_natPair.to_comp.comp Computable.id hfComp)
  refine (natRecursiveIn_comp_tot hExLt hPairNF).of_eq fun n => ?_
  congr 1
  simp only [Nat.unpair_pair]
  have hIff : n ∈ deficiencySet f ↔ ∃ y < f n, pred n y = 1 := by
    constructor
    · rintro ⟨m, hmGt, hfmLt⟩
      refine ⟨f m, hfmLt, ?_⟩
      have hInA : charNat A (f m) = 1 :=
        (charNat_eq_one_iff A (f m)).mpr (hfRange ▸ ⟨m, rfl⟩)
      have hNotSeen : ¬ ∃ k ≤ n, f k = f m := by
        rintro ⟨k, hkLe, hEq⟩
        have := hfInj hEq
        omega
      simp [pred, hInA, hNotSeen]
    · rintro ⟨y, hyLt, hyPred⟩
      have hCond : charNat A y = 1 ∧ decide (∃ k ≤ n, f k = y) = false := by
        by_contra hNot
        have : pred n y = 0 := by simp only [pred, hNot, ite_false]
        rw [hyPred] at this
        omega
      have hyA : y ∈ A := (charNat_eq_one_iff A y).mp hCond.1
      rw [← hfRange] at hyA
      obtain ⟨m, rfl⟩ := hyA
      have hNotSeen : ¬ ∃ k ≤ n, f k = f m :=
        decide_eq_false_iff_not.mp hCond.2
      have hmGt : n < m := by
        by_contra hmLe
        push Not at hmLe
        exact hNotSeen ⟨m, hmLe, rfl⟩
      exact ⟨m, hmGt, hyLt⟩
  unfold charNat
  by_cases hn : n ∈ deficiencySet f
  · simp [hn, hIff.mp hn]
  · have hNot : ¬ ∃ y < f n, pred n y = 1 := fun h => hn (hIff.mpr h)
    simp [hn, hNot]

/-- **Flagship Theorem 2 (Dekker 1954 Theorem):** For every non-computable RE set `A` with
injective computable enumeration `f`, `deficiencySet f` is hypersimple and Turing equivalent
to `A` (`deficiencySet f ≡_T A`). -/
theorem dekker1954_theorem {A : Set ℕ} {f : ℕ → ℕ}
    (hfComp : Computable f) (hfInj : Function.Injective f) (hfRange : Set.range f = A)
    (hNonComp : ¬ ComputablePred (fun x : ℕ => x ∈ A)) :
    IsHypersimple (deficiencySet f) ∧ TuringEquiv (deficiencySet f) A :=
  ⟨deficiencySet_isHypersimple hfComp hfInj hfRange hNonComp,
   ⟨deficiencySet_turingRed hfComp hfInj hfRange,
    turingRed_of_deficiencySet hfComp hfInj hfRange⟩⟩

/-- **Existential Form of Dekker's Theorem (1954):** Every non-computable RE set `A` is Turing
equivalent to a hypersimple set `H`. -/
theorem dekker1954_exists_hypersimple_turingEquiv {A : Set ℕ}
    (hRE : IsRE A) (hNonComp : ¬ ComputablePred (fun x : ℕ => x ∈ A)) :
    ∃ H : Set ℕ, IsHypersimple H ∧ TuringEquiv H A := by
  have hInf : A.Infinite := fun hFin => hNonComp (computablePred_of_finite hFin)
  obtain ⟨f, hfComp, hfInj, hfRange⟩ := exists_injective_enum_of_infinite_re hRE hInf
  exact ⟨deficiencySet f, dekker1954_theorem hfComp hfInj hfRange hNonComp⟩

/-- Chosen injective computable enumeration of the diagonal halting set `K`. -/
noncomputable def kInjectiveEnum : ℕ → ℕ :=
  Classical.choose (exists_injective_enum_of_infinite_re K_isRE K_infinite)

/-- Specification of `kInjectiveEnum`: computable, injective, with range equal to `K`. -/
theorem kInjectiveEnum_spec :
    Computable kInjectiveEnum ∧ Function.Injective kInjectiveEnum ∧ Set.range kInjectiveEnum = K :=
  Classical.choose_spec (exists_injective_enum_of_infinite_re K_isRE K_infinite)

/-- **Concrete Dekker Deficiency Set of `K` (`dekkerDeficiencyK`):** A hypersimple RE set
that is Turing equivalent to the halting set `K`. -/
noncomputable def dekkerDeficiencyK : Set ℕ :=
  deficiencySet kInjectiveEnum

/-- `dekkerDeficiencyK` is hypersimple and Turing equivalent to `K`. -/
theorem dekkerDeficiencyK_spec :
    IsHypersimple dekkerDeficiencyK ∧ TuringEquiv dekkerDeficiencyK K :=
  dekker1954_theorem kInjectiveEnum_spec.1 kInjectiveEnum_spec.2.1 kInjectiveEnum_spec.2.2
    K_not_computable

end PNP.Dekker54
