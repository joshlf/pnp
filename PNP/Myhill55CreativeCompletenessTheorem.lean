/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Myhill55IsomorphismTheoremCore

/-!
# Myhill (`1955`) Creative Sets & Completeness Characterization

Formalizes the main theorems of John Myhill, *"Creative sets"*, *Zeitschrift für Mathematische
Logik und Grundlagen der Mathematik* 1(2):97–108 (1955) (`doi:10.1002/malq.19550010205`):

1. **Cylinder & Padding Lemmas (`cylinder_lemma`, `manyOneEquiv_iff_recIso_cyl`,
   `exists_padding_fn`):**
   - For the cylinder `cyl A := {z | z.unpair.1 ∈ A}`, `ManyOneRed X A ↔ OneOneRed X (cyl A)`,
     and hence `ManyOneEquiv A B ↔ RecIso (cyl A) (cyl B)`.
   - Every r.e. index `e` admits infinitely many distinct padded indices `pad e k` with
     `W (pad e k) = W e`.
2. **Flagship Theorem 2 (`myhill55_productive_has_injective_fn`,
   `myhill55_productive_iff_completely_productive`):**
   - Every productive set admits a **total computable injective** productive function (constructed
     via a bounded pigeonhole step over `e + 1` iterated witnesses from `prodChain`).
   - Using a parameterized form of Kleene's Second Recursion Theorem (`Nat.Partrec.Code.fixed_point₂`
     composed with `Nat.Partrec.Code.curry`), every productive set admits a total computable
     **injective completely productive** function; in particular,
     `IsProductive P ↔ IsCompletelyProductive P`.
3. **Flagship Theorem 3 (`myhill55_creative_iff_complete`):**
   Full 5-way characterization for every `C : Set ℕ`:
   - `IsCreative C`,
   - `IsMCompleteRE C` (`m`-complete for `RE`),
   - `IsOneOneCompleteRE C` (`1`-complete for `RE`),
   - `OneOneEquiv C K`,
   - `RecIso C K` (every creative / `RE`-complete set is recursively isomorphic to the halting
     set `K`).
4. **Flagship Theorem 4 (`myhill55_sharpness_and_witnesses`):**
   - Sharp separation of `ManyOneEquiv` from `OneOneEquiv` / `RecIso` on `{0}` vs. `{0, 1}`,
     demonstrating that Myhill's Isomorphism Theorem requires `≡_1` and fails for `≡_m`.
   - Cylinder characterization `ManyOneEquiv A B ↔ RecIso (cyl A) (cyl B)`.
   - Kernel-verified concrete execution traces of `stageMap` on `(2 * ·, 2 * · + 1)` and on
     `(2 * ·, id)` (exercising a nontrivial back-and-forth chain hop) proved purely by kernel
     definitional reduction (`rfl`).
-/

namespace PNP.Myhill55

open Denumerable Encodable Function
open Nat.Partrec (Code)
open Nat.Partrec.Code

/-! ## Section 1: Cylinder Lemma and Padding Lemma -/

/-- The cylindrification `cyl A := {z | z.unpair.1 ∈ A}` of `A : Set ℕ`. -/
def cyl (A : Set ℕ) : Set ℕ :=
  {z | z.unpair.1 ∈ A}

/-- Membership characterization of `cyl A`. -/
@[simp] theorem mem_cyl_iff (A : Set ℕ) (z : ℕ) : z ∈ cyl A ↔ z.unpair.1 ∈ A :=
  Iff.rfl

/-- **Cylinder Lemma:** `X ≤_m A` if and only if `X ≤_1 cyl A`. -/
theorem cylinder_lemma (X A : Set ℕ) : ManyOneRed X A ↔ OneOneRed X (cyl A) := by
  constructor
  · rintro ⟨f, hf, hXA⟩
    refine ⟨fun x => Nat.pair (f x) x,
      Primrec₂.natPair.to_comp.comp hf Computable.id, ?_, fun x => ?_⟩
    · intro x₁ x₂ h
      have hu := congrArg (fun z => z.unpair.2) h
      simpa [Nat.unpair_pair] using hu
    · simp [cyl, hXA x]
  · intro h1
    have hcyl : ManyOneRed (cyl A) A :=
      ⟨fun z => z.unpair.1, (Primrec.fst.comp Primrec.unpair).to_comp, fun _ => Iff.rfl⟩
    exact h1.toManyOneRed.trans hcyl

/-- Every set `A` is many-one equivalent to its cylinder `cyl A`. -/
theorem manyOneEquiv_cyl (A : Set ℕ) : ManyOneEquiv A (cyl A) := by
  refine ⟨((cylinder_lemma A A).mp (ManyOneRed.refl A)).toManyOneRed, ?_⟩
  exact ⟨fun z => z.unpair.1, (Primrec.fst.comp Primrec.unpair).to_comp, fun _ => Iff.rfl⟩

/-- Two sets are many-one equivalent iff their cylinders are one-one equivalent. -/
theorem manyOneEquiv_iff_oneOneEquiv_cyl (A B : Set ℕ) :
    ManyOneEquiv A B ↔ OneOneEquiv (cyl A) (cyl B) := by
  constructor
  · rintro ⟨hAB, hBA⟩
    have h1 : ManyOneRed (cyl A) B := (manyOneEquiv_cyl A).2.trans hAB
    have h2 : ManyOneRed (cyl B) A := (manyOneEquiv_cyl B).2.trans hBA
    exact ⟨(cylinder_lemma _ _).mp h1, (cylinder_lemma _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    have hm : ManyOneEquiv (cyl A) (cyl B) := ⟨h1.toManyOneRed, h2.toManyOneRed⟩
    exact (manyOneEquiv_cyl A).trans (hm.trans (manyOneEquiv_cyl B).symm)

/-- **Cylinder Isomorphism Characterization:** `A ≡_m B` iff `cyl A` and `cyl B` are recursively
isomorphic. -/
theorem manyOneEquiv_iff_recIso_cyl (A B : Set ℕ) :
    ManyOneEquiv A B ↔ RecIso (cyl A) (cyl B) :=
  (manyOneEquiv_iff_oneOneEquiv_cyl A B).trans (myhill55_isomorphism_theorem (cyl A) (cyl B))

/-- **Padding Lemma:** there is a computable injective function `pad : ℕ → ℕ → ℕ` producing
infinitely many distinct indices for every r.e. set `W e`. -/
theorem exists_padding_fn :
    ∃ pad : ℕ → ℕ → ℕ, Computable₂ pad ∧
      Injective (fun p : ℕ × ℕ => pad p.1 p.2) ∧ ∀ e k, W (pad e k) = W e := by
  have hu : Partrec (fun z : ℕ => Code.eval (ofNat Code z.unpair.1.unpair.1) z.unpair.2) :=
    Code.eval_part.comp
      ((Computable.ofNat Code).comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp)
      (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨cu, hcu⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hu)
  refine ⟨fun e k => encode (Code.curry cu (Nat.pair e k)), ?_, ?_, fun e k => ?_⟩
  · exact Primrec.encode.to_comp.comp
      ((Code.primrec₂_curry.comp (Primrec.const cu) Primrec₂.natPair).to_comp)
  · intro ⟨e₁, k₁⟩ ⟨e₂, k₂⟩ h
    have hc : Code.curry cu (Nat.pair e₁ k₁) = Code.curry cu (Nat.pair e₂ k₂) :=
      Encodable.encode_injective h
    have hp : Nat.pair e₁ k₁ = Nat.pair e₂ k₂ := (Code.curry_inj hc).2
    have h1 : e₁ = e₂ := by
      have hu := congrArg (fun z => z.unpair.1) hp
      simpa [Nat.unpair_pair] using hu
    have h2 : k₁ = k₂ := by
      have hu := congrArg (fun z => z.unpair.2) hp
      simpa [Nat.unpair_pair] using hu
    subst h1; subst h2; rfl
  · ext x
    simp [W, hcu]

/-! ## Section 2: Injective Productive Functions & Productive ↔ Completely Productive -/

/-- Boolean list membership test on `List ℕ`, written as a `foldr` for primitive recursiveness. -/
def listMem (l : List ℕ) (x : ℕ) : Bool :=
  l.foldr (fun a acc => if a = x then true else acc) false

/-- `listMem l x = true` iff `x ∈ l`. -/
theorem listMem_eq_true_iff (l : List ℕ) (x : ℕ) : listMem l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [listMem]
  | cons a l ih =>
    simp only [listMem, List.foldr_cons, List.mem_cons]
    split_ifs with hax
    · subst hax; simp
    · change listMem l x = true ↔ x = a ∨ x ∈ l
      simp [ih, Ne.symm hax]

/-- `listMem` is primitive recursive. -/
theorem primrec₂_listMem : Primrec₂ listMem := by
  have heq : PrimrecPred (fun p : (List ℕ × ℕ) × (ℕ × Bool) => p.2.1 = p.1.2) :=
    (Primrec.eq (α := ℕ)).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have hstep : Primrec₂ (fun (a : List ℕ × ℕ) (ps : ℕ × Bool) =>
      if ps.1 = a.2 then true else ps.2) :=
    Primrec.ite heq (Primrec.const true) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const false) hstep

/-- Maximum element of a list of natural numbers (`0` on `[]`). -/
def listMax (l : List ℕ) : ℕ :=
  l.foldr (fun a b => a + (b - a)) 0

/-- Every element of `l` is at most `listMax l`. -/
theorem le_listMax_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [listMax, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have h := ih hx'
      change x ≤ l.foldr (fun a b => a + (b - a)) 0 at h
      omega

/-- `listMax l + 1` is strictly greater than every element of `l`, hence not in `l`. -/
theorem listMax_succ_not_mem (l : List ℕ) : listMax l + 1 ∉ l := fun h => by
  have := le_listMax_of_mem h
  omega

/-- `listMax` is primitive recursive. -/
theorem primrec_listMax : Primrec listMax := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (ab : ℕ × ℕ) => ab.1 + (ab.2 - ab.1)) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hstep

/-- Returns the first element of `cands` not occurring in `prev`, or `none` if all do. -/
def firstNotIn (cands prev : List ℕ) : Option ℕ :=
  cands.foldr (fun y acc => if listMem prev y then acc else some y) none

/-- If `firstNotIn cands prev = some y`, then `y ∈ cands` and `y ∉ prev`. -/
theorem firstNotIn_eq_some {cands prev : List ℕ} {y : ℕ}
    (h : firstNotIn cands prev = some y) : y ∈ cands ∧ y ∉ prev := by
  induction cands with
  | nil => simp [firstNotIn] at h
  | cons a as ih =>
    simp only [firstNotIn, List.foldr_cons] at h
    cases hm : listMem prev a with
    | true =>
      rw [hm] at h
      simp only [↓reduceIte] at h
      rcases ih h with ⟨has, hnp⟩
      exact ⟨List.mem_cons_of_mem _ has, hnp⟩
    | false =>
      rw [hm] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, fun hp => by rw [(listMem_eq_true_iff prev a).mpr hp] at hm; cases hm⟩

/-- If `firstNotIn cands prev = none`, then every element of `cands` lies in `prev`. -/
theorem firstNotIn_eq_none {cands prev : List ℕ} (h : firstNotIn cands prev = none) :
    ∀ y ∈ cands, y ∈ prev := by
  induction cands with
  | nil => intro y hy; simp at hy
  | cons a as ih =>
    simp only [firstNotIn, List.foldr_cons] at h
    cases hm : listMem prev a with
    | true =>
      rw [hm] at h
      simp only [↓reduceIte] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (listMem_eq_true_iff prev y).mp hm
      · exact ih h y hy'
    | false =>
      rw [hm] at h
      simp at h

/-- `firstNotIn` is primitive recursive. -/
theorem primrec₂_firstNotIn : Primrec₂ firstNotIn := by
  have hmem : Primrec (fun p : (List ℕ × List ℕ) × (ℕ × Option ℕ) => listMem p.1.2 p.2.1) :=
    primrec₂_listMem.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ (fun (a : List ℕ × List ℕ) (ps : ℕ × Option ℕ) =>
      cond (listMem a.2 ps.1) ps.2 (some ps.1)) :=
    (Primrec.cond hmem (Primrec.snd.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))).to₂
  refine (Primrec.list_foldr Primrec.fst (Primrec.const none) hstep).of_eq fun ⟨cands, prev⟩ => ?_
  simp only [firstNotIn]
  congr 1
  funext y acc
  cases listMem prev y <;> rfl

/-- Bounded list of `n` candidate productive witnesses `[p (c_{n-1}), ..., p (c_0)]` generated from
`e` via `prodChain ins p e`. -/
def prodCands (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (e : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => p (prodChain ins p e n) :: prodCands ins p e n

/-- Length of `prodCands ins p e n` is exactly `n`. -/
theorem prodCands_length (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (e n : ℕ) :
    (prodCands ins p e n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prodCands, ih]

/-- Membership characterization of `prodCands ins p e n`. -/
theorem mem_prodCands_iff (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (e n y : ℕ) :
    y ∈ prodCands ins p e n ↔ ∃ k < n, y = p (prodChain ins p e k) := by
  induction n with
  | zero => simp [prodCands]
  | succ n ih =>
    simp only [prodCands, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inr ⟨k, hlt, rfl⟩
      · exact Or.inl rfl

/-- When the witness sequence `k ↦ p (prodChain ins p e k)` is injective, `prodCands ins p e n`
has no duplicates. -/
theorem prodCands_nodup {ins : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {e : ℕ}
    (hinj : Injective (fun k => p (prodChain ins p e k))) (n : ℕ) :
    (prodCands ins p e n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih⟩
    rcases (mem_prodCands_iff ins p e n _).mp hmem with ⟨k, hk, heq⟩
    have hkn : n = k := hinj heq
    omega

/-- `prodCands ins p` is computable in `(e, n)` whenever `ins` and `p` are computable. -/
theorem computable_prodCands {ins : ℕ → ℕ → ℕ} {p : ℕ → ℕ}
    (hins : Computable₂ ins) (hp : Computable p) :
    Computable₂ (prodCands ins p) := by
  have hval : Computable (fun q : (ℕ × ℕ) × (ℕ × List ℕ) =>
      p (prodChain ins p q.1.1 q.2.1)) :=
    hp.comp ((prodChain_computable hins hp).comp
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hstep : Computable₂ (fun (a : ℕ × ℕ) (nl : ℕ × List ℕ) =>
      p (prodChain ins p a.1 nl.1) :: nl.2) :=
    (Primrec.list_cons.to_comp.comp hval (Computable.snd.comp Computable.snd)).to₂
  have hrec : Computable (fun q : ℕ × ℕ =>
      Nat.rec (motive := fun _ => List ℕ) []
        (fun n ih => p (prodChain ins p q.1 n) :: ih) q.2) :=
    Computable.nat_rec Computable.snd (Computable.const []) hstep
  refine hrec.of_eq fun ⟨e, n⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [prodCands, ih]

/-- One step of the injective productive function: pick the first element of `prodCands ins p e (e+1)`
not in `prev`, or fall back to `listMax prev + 1` if all `e + 1` candidates already lie in `prev`. -/
def injProdStep (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (e : ℕ) (prev : List ℕ) : ℕ :=
  match firstNotIn (prodCands ins p e (e + 1)) prev with
  | some y => y
  | none => listMax prev + 1

/-- History list of length `e` recording `[q (e - 1), ..., q 0]`. -/
def injProdHist (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => injProdStep ins p e (injProdHist ins p e) :: injProdHist ins p e

/-- Total injective productive function built from `ins` and `p`. -/
def injProdFn (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (e : ℕ) : ℕ :=
  injProdStep ins p e (injProdHist ins p e)

/-- `injProdHist ins p e` has length `e`. -/
theorem injProdHist_length (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (e : ℕ) :
    (injProdHist ins p e).length = e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [injProdHist, ih]

/-- Every earlier value `injProdFn ins p j` (`j < e`) belongs to `injProdHist ins p e`. -/
theorem mem_injProdHist_of_lt (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) {j e : ℕ} (hje : j < e) :
    injProdFn ins p j ∈ injProdHist ins p e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hje with hlt | rfl
    · exact List.mem_cons_of_mem _ (ih hlt)
    · exact List.mem_cons_self

/-- `injProdStep ins p e prev` never belongs to `prev`. -/
theorem injProdStep_not_mem (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (e : ℕ) (prev : List ℕ) :
    injProdStep ins p e prev ∉ prev := by
  unfold injProdStep
  cases h : firstNotIn (prodCands ins p e (e + 1)) prev with
  | some y => exact (firstNotIn_eq_some h).2
  | none => exact listMax_succ_not_mem prev

/-- `injProdFn ins p` is strictly injective for any `ins` and `p`. -/
theorem injProdFn_injective (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) :
    Injective (injProdFn ins p) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hin : injProdFn ins p i ∈ injProdHist ins p j := mem_injProdHist_of_lt ins p hlt
    rw [hij] at hin
    exact injProdStep_not_mem ins p j (injProdHist ins p j) hin
  · have hin : injProdFn ins p j ∈ injProdHist ins p i := mem_injProdHist_of_lt ins p hgt
    rw [← hij] at hin
    exact injProdStep_not_mem ins p i (injProdHist ins p i) hin

/-- `injProdFn ins p` is computable whenever `ins` and `p` are computable. -/
theorem computable_injProdFn {ins : ℕ → ℕ → ℕ} {p : ℕ → ℕ}
    (hins : Computable₂ ins) (hp : Computable p) :
    Computable (injProdFn ins p) := by
  have hcands : Computable (fun q : ℕ × List ℕ => prodCands ins p q.1 (q.1 + 1)) :=
    (computable_prodCands hins hp).comp
      Computable.fst (Primrec.succ.to_comp.comp Computable.fst)
  have hfirst : Computable (fun q : ℕ × List ℕ =>
      firstNotIn (prodCands ins p q.1 (q.1 + 1)) q.2) :=
    primrec₂_firstNotIn.to_comp.comp hcands Computable.snd
  have hstepFn : Computable₂ (injProdStep ins p) := by
    refine (Computable.option_casesOn hfirst
      (Primrec.succ.to_comp.comp (primrec_listMax.to_comp.comp Computable.snd))
      (Computable.snd (α := ℕ × List ℕ) (β := ℕ)).to₂).of_eq fun ⟨e, prev⟩ => ?_
    unfold injProdStep
    cases firstNotIn (prodCands ins p e (e + 1)) prev <;> rfl
  have hhistStep : Computable₂ (fun (_ : ℕ) (el : ℕ × List ℕ) =>
      injProdStep ins p el.1 el.2 :: el.2) :=
    (Primrec.list_cons.to_comp.comp
      (hstepFn.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  have hhist : Computable (injProdHist ins p) := by
    refine (Computable.nat_rec Computable.id (Computable.const []) hhistStep).of_eq fun e => ?_
    induction e with
    | zero => rfl
    | succ e ih =>
      change injProdStep ins p e
          (Nat.rec [] (fun x el => injProdStep ins p x el :: el) e) ::
          Nat.rec [] (fun x el => injProdStep ins p x el :: el) e =
        injProdHist ins p (e + 1)
      change Nat.rec [] (fun x el => injProdStep ins p x el :: el) e = injProdHist ins p e at ih
      rw [ih]
      rfl
  exact hstepFn.comp Computable.id hhist

/-- **Flagship Theorem 2a (Myhill 1955):** Every productive set admits a total computable
**injective** productive function. -/
theorem myhill55_productive_has_injective_fn {P : Set ℕ} (hP : IsProductive P) :
    ∃ q : ℕ → ℕ, IsProductiveFn P q ∧ Injective q := by
  rcases hP with ⟨p, hp⟩
  obtain ⟨ins, hins_comp, hins⟩ := exists_insert_code
  refine ⟨injProdFn ins p, ⟨computable_injProdFn hins_comp hp.1, fun e hsub => ?_⟩,
    injProdFn_injective ins p⟩
  have hspec := prodChain_spec hins hp hsub
  unfold injProdFn injProdStep
  cases h : firstNotIn (prodCands ins p e (e + 1)) (injProdHist ins p e) with
  | some y =>
    have hy := (firstNotIn_eq_some h).1
    rcases (mem_prodCands_iff ins p e (e + 1) y).mp hy with ⟨k, _, rfl⟩
    exact hspec.2.1 k
  | none =>
    have hsubList : ∀ y ∈ prodCands ins p e (e + 1), y ∈ injProdHist ins p e :=
      firstNotIn_eq_none h
    have hnd : (prodCands ins p e (e + 1)).Nodup := prodCands_nodup hspec.2.2 (e + 1)
    have hle := nodup_subset_length_le hnd hsubList
    rw [prodCands_length, injProdHist_length] at hle
    omega

/-- **Parameterized Kleene Recursion Theorem** with injective code map: for any partial recursive
`F : Code → ℕ → ℕ →. ℕ`, there is a computable injective `h : ℕ → ℕ` such that
`Code.eval (ofNat Code (h e)) x = F (ofNat Code (h e)) e x` for all `e, x`. -/
theorem parameterized_fixed_point {F : Code → ℕ → ℕ →. ℕ}
    (hF : Partrec (fun p : (Code × ℕ) × ℕ => F p.1.1 p.1.2 p.2)) :
    ∃ h : ℕ → ℕ, Computable h ∧ Injective h ∧
      ∀ e x, Code.eval (ofNat Code (h e)) x = F (ofNat Code (h e)) e x := by
  have hG : Partrec₂ (fun (a : Code) (z : ℕ) =>
      F (Code.curry a z.unpair.1) z.unpair.1 z.unpair.2) := by
    have harg : Computable (fun p : Code × ℕ =>
        ((Code.curry p.1 p.2.unpair.1, p.2.unpair.1), p.2.unpair.2)) :=
      ((Code.primrec₂_curry.to_comp.comp
          Computable.fst ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd)).pair
        ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd)).pair
        ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd)
    exact hF.comp harg
  obtain ⟨a, ha⟩ := Code.fixed_point₂ hG
  refine ⟨fun e => encode (Code.curry a e), ?_, ?_, fun e x => ?_⟩
  · exact Primrec.encode.to_comp.comp
      ((Code.primrec₂_curry.comp (Primrec.const a) Primrec.id).to_comp)
  · intro e₁ e₂ heq
    exact (Code.curry_inj (Encodable.encode_injective heq)).2
  · have h1 : ofNat Code (encode (Code.curry a e)) = Code.curry a e := ofNat_encode _
    rw [h1, Code.eval_curry, ha]
    dsimp only
    rw [Nat.unpair_pair]

/-- Every productive set admits a total computable **injective completely productive** function. -/
theorem myhill55_productive_has_injective_completely_productive_fn {P : Set ℕ}
    (hP : IsProductive P) :
    ∃ r : ℕ → ℕ, IsCompletelyProductiveFn P r ∧ Injective r := by
  obtain ⟨q, ⟨hq_comp, hq⟩, hq_inj⟩ := myhill55_productive_has_injective_fn hP
  let F : Code → ℕ → ℕ →. ℕ := fun c e x =>
    cond (decide (x = q (encode c))) (Code.eval (ofNat Code e) (q (encode c))) Part.none
  have hF : Partrec (fun p : (Code × ℕ) × ℕ => F p.1.1 p.1.2 p.2) := by
    have hqc : Computable (fun p : (Code × ℕ) × ℕ => q (encode p.1.1)) :=
      hq_comp.comp (Primrec.encode.to_comp.comp (Computable.fst.comp Computable.fst))
    have hcond : Computable (fun p : (Code × ℕ) × ℕ => decide (p.2 = q (encode p.1.1))) :=
      computable_nat_eq_decide.comp (Computable.snd.pair hqc)
    have heval : Partrec (fun p : (Code × ℕ) × ℕ =>
        Code.eval (ofNat Code p.1.2) (q (encode p.1.1))) :=
      Code.eval_part.comp
        ((Computable.ofNat Code).comp (Computable.snd.comp Computable.fst)) hqc
    exact Partrec.cond hcond heval Partrec.none
  obtain ⟨h, hh_comp, hh_inj, hh⟩ := parameterized_fixed_point hF
  have hWh : ∀ e x, x ∈ W (h e) ↔ x = q (h e) ∧ q (h e) ∈ W e := by
    intro e x
    simp only [mem_W_iff, hh, F, encode_ofNat]
    by_cases hxq : x = q (h e)
    · simp [hxq]
    · simp [hxq]
  refine ⟨fun e => q (h e), ⟨hq_comp.comp hh_comp, fun e => ?_⟩, hq_inj.comp hh_inj⟩
  constructor
  · intro hP_in hW_in
    have hsub : W (h e) ⊆ P := by
      intro x hx
      rcases (hWh e x).mp hx with ⟨rfl, _⟩
      exact hP_in
    have hwit := hq (h e) hsub
    exact hwit.2 ((hWh e (q (h e))).mpr ⟨rfl, hW_in⟩)
  · intro hW_out
    have hsub : W (h e) ⊆ P := by
      intro x hx
      exact absurd ((hWh e x).mp hx).2 hW_out
    exact (hq (h e) hsub).1

/-- **Flagship Theorem 2b (Myhill 1955):** A set `P : Set ℕ` is productive if and only if it is
completely productive. -/
theorem myhill55_productive_iff_completely_productive (P : Set ℕ) :
    IsProductive P ↔ IsCompletelyProductive P := by
  constructor
  · intro hP
    obtain ⟨r, hr, _⟩ := myhill55_productive_has_injective_completely_productive_fn hP
    exact ⟨r, hr⟩
  · exact IsCompletelyProductive.toProductive

/-! ## Section 3: Flagship Theorem 3 — Myhill's 5-Way Characterization of Creative Sets -/

/-- `C` is many-one complete (`m`-complete) for `RE` if `C` is r.e. and every r.e. set is many-one
reducible to `C`. -/
def IsMCompleteRE (C : Set ℕ) : Prop :=
  REPred C ∧ ∀ A : Set ℕ, REPred A → ManyOneRed A C

/-- `C` is one-one complete (`1`-complete) for `RE` if `C` is r.e. and every r.e. set is one-one
reducible to `C`. -/
def IsOneOneCompleteRE (C : Set ℕ) : Prop :=
  REPred C ∧ ∀ A : Set ℕ, REPred A → OneOneRed A C

/-- Every recursively enumerable set `A` is one-one reducible to the complement `Pᶜ` of any
productive set `P`. -/
theorem productive_oneOneRed_compl {P A : Set ℕ} (hP : IsProductive P) (hA : REPred A) :
    OneOneRed A Pᶜ := by
  obtain ⟨r, ⟨hr_comp, hr⟩, hr_inj⟩ := myhill55_productive_has_injective_completely_productive_fn hP
  obtain ⟨eA, heA⟩ := rePred_iff_exists_W.mp hA
  have hF : Nat.Partrec (fun z : ℕ => Code.eval (ofNat Code eA) z.unpair.1) :=
    Partrec.nat_iff.mp
      (Code.eval_part.comp (Computable.const (ofNat Code eA))
        (Primrec.fst.comp Primrec.unpair).to_comp)
  obtain ⟨cA, hcA⟩ := Code.exists_code.mp hF
  let s : ℕ → ℕ := fun x => encode (Code.curry cA x)
  have hs_comp : Computable s :=
    Primrec.encode.to_comp.comp
      ((Code.primrec₂_curry.comp (Primrec.const cA) Primrec.id).to_comp)
  have hs_inj : Injective s := fun x₁ x₂ h =>
    (Code.curry_inj (Encodable.encode_injective h)).2
  have hWs : ∀ x y, y ∈ W (s x) ↔ x ∈ A := fun x y => by
    rw [← heA]
    simp [s, W, hcA]
  refine ⟨fun x => r (s x), hr_comp.comp hs_comp, hr_inj.comp hs_inj, fun x => ?_⟩
  calc
    x ∈ A ↔ r (s x) ∈ W (s x) := (hWs x (r (s x))).symm
    _ ↔ r (s x) ∉ P := by
      have hcp := hr (s x)
      tauto
    _ ↔ r (s x) ∈ Pᶜ := Iff.rfl

/-- Every creative set is one-one complete for `RE`. -/
theorem IsCreative.toOneOneCompleteRE {C : Set ℕ} (hC : IsCreative C) :
    IsOneOneCompleteRE C := by
  refine ⟨hC.1, fun A hA => ?_⟩
  simpa [compl_compl] using productive_oneOneRed_compl hC.2 hA

/-- The diagonal halting set `K` is one-one complete for `RE`. -/
theorem halting_isOneOneCompleteRE : IsOneOneCompleteRE K :=
  myhill55_halting_is_creative.toOneOneCompleteRE

/-- Every `1`-complete r.e. set is one-one equivalent to `K`. -/
theorem IsOneOneCompleteRE.toOneOneEquiv_K {C : Set ℕ} (hC : IsOneOneCompleteRE C) :
    OneOneEquiv C K :=
  ⟨halting_isOneOneCompleteRE.2 C hC.1, hC.2 K K_re⟩

/-- Every set recursively isomorphic to `K` is `m`-complete for `RE`. -/
theorem RecIso.toMCompleteRE_of_K {C : Set ℕ} (hCK : RecIso C K) :
    IsMCompleteRE C := by
  have hm := hCK.toOneOneEquiv.toManyOneEquiv
  refine ⟨hm.1.rePred K_re, fun A hA => ?_⟩
  exact (halting_isOneOneCompleteRE.2 A hA).toManyOneRed.trans hm.2

/-- Every `m`-complete r.e. set is creative. -/
theorem IsMCompleteRE.toCreative {C : Set ℕ} (hC : IsMCompleteRE C) :
    IsCreative C :=
  ⟨hC.1, manyOneRed_preserves_productive (hC.2 K K_re).compl halting_compl_productive⟩

/-- **Flagship Theorem 3 — Myhill's Main Characterization of Creative Sets (Myhill 1955):**
For every `C : Set ℕ`, the five properties `IsCreative C`, `IsMCompleteRE C`,
`IsOneOneCompleteRE C`, `OneOneEquiv C K`, and `RecIso C K` are all equivalent. -/
theorem myhill55_creative_iff_complete (C : Set ℕ) :
    (IsCreative C ↔ IsMCompleteRE C) ∧
    (IsMCompleteRE C ↔ IsOneOneCompleteRE C) ∧
    (IsOneOneCompleteRE C ↔ OneOneEquiv C K) ∧
    (OneOneEquiv C K ↔ RecIso C K) := by
  have h13 : IsCreative C → IsOneOneCompleteRE C := IsCreative.toOneOneCompleteRE
  have h34 : IsOneOneCompleteRE C → OneOneEquiv C K := IsOneOneCompleteRE.toOneOneEquiv_K
  have h45 : OneOneEquiv C K → RecIso C K := (myhill55_isomorphism_theorem C K).mp
  have h52 : RecIso C K → IsMCompleteRE C := RecIso.toMCompleteRE_of_K
  have h21 : IsMCompleteRE C → IsCreative C := IsMCompleteRE.toCreative
  refine ⟨⟨fun h => h52 (h45 (h34 (h13 h))), h21⟩,
    ⟨fun h => h13 (h21 h), fun h => h52 (h45 (h34 h))⟩,
    ⟨h34, fun h => h13 (h21 (h52 (h45 h)))⟩,
    myhill55_isomorphism_theorem C K⟩

/-- A set is creative iff it is `m`-complete for `RE`. -/
theorem creative_iff_mCompleteRE (C : Set ℕ) : IsCreative C ↔ IsMCompleteRE C :=
  (myhill55_creative_iff_complete C).1

/-- A set is creative iff it is `1`-complete for `RE`. -/
theorem creative_iff_oneOneCompleteRE (C : Set ℕ) : IsCreative C ↔ IsOneOneCompleteRE C :=
  (myhill55_creative_iff_complete C).1.trans (myhill55_creative_iff_complete C).2.1

/-- A set is creative iff it is one-one equivalent to the halting set `K`. -/
theorem creative_iff_oneOneEquiv_K (C : Set ℕ) : IsCreative C ↔ OneOneEquiv C K :=
  (creative_iff_oneOneCompleteRE C).trans (myhill55_creative_iff_complete C).2.2.1

/-- Every creative set is recursively isomorphic to the halting set `K`, and conversely. -/
theorem creative_iff_recIso_K (C : Set ℕ) : IsCreative C ↔ RecIso C K :=
  (creative_iff_oneOneEquiv_K C).trans (myhill55_creative_iff_complete C).2.2.2

/-- Any two creative sets are recursively isomorphic to one another. -/
theorem creative_recIso_creative {C₁ C₂ : Set ℕ} (h1 : IsCreative C₁) (h2 : IsCreative C₂) :
    RecIso C₁ C₂ :=
  ((creative_iff_recIso_K C₁).mp h1).trans ((creative_iff_recIso_K C₂).mp h2).symm

/-! ## Section 4: Flagship Theorem 4 — Sharpness & Concrete Kernel-Verified Witnesses -/

/-- Sharpness 1a: `{0}` and `{0, 1}` are many-one equivalent (`{0} ≡_m {0, 1}`). -/
theorem manyOneEquiv_singleton_pair :
    ManyOneEquiv ({0} : Set ℕ) ({0, 1} : Set ℕ) := by
  constructor
  · refine ⟨fun x => if x = 0 then 0 else 2, ?_, fun x => ?_⟩
    · have hcond : Computable (fun x : ℕ => decide (x = 0)) :=
        computable_nat_eq_decide.comp (Computable.id.pair (Computable.const 0))
      refine (Computable.cond hcond (Computable.const 0) (Computable.const 2)).of_eq fun x => ?_
      simp
    · by_cases hx : x = 0 <;> simp [hx]
  · refine ⟨fun y => if y = 0 ∨ y = 1 then 0 else 1, ?_, fun y => ?_⟩
    · have h0 : Computable (fun y : ℕ => decide (y = 0)) :=
        computable_nat_eq_decide.comp (Computable.id.pair (Computable.const 0))
      have h1 : Computable (fun y : ℕ => decide (y = 1)) :=
        computable_nat_eq_decide.comp (Computable.id.pair (Computable.const 1))
      have hor : Computable (fun y : ℕ => decide (y = 0) || decide (y = 1)) :=
        Primrec.or.to_comp.comp h0 h1
      refine (Computable.cond hor (Computable.const 0) (Computable.const 1)).of_eq fun y => ?_
      by_cases hy0 : y = 0 <;> by_cases hy1 : y = 1 <;> simp [hy0, hy1]
    · by_cases hy0 : y = 0 <;> by_cases hy1 : y = 1 <;> simp [hy0, hy1]

/-- Sharpness 1b: `{0, 1}` is NOT one-one reducible to `{0}`, so `{0}` and `{0, 1}` are neither
one-one equivalent nor recursively isomorphic. -/
theorem not_oneOneRed_pair_singleton :
    ¬ OneOneRed ({0, 1} : Set ℕ) ({0} : Set ℕ) := by
  rintro ⟨g, _, hgi, hg⟩
  have h0 : g 0 = 0 := by simpa using (hg 0).mp (Or.inl rfl)
  have h1 : g 1 = 0 := by simpa using (hg 1).mp (Or.inr rfl)
  have h01 : (0 : ℕ) = 1 := hgi (h0.trans h1.symm)
  exact Nat.zero_ne_one h01

/-- `{0}` and `{0, 1}` are not one-one equivalent. -/
theorem not_oneOneEquiv_singleton_pair :
    ¬ OneOneEquiv ({0} : Set ℕ) ({0, 1} : Set ℕ) :=
  fun h => not_oneOneRed_pair_singleton h.2

/-- `{0}` and `{0, 1}` are not recursively isomorphic. -/
theorem not_recIso_singleton_pair :
    ¬ RecIso ({0} : Set ℕ) ({0, 1} : Set ℕ) :=
  fun h => not_oneOneEquiv_singleton_pair h.toOneOneEquiv

/-- Concrete kernel-verified execution trace of `stageMap (2 * ·) (2 * · + 1)` through stage 5,
verified purely by definitional reduction (`rfl`). -/
theorem stageMap_trace_dbl_odd :
    stageMap (fun x => 2 * x) (fun y => 2 * y + 1) 0 = [] ∧
    stageMap (fun x => 2 * x) (fun y => 2 * y + 1) 1 = [(0, 0)] ∧
    stageMap (fun x => 2 * x) (fun y => 2 * y + 1) 2 = [(0, 0)] ∧
    stageMap (fun x => 2 * x) (fun y => 2 * y + 1) 3 = [(1, 2), (0, 0)] ∧
    stageMap (fun x => 2 * x) (fun y => 2 * y + 1) 4 = [(3, 1), (1, 2), (0, 0)] ∧
    stageMap (fun x => 2 * x) (fun y => 2 * y + 1) 5 = [(2, 4), (3, 1), (1, 2), (0, 0)] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete kernel-verified trace of `stageMap (2 * ·) id` at stage 4, exercising a nontrivial
multi-step chain chase (`y = 1 ↦ g(1) = 1 ↦ L(1) = 2 ↦ g(2) = 2 ∉ dom L`). -/
theorem stageMap_trace_chain_hop :
    stageMap (fun x => 2 * x) id 3 = [(1, 2), (0, 0)] ∧
    stageMap (fun x => 2 * x) id 4 = [(2, 1), (1, 2), (0, 0)] ∧
    myhillToFun (fun x => 2 * x) id 0 = 0 ∧
    myhillToFun (fun x => 2 * x) id 1 = 2 ∧
    myhillToFun (fun x => 2 * x) id 2 = 1 ∧
    myhillInvFun (fun x => 2 * x) id 1 = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Flagship Theorem 4 (`myhill55_sharpness_and_witnesses`):**
Combines the sharp `ManyOneEquiv` vs. `OneOneEquiv`/`RecIso` separation on `{0}` vs. `{0, 1}`,
the Cylinder Lemma & cylinder isomorphism characterization, and concrete kernel-verified execution
traces of `stageMap` (proved purely by `rfl`). -/
theorem myhill55_sharpness_and_witnesses :
    (ManyOneEquiv ({0} : Set ℕ) ({0, 1} : Set ℕ) ∧
      ¬ OneOneEquiv ({0} : Set ℕ) ({0, 1} : Set ℕ) ∧
      ¬ RecIso ({0} : Set ℕ) ({0, 1} : Set ℕ)) ∧
    (∀ X A : Set ℕ, ManyOneRed X A ↔ OneOneRed X (cyl A)) ∧
    (∀ A B : Set ℕ, ManyOneEquiv A B ↔ RecIso (cyl A) (cyl B)) ∧
    (stageMap (fun x => 2 * x) (fun y => 2 * y + 1) 5 = [(2, 4), (3, 1), (1, 2), (0, 0)] ∧
      stageMap (fun x => 2 * x) id 4 = [(2, 1), (1, 2), (0, 0)]) :=
  ⟨⟨manyOneEquiv_singleton_pair, not_oneOneEquiv_singleton_pair, not_recIso_singleton_pair⟩,
   cylinder_lemma,
   manyOneEquiv_iff_recIso_cyl,
   ⟨rfl, rfl⟩⟩

end PNP.Myhill55
