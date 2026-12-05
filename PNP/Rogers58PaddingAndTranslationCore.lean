/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rogers58AcceptableNumberingCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Rogers (`1958`) Padding Lemma, Injective Translation Upgrade, & Representation-Invariance

Constructs the core recursion-theoretic machinery inside any acceptable programming system
`φ : Numbering` following Hartley Rogers Jr., *"Gödel numberings of partial recursive functions"*,
*Journal of Symbolic Logic* 23(3):331–341 (1958) (`doi:10.2307/2964292`).

## Main Results

- **Parametric Kleene Second Recursion Theorem & Rogers' Fixed-Point Theorem**
  (`rogers58_parametric_kleene_recursion`, `rogers58_kleene_recursion_theorem`,
  `rogers58_parametric_fixed_point`, `rogers58_fixed_point`): proven directly from the
  `AcceptableNumbering` axioms (`HasUniversalEval`, `CoversPartrec`, `HasSmn`) in arbitrary
  acceptable numberings.
- **Flagship Lemma 1 — Rogers' Padding Lemma** (`rogers58_exists_next_index`,
  `rogers58_padding_lemma`, `rogers58_padding_infinitely_many_indices`): every acceptable
  numbering `φ` admits a total computable strictly-increasing (hence injective) padding function
  `pad : ℕ → ℕ → ℕ` with `e + k ≤ pad e k` and `φ (pad e k) = φ e`, obtained constructively via
  the parametric recursion theorem and finite pigeonhole search (`boundedSearchGt`).
- **Flagship Lemma 2 — Injective Translation Upgrade**
  (`rogers58_translatable_to_strictMono_translation`, `rogers58_translatable_to_injTranslatable`,
  `rogers58_acceptable_injBiTranslatable`): any computable translation `t : φ ≤ ψ` into an
  acceptable numbering `ψ` upgrades constructively to a strictly increasing (hence injective)
  computable translation `t' : φ ≤_1 ψ`.
- **Representation-Invariance of Rice's Theorem & Halting Undecidability**
  (`rogers58_rice_theorem`, `rogers58_rice_index_set`, `rogers58_halting_undecidable`,
  `rogers58_diag_halting_re`, `rogers58_diag_halting_undecidable`): Rice (1953) and halting
  undecidability hold universally in every acceptable programming system `φ`.
- **Concrete Code Padding (`stdCodePad`)**: explicit syntax-level padding on `Nat.Partrec.Code`
  for kernel-verified witnesses.
-/

namespace PNP.Rogers58

open Denumerable Encodable

/-! ## Section 1: Parametric Kleene Recursion & Fixed-Point Theorems in Any Acceptable Numbering -/

/-- **Parametric Kleene Second Recursion Theorem** in any acceptable programming system `φ`:
for any partial recursive family `F : ℕ → ℕ → ℕ →. ℕ` (taking parameter `p`, self-index `z`,
and input `x`), there exists a total computable `r : ℕ → ℕ` such that `φ (r p) = F p (r p)` for
all `p`. -/
theorem rogers58_parametric_kleene_recursion {φ : Numbering} (hφ : AcceptableNumbering φ)
    {F : ℕ → ℕ → ℕ →. ℕ}
    (hF : Partrec (fun q : (ℕ × ℕ) × ℕ => F q.1.1 q.1.2 q.2)) :
    ∃ r : ℕ → ℕ, Computable r ∧ ∀ p : ℕ, φ (r p) = F p (r p) := by
  rcases hφ.has_smn with ⟨s, hs, hseq⟩
  let G : ℕ →. ℕ := fun q =>
    F q.unpair.1.unpair.2 (s q.unpair.1.unpair.1 q.unpair.1) q.unpair.2
  have hG : Partrec G := by
    have hq1 : Computable (fun q : ℕ => q.unpair.1) :=
      Computable.fst.comp Computable.unpair
    have hd : Computable (fun q : ℕ => q.unpair.1.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp hq1)
    have hp : Computable (fun q : ℕ => q.unpair.1.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp hq1)
    have hx : Computable (fun q : ℕ => q.unpair.2) :=
      Computable.snd.comp Computable.unpair
    have hz : Computable (fun q : ℕ => s q.unpair.1.unpair.1 q.unpair.1) :=
      hs.comp hd hq1
    exact hF.comp ((hp.pair hz).pair hx)
  rcases hφ.covers_partrec G hG with ⟨u, hu⟩
  refine ⟨fun p => s u (Nat.pair u p), ?_, ?_⟩
  · exact hs.comp (Computable.const u)
      (Primrec₂.natPair.to_comp.comp (Computable.const u) Computable.id)
  · intro p
    funext x
    rw [hseq, hu]
    simp [G]

/-- **Kleene's Second Recursion Theorem** in any acceptable programming system `φ`:
for every `Partrec₂ F : ℕ → ℕ →. ℕ`, there is an index `e` with `φ e = F e`. -/
theorem rogers58_kleene_recursion_theorem {φ : Numbering} (hφ : AcceptableNumbering φ)
    {F : ℕ → ℕ →. ℕ} (hF : Partrec₂ F) :
    ∃ e : ℕ, φ e = F e := by
  have hF' : Partrec (fun q : (ℕ × ℕ) × ℕ => (fun _ z x => F z x) q.1.1 q.1.2 q.2) :=
    hF.comp (Computable.snd.comp Computable.fst) Computable.snd
  rcases rogers58_parametric_kleene_recursion hφ (F := fun _ z x => F z x) hF' with ⟨r, _, hr⟩
  exact ⟨r 0, hr 0⟩

/-- **Parametric Rogers Fixed-Point Theorem** in any acceptable programming system `φ`:
for every computable `f : ℕ → ℕ → ℕ`, there is a computable `r : ℕ → ℕ` such that
`φ (f p (r p)) = φ (r p)` for all `p`. -/
theorem rogers58_parametric_fixed_point {φ : Numbering} (hφ : AcceptableNumbering φ)
    {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ r : ℕ → ℕ, Computable r ∧ ∀ p : ℕ, φ (f p (r p)) = φ (r p) := by
  have hF : Partrec (fun q : (ℕ × ℕ) × ℕ => (fun p z x => φ (f p z) x) q.1.1 q.1.2 q.2) :=
    hφ.universal_eval.comp (hf.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)) Computable.snd
  rcases rogers58_parametric_kleene_recursion hφ (F := fun p z x => φ (f p z) x) hF with
    ⟨r, hr_comp, hr⟩
  exact ⟨r, hr_comp, fun p => (hr p).symm⟩

/-- **Rogers' Fixed-Point Theorem** in any acceptable programming system `φ`:
every total computable index transformer `f : ℕ → ℕ` has a semantic fixed point `e` with
`φ (f e) = φ e`. -/
theorem rogers58_fixed_point {φ : Numbering} (hφ : AcceptableNumbering φ)
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e : ℕ, φ (f e) = φ e := by
  have hf₂ : Computable₂ (fun (_ : ℕ) (z : ℕ) => f z) := (hf.comp Computable.snd).to₂
  rcases rogers58_parametric_fixed_point hφ hf₂ with ⟨r, _, hr⟩
  exact ⟨r 0, hr 0⟩

/-! ## Section 2: Flagship Lemma 1 — Rogers' Padding Lemma -/

/-- Bounded linear search over `k ∈ {0, ..., m}` returning the first value `r e b k` strictly
greater than `b`, or `none` if none exists up to `m`. -/
def boundedSearchGt (r : ℕ → ℕ → ℕ → ℕ) (e b : ℕ) : ℕ → Option ℕ
  | 0 => if b < r e b 0 then some (r e b 0) else none
  | m + 1 =>
    match boundedSearchGt r e b m with
    | some v => some v
    | none => if b < r e b (m + 1) then some (r e b (m + 1)) else none

/-- Any value returned by `boundedSearchGt r e b m` is `r e b k` for some `k ≤ m` and strictly
exceeds `b`. -/
theorem boundedSearchGt_spec (r : ℕ → ℕ → ℕ → ℕ) (e b : ℕ) :
    ∀ {m v : ℕ}, boundedSearchGt r e b m = some v → ∃ k ≤ m, v = r e b k ∧ b < v
  | 0, v, h => by
    dsimp only [boundedSearchGt] at h
    split_ifs at h with hlt
    · injection h with hv
      exact ⟨0, le_rfl, hv.symm, hv ▸ hlt⟩
  | m + 1, v, h => by
    dsimp only [boundedSearchGt] at h
    cases hprev : boundedSearchGt r e b m with
    | some w =>
      rw [hprev] at h
      injection h with hvw
      rcases boundedSearchGt_spec r e b hprev with ⟨k, hkm, rfl, hlt⟩
      exact ⟨k, Nat.le_succ_of_le hkm, hvw.symm, hvw ▸ hlt⟩
    | none =>
      rw [hprev] at h
      split_ifs at h with hlt
      · injection h with hv
        exact ⟨m + 1, le_rfl, hv.symm, hv ▸ hlt⟩

/-- If some `k ≤ m` satisfies `b < r e b k`, then `boundedSearchGt r e b m` returns `some v`. -/
theorem boundedSearchGt_isSome (r : ℕ → ℕ → ℕ → ℕ) (e b : ℕ) :
    ∀ {m : ℕ}, (∃ k ≤ m, b < r e b k) → ∃ v : ℕ, boundedSearchGt r e b m = some v
  | 0, ⟨k, hk, hlt⟩ => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨r e b 0, by simp [boundedSearchGt, hlt]⟩
  | m + 1, ⟨k, hk, hlt⟩ => by
    dsimp only [boundedSearchGt]
    cases hprev : boundedSearchGt r e b m with
    | some w => exact ⟨w, rfl⟩
    | none =>
      rcases Nat.lt_or_eq_of_le hk with hltm | rfl
      · rcases boundedSearchGt_isSome r e b ⟨k, Nat.lt_succ_iff.mp hltm, hlt⟩ with ⟨w, hw⟩
        rw [hw] at hprev
        cases hprev
      · exact ⟨r e b (m + 1), by simp [hlt]⟩

/-- `boundedSearchGt r` is computable whenever `r` is computable in its three arguments. -/
theorem computable_boundedSearchGt {r : ℕ → ℕ → ℕ → ℕ}
    (hr : Computable (fun q : (ℕ × ℕ) × ℕ => r q.1.1 q.1.2 q.2)) :
    Computable (fun q : (ℕ × ℕ) × ℕ => boundedSearchGt r q.1.1 q.1.2 q.2) := by
  have hlt_dec : Computable (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
    Primrec.nat_lt.computablePred.decide
  have hbase : Computable (fun eb : ℕ × ℕ =>
      if eb.2 < r eb.1 eb.2 0 then some (r eb.1 eb.2 0) else none) := by
    have hr0 : Computable (fun eb : ℕ × ℕ => r eb.1 eb.2 0) :=
      hr.comp (Computable.id.pair (Computable.const 0))
    have hc : Computable (fun eb : ℕ × ℕ => decide (eb.2 < r eb.1 eb.2 0)) :=
      (hlt_dec.comp (Computable.snd.pair hr0)).of_eq fun _ => rfl
    refine (Computable.cond hc (Computable.option_some.comp hr0)
      (Computable.const none)).of_eq fun eb => ?_
    by_cases h : eb.2 < r eb.1 eb.2 0 <;> simp [h]
  have hstep : Computable₂ (fun (eb : ℕ × ℕ) (mih : ℕ × Option ℕ) =>
      match mih.2 with
      | some v => some v
      | none => if eb.2 < r eb.1 eb.2 (mih.1 + 1) then some (r eb.1 eb.2 (mih.1 + 1)) else none) := by
    let proj : ((ℕ × ℕ) × (ℕ × Option ℕ)) → ((ℕ × ℕ) × ℕ) := fun p => (p.1, p.2.1 + 1)
    have hproj : Computable proj :=
      Computable.fst.pair (Computable.succ.comp (Computable.fst.comp Computable.snd))
    have hrm1 : Computable (fun p : (ℕ × ℕ) × (ℕ × Option ℕ) => r p.1.1 p.1.2 (p.2.1 + 1)) :=
      (hr.comp hproj).of_eq fun _ => rfl
    have hnone_br : Computable (fun p : (ℕ × ℕ) × (ℕ × Option ℕ) =>
        if p.1.2 < r p.1.1 p.1.2 (p.2.1 + 1) then some (r p.1.1 p.1.2 (p.2.1 + 1)) else none) := by
      have harg : Computable (fun p : (ℕ × ℕ) × (ℕ × Option ℕ) =>
          (p.1.2, r p.1.1 p.1.2 (p.2.1 + 1))) :=
        (Computable.snd.comp Computable.fst).pair hrm1
      have hc : Computable (fun p : (ℕ × ℕ) × (ℕ × Option ℕ) =>
          decide (p.1.2 < r p.1.1 p.1.2 (p.2.1 + 1))) :=
        (hlt_dec.comp harg).of_eq fun _ => rfl
      refine (Computable.cond hc (Computable.option_some.comp hrm1)
        (Computable.const none)).of_eq fun p => ?_
      by_cases h : p.1.2 < r p.1.1 p.1.2 (p.2.1 + 1) <;> simp [h]
    have hoc := Computable.option_casesOn (Computable.snd.comp Computable.snd) hnone_br
      (Computable.option_some.comp Computable.snd).to₂
    refine hoc.of_eq fun ⟨⟨_, _⟩, ⟨_, o⟩⟩ => ?_
    cases o <;> rfl
  have hrec := Computable.nat_rec Computable.snd (hbase.comp Computable.fst)
    (hstep.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  refine hrec.of_eq fun ⟨⟨e, b⟩, m⟩ => ?_
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [boundedSearchGt] at ih ⊢
    rw [ih]

/-- **Effective Next-Index Lemma:** Every acceptable programming system `φ` admits a total
computable function `nextIdx : ℕ → ℕ → ℕ` producing, for any index `e` and threshold `b`, a
strictly larger equivalent index `nextIdx e b > b` with `φ (nextIdx e b) = φ e`. -/
theorem rogers58_exists_next_index {φ : Numbering} (hφ : AcceptableNumbering φ) :
    ∃ nextIdx : ℕ → ℕ → ℕ, Computable₂ nextIdx ∧
      ∀ e b : ℕ, b < nextIdx e b ∧ φ (nextIdx e b) = φ e := by
  let F : ℕ → ℕ → ℕ →. ℕ := fun p z x =>
    if z ≤ p.unpair.1.unpair.2 then Part.some p.unpair.2 else φ p.unpair.1.unpair.1 x
  have hF : Partrec (fun q : (ℕ × ℕ) × ℕ => F q.1.1 q.1.2 q.2) := by
    have hle_dec : Computable (fun ab : ℕ × ℕ => decide (ab.1 ≤ ab.2)) :=
      Primrec.nat_le.computablePred.decide
    have he : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1.unpair.1.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp
        (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst))))
    have hb : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1.unpair.1.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp
        (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst))))
    have hk : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst))
    have hz : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) :=
      Computable.snd.comp Computable.fst
    have hc : Computable (fun q : (ℕ × ℕ) × ℕ => decide (q.1.2 ≤ q.1.1.unpair.1.unpair.2)) :=
      (hle_dec.comp (hz.pair hb)).of_eq fun _ => rfl
    have hthen : Partrec (fun q : (ℕ × ℕ) × ℕ => Part.some q.1.1.unpair.2) := hk.partrec
    have helse : Partrec (fun q : (ℕ × ℕ) × ℕ => φ q.1.1.unpair.1.unpair.1 q.2) :=
      hφ.universal_eval.comp he Computable.snd
    refine (Partrec.cond hc hthen helse).of_eq fun q => ?_
    dsimp only [F]
    by_cases h : q.1.2 ≤ q.1.1.unpair.1.unpair.2 <;> simp [h]
  rcases rogers58_parametric_kleene_recursion hφ hF with ⟨r0, hr0_comp, hr0⟩
  let r : ℕ → ℕ → ℕ → ℕ := fun e b k => r0 (Nat.pair (Nat.pair e b) k)
  have hr_comp : Computable (fun q : (ℕ × ℕ) × ℕ => r q.1.1 q.1.2 q.2) :=
    hr0_comp.comp (Primrec₂.natPair.to_comp.comp
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))
      Computable.snd)
  have hr_eq : ∀ e b k x : ℕ,
      φ (r e b k) x = if r e b k ≤ b then Part.some k else φ e x := by
    intro e b k x
    have h1 := congrFun (hr0 (Nat.pair (Nat.pair e b) k)) x
    simpa [r, F] using h1
  have hex_gt : ∀ e b : ℕ, ∃ k ≤ b + 1, b < r e b k := by
    intro e b
    by_contra hnone
    push Not at hnone
    let S : Finset ℕ := Finset.range (b + 2)
    let T : Finset ℕ := Finset.range (b + 1)
    have hsub : S.image (fun k => r e b k) ⊆ T := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      have hk' : k ≤ b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hnone k hk'))
    have hinj : Set.InjOn (fun k => r e b k) S := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have hk₁' : k₁ ≤ b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      have hk₂' : k₂ ≤ b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      have hle₁ : r e b k₁ ≤ b := hnone k₁ hk₁'
      have hle₂ : r e b k₂ ≤ b := hnone k₂ hk₂'
      have hφ₁ : φ (r e b k₁) 0 = Part.some k₁ := by
        rw [hr_eq e b k₁ 0]
        simp [hle₁]
      have hφ₂ : φ (r e b k₂) 0 = Part.some k₂ := by
        rw [hr_eq e b k₂ 0]
        simp [hle₂]
      rw [heq] at hφ₁
      exact Part.some_inj.mp (hφ₁.symm.trans hφ₂)
    have hcard : b + 2 ≤ b + 1 := by
      calc
        b + 2 = S.card := (Finset.card_range (b + 2)).symm
        _ = (S.image (fun k => r e b k)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ T.card := Finset.card_le_card hsub
        _ = b + 1 := Finset.card_range (b + 1)
    omega
  let nextIdx : ℕ → ℕ → ℕ := fun e b => (boundedSearchGt r e b (b + 1)).getD 0
  have hnext_comp : Computable₂ nextIdx := by
    have hbs : Computable (fun eb : ℕ × ℕ => boundedSearchGt r eb.1 eb.2 (eb.2 + 1)) :=
      (computable_boundedSearchGt hr_comp).comp
        (Computable.id.pair (Computable.succ.comp Computable.snd))
    exact (Computable.option_getD hbs (Computable.const 0)).to₂
  refine ⟨nextIdx, hnext_comp, fun e b => ?_⟩
  rcases boundedSearchGt_isSome r e b (hex_gt e b) with ⟨v, hv⟩
  rcases boundedSearchGt_spec r e b hv with ⟨k, _, rfl, hlt⟩
  have hval : nextIdx e b = r e b k := by simp [nextIdx, hv]
  rw [hval]
  refine ⟨hlt, ?_⟩
  funext x
  rw [hr_eq e b k x]
  simp [Nat.not_le.mpr hlt]

/-- Iterates a next-index generator `nextIdx` starting from `e`: `iterNextIdx nextIdx e 0 = e`
and `iterNextIdx nextIdx e (k + 1) = nextIdx e (iterNextIdx nextIdx e k)`. -/
def iterNextIdx (nextIdx : ℕ → ℕ → ℕ) (e : ℕ) : ℕ → ℕ
  | 0 => e
  | k + 1 => nextIdx e (iterNextIdx nextIdx e k)

/-- `iterNextIdx nextIdx` is computable whenever `nextIdx` is `Computable₂`. -/
theorem computable₂_iterNextIdx {nextIdx : ℕ → ℕ → ℕ} (hn : Computable₂ nextIdx) :
    Computable₂ (iterNextIdx nextIdx) := by
  have hrec := Computable.nat_rec (α := ℕ × ℕ) Computable.snd Computable.fst
    (hn.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun ⟨e, k⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [iterNextIdx] at ih ⊢
    rw [ih]

/-- **Flagship Lemma 1 — Rogers' Padding Lemma (`rogers58_padding_lemma`):**
Every acceptable programming system `φ` admits a total computable padding function
`pad : ℕ → ℕ → ℕ` that is strictly increasing in its second argument, satisfies `e + k ≤ pad e k`,
and preserves semantics `φ (pad e k) = φ e` for all `e, k`. -/
theorem rogers58_padding_lemma {φ : Numbering} (hφ : AcceptableNumbering φ) :
    ∃ pad : ℕ → ℕ → ℕ,
      Computable₂ pad ∧
      (∀ e : ℕ, StrictMono (pad e)) ∧
      (∀ e k : ℕ, e + k ≤ pad e k) ∧
      (∀ e k : ℕ, φ (pad e k) = φ e) := by
  rcases rogers58_exists_next_index hφ with ⟨nextIdx, hcomp, hspec⟩
  refine ⟨iterNextIdx nextIdx, computable₂_iterNextIdx hcomp, ?_, ?_, ?_⟩
  · intro e
    exact strictMono_nat_of_lt_succ fun k => (hspec e (iterNextIdx nextIdx e k)).1
  · intro e k
    induction k with
    | zero => simp [iterNextIdx]
    | succ k ih =>
      have hlt : iterNextIdx nextIdx e k < nextIdx e (iterNextIdx nextIdx e k) :=
        (hspec e (iterNextIdx nextIdx e k)).1
      dsimp only [iterNextIdx]
      omega
  · intro e k
    cases k with
    | zero => rfl
    | succ k => exact (hspec e (iterNextIdx nextIdx e k)).2

/-- Every index `e` in an acceptable programming system `φ` has infinitely many semantically
equivalent indices (`{i | φ i = φ e}.Infinite`). -/
theorem rogers58_padding_infinitely_many_indices {φ : Numbering} (hφ : AcceptableNumbering φ)
    (e : ℕ) : {i : ℕ | φ i = φ e}.Infinite := by
  rcases rogers58_padding_lemma hφ with ⟨pad, _, hmono, _, heq⟩
  refine Set.infinite_of_injective_forall_mem (hmono e).injective ?_
  intro k
  exact heq e k

/-- Every unary partial computable function has infinitely many indices in any acceptable
programming system `φ`. -/
theorem rogers58_every_partrec_has_infinitely_many_indices {φ : Numbering}
    (hφ : AcceptableNumbering φ) {f : ℕ →. ℕ} (hf : Partrec f) :
    {i : ℕ | φ i = f}.Infinite := by
  rcases hφ.covers_partrec f hf with ⟨e, rfl⟩
  exact rogers58_padding_infinitely_many_indices hφ e

/-! ## Section 3: Flagship Lemma 2 — Injective Translation Upgrade -/

/-- Builds a strictly increasing translation from a compiler `t` and a next-index generator
`nextIdx` in the target numbering. -/
def strictMonoTranslate (t : ℕ → ℕ) (nextIdx : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => t 0
  | e + 1 => nextIdx (t (e + 1)) (strictMonoTranslate t nextIdx e)

/-- `strictMonoTranslate t nextIdx` is computable whenever `t` is computable and `nextIdx` is
`Computable₂`. -/
theorem computable_strictMonoTranslate {t : ℕ → ℕ} {nextIdx : ℕ → ℕ → ℕ}
    (ht : Computable t) (hn : Computable₂ nextIdx) :
    Computable (strictMonoTranslate t nextIdx) := by
  have hrec := Computable.nat_rec (α := ℕ) Computable.id (Computable.const (t 0))
    (hn.comp (ht.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun e => ?_
  induction e with
  | zero => rfl
  | succ e ih =>
    dsimp only [id, strictMonoTranslate] at ih ⊢
    rw [ih]

/-- **Strictly-Increasing Translation Upgrade:** Any computable translation `φ ≤ ψ` into an
acceptable numbering `ψ` upgrades constructively to a strictly increasing computable translation
`t' : ℕ → ℕ` with `φ e = ψ (t' e)`. -/
theorem rogers58_translatable_to_strictMono_translation {φ ψ : Numbering}
    (ht : Translatable φ ψ) (hψ : AcceptableNumbering ψ) :
    ∃ t' : ℕ → ℕ, Computable t' ∧ StrictMono t' ∧ ∀ e : ℕ, φ e = ψ (t' e) := by
  rcases ht with ⟨t, ht_comp, hteq⟩
  rcases rogers58_exists_next_index hψ with ⟨nextIdx, hn_comp, hnspec⟩
  refine ⟨strictMonoTranslate t nextIdx,
    computable_strictMonoTranslate ht_comp hn_comp, ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ fun e =>
      (hnspec (t (e + 1)) (strictMonoTranslate t nextIdx e)).1
  · intro e
    cases e with
    | zero => exact hteq 0
    | succ e =>
      dsimp only [strictMonoTranslate]
      rw [(hnspec (t (e + 1)) (strictMonoTranslate t nextIdx e)).2]
      exact hteq (e + 1)

/-- **Flagship Lemma 2 — Injective Translation Upgrade (`rogers58_translatable_to_injTranslatable`):**
Every computable translation into an acceptable numbering `ψ` can be constructively upgraded to
an injective (`1–1`) computable translation. -/
theorem rogers58_translatable_to_injTranslatable {φ ψ : Numbering}
    (ht : Translatable φ ψ) (hψ : AcceptableNumbering ψ) : InjTranslatable φ ψ := by
  rcases rogers58_translatable_to_strictMono_translation ht hψ with ⟨t', ht'_comp, hmono, heq⟩
  exact ⟨t', ht'_comp, hmono.injective, heq⟩

/-- Any two acceptable programming systems possess mutual injective (`1–1`) computable translations. -/
theorem rogers58_acceptable_injBiTranslatable {φ ψ : Numbering}
    (hφ : AcceptableNumbering φ) (hψ : AcceptableNumbering ψ) : InjBiTranslatable φ ψ := by
  have hbi := acceptable_biTranslatable_of_acceptable hφ hψ
  exact ⟨rogers58_translatable_to_injTranslatable hbi.1 hψ,
    rogers58_translatable_to_injTranslatable hbi.2 hφ⟩

/-! ## Section 4: Representation-Invariance of Rice's Theorem & Halting Undecidability -/

/-- **Rice's Theorem (1953) in Arbitrary Acceptable Numberings (`rogers58_rice_theorem`):**
In any acceptable programming system `φ`, no non-trivial extensional property `P` of unary
partial computable functions is decidable from indices. -/
theorem rogers58_rice_theorem {φ : Numbering} (hφ : AcceptableNumbering φ)
    (P : Set (ℕ →. ℕ)) (hdec : ComputablePred fun e => φ e ∈ P)
    {f g : ℕ →. ℕ} (hf : Partrec f) (hg : Partrec g) (hfP : f ∈ P) : g ∈ P := by
  rcases hdec with ⟨hinst, hcomp⟩
  let F : ℕ → ℕ →. ℕ := fun e x => cond (decide (φ e ∈ P)) (g x) (f x)
  have hF : Partrec₂ F :=
    (Partrec.cond (hcomp.comp Computable.fst)
      (hg.comp Computable.snd) (hf.comp Computable.snd)).to₂
  rcases rogers58_kleene_recursion_theorem hφ hF with ⟨e, he⟩
  by_cases hmem : φ e ∈ P
  · have hge : φ e = g := by
      funext x
      have hx := congrFun he x
      simpa [F, hmem] using hx
    exact hge ▸ hmem
  · have hfe : φ e = f := by
      funext x
      have hx := congrFun he x
      simpa [F, hmem] using hx
    exact False.elim (hmem (hfe ▸ hfP))

/-- **Index-Set Form of Rice's Theorem** in any acceptable numbering `φ`:
an extensional index set `A ⊆ ℕ` is computable if and only if `A = ∅` or `A = Set.univ`. -/
theorem rogers58_rice_index_set {φ : Numbering} (hφ : AcceptableNumbering φ)
    (A : Set ℕ) (hext : ∀ e₁ e₂ : ℕ, φ e₁ = φ e₂ → (e₁ ∈ A ↔ e₂ ∈ A)) :
    ComputablePred (fun e => e ∈ A) ↔ A = ∅ ∨ A = Set.univ := by
  have hA : ∀ e : ℕ, e ∈ A ↔ φ e ∈ φ '' A := fun e =>
    ⟨Set.mem_image_of_mem φ, fun ⟨e', he', hEq⟩ => (hext e e' hEq.symm).mpr he'⟩
  constructor
  · intro hdec
    refine or_iff_not_imp_left.mpr fun hne => ?_
    rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨e₀, he₀⟩
    refine Set.eq_univ_of_forall fun e => ?_
    have hpart₀ : Partrec (φ e₀) := hφ.universal_eval.comp (Computable.const e₀) Computable.id
    have hpart : Partrec (φ e) := hφ.universal_eval.comp (Computable.const e) Computable.id
    exact (hA e).mpr (rogers58_rice_theorem hφ (φ '' A) (hdec.of_eq hA) hpart₀ hpart
      ((hA e₀).mp he₀))
  · rintro (rfl | rfl)
    · exact ComputablePred.computable_iff.mpr
        ⟨fun _ => false, Computable.const false, by funext _; simp⟩
    · exact ComputablePred.computable_iff.mpr
        ⟨fun _ => true, Computable.const true, by funext _; simp⟩

/-- **Halting Undecidability at Input `n`** in any acceptable numbering `φ`. -/
theorem rogers58_halting_undecidable {φ : Numbering} (hφ : AcceptableNumbering φ) (n : ℕ) :
    ¬ ComputablePred fun e => (φ e n).Dom := by
  intro hdec
  have hnone : Partrec (fun _ : ℕ => (Part.none : Part ℕ)) := Partrec.none
  have hzero : Partrec (fun _ : ℕ => Part.some 0) := (Computable.const 0).partrec
  have hdom : (Part.none : Part ℕ).Dom :=
    rogers58_rice_theorem hφ {f | (f n).Dom} hdec hzero hnone trivial
  exact Part.not_none_dom hdom

/-- The diagonal halting set `{e | (φ e e).Dom}` is recursively enumerable in every acceptable
numbering `φ`. -/
theorem rogers58_diag_halting_re {φ : Numbering} (hφ : AcceptableNumbering φ) :
    REPred fun e => (φ e e).Dom :=
  (hφ.universal_eval.comp Computable.id Computable.id).dom_re

/-- **Diagonal Halting Undecidability** in any acceptable numbering `φ`:
`{e | (φ e e).Dom}` is not computable. -/
theorem rogers58_diag_halting_undecidable {φ : Numbering} (hφ : AcceptableNumbering φ) :
    ¬ ComputablePred fun e => (φ e e).Dom := by
  intro hdec
  rcases hdec with ⟨hinst, hcomp⟩
  let diag : ℕ →. ℕ := fun e => cond (decide (φ e e).Dom) Part.none (Part.some 0)
  have hdiag : Partrec diag :=
    Partrec.cond hcomp Partrec.none (Computable.const 0).partrec
  rcases hφ.covers_partrec diag hdiag with ⟨e, he⟩
  have hee := congrFun he e
  by_cases h : (φ e e).Dom
  · have hnone : φ e e = Part.none := by simpa [diag, h] using hee
    rw [hnone] at h
    exact Part.not_none_dom h
  · have hsome : φ e e = Part.some 0 := by simpa [diag, h] using hee
    exact h (hsome ▸ Part.some_dom 0)

/-! ## Section 5: Concrete Syntax-Level Padding Witness on `Nat.Partrec.Code` -/

/-- Explicit syntactic padding on `Nat.Partrec.Code`: wraps a code `c` in `k` nested
compositions with `Nat.Partrec.Code.id`. -/
def stdCodePad (c : Nat.Partrec.Code) : ℕ → Nat.Partrec.Code
  | 0 => c
  | k + 1 => Nat.Partrec.Code.comp Nat.Partrec.Code.id (stdCodePad c k)

/-- Syntactic `stdCodePad` preserves code evaluation identically for all `k`. -/
theorem stdCodePad_eval (c : Nat.Partrec.Code) :
    ∀ k : ℕ, Nat.Partrec.Code.eval (stdCodePad c k) = Nat.Partrec.Code.eval c
  | 0 => rfl
  | k + 1 => by
    funext x
    refine Part.ext fun y => ?_
    change y ∈ Part.bind (Nat.Partrec.Code.eval (stdCodePad c k) x)
      (fun z => Nat.Partrec.Code.eval Nat.Partrec.Code.id z) ↔ y ∈ Nat.Partrec.Code.eval c x
    rw [stdCodePad_eval c k, Part.mem_bind_iff]
    simp [Nat.Partrec.Code.eval_id]

/-- The Gödel numbers `encode (stdCodePad c k)` are strictly increasing in `k`. -/
theorem stdCodePad_encode_strictMono (c : Nat.Partrec.Code) :
    StrictMono (fun k : ℕ => encode (stdCodePad c k)) :=
  strictMono_nat_of_lt_succ fun k =>
    (Nat.Partrec.Code.encode_lt_comp Nat.Partrec.Code.id (stdCodePad c k)).2

end PNP.Rogers58
