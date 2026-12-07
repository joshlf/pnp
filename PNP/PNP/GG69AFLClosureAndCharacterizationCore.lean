/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GG69TrioAndTransducerCore
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# AFL Closure, Principal Generators, and Substitution Composition (GGH 1969 Core)

This module proves the core structural theorems of Abstract Family of Languages theory from
Seymour Ginsburg, Sheila Greibach, and John Hopcroft (*Studies in abstract families of
languages*, *Memoirs of the American Mathematical Society* 87, 1969,
`doi:10.1090/memo/0087`):

## Main Results

1. **Flagship Theorem 1 (AFL Closure Theorem — Ginsburg–Greibach 1969):**
   - `fullTrio_union_plus_implies_concat`: Every Full Trio closed under binary union and
     positive Kleene closure `langPlus` is automatically closed under concatenation via
     fresh endmarker/separator homomorphic tagging (`α ⊕ Fin 2`).
   - `reg_subset_fullTrio` and `reg_subset_fullAFL`: Every nontrivial Full Trio (and hence
     every nontrivial Full AFL) contains all regular languages over finite alphabets.
   - `fullTrio_union_plus_nontrivial_implies_fullAFL`: Every nontrivial Full Trio closed
     under union and `langPlus` is a Full AFL (also closed under concatenation and `∗`).
   - `fullTrio_closed_regular_subst` / `fullAFL_closed_regular_subst`: Every Full Trio and
     Full AFL is closed under all regular substitutions (via a direct `a`-transducer
     realization `regularSubstTransducer`).
   - `fullTrio_closed_gsm` / `fullAFL_closed_gsm`: Every Full Trio and Full AFL is closed
     under all deterministic GSM mappings.
2. **Transducer Normalization & Composition (`aTransducer_comp`):**
   - `normalizeOut` (at most 1 output symbol per transition) and `normalizeIn` (at most 1
     input symbol per transition), together with `Run.split_append` for input-normalized
     transducers.
   - `aTransducer_comp`: Finite-state `a`-transductions are closed under composition.
3. **Flagship Theorem 2 (Principal Full Trio / Principal AFL Generator Theorem):**
   - `principalFullTrio` (`M(L₀)`) and `principalFullAFL` (`ℳ̂(L₀)`), the least Full Trio
     and least Full AFL containing a generator language `L₀`.
   - `principalFullTrio_eq_aTransducerImages`: Over finite alphabets,
     `principalFullTrio L₀ = { M.transduce L₀ | M is an a-transducer }`.
4. **Exact AFL Substitution Composition Theorem (`substFamily_isFullAFL`):**
   - `substFamily ℒ₁ ℒ₂`: the substitution closure `Subst(ℒ₁, ℒ₂)` of `ℒ₁` by `ℒ₂`.
   - `substFamily_isFullAFL`: If `ℒ₁` and `ℒ₂` are Full AFLs with `ℒ₁` and `ℒ₂` nontrivial,
     then `substFamily ℒ₁ ℒ₂` is a Full AFL (proved using a 3-state quotient-inverse-hom
     `a`-transducer and a cut-state alignment invariant).
-/

namespace PNP.GG69AFLClosureAndCharacterizationCore

open scoped Computability
open PNP.GG69TrioAndTransducerCore

/-! ## Section 1: Flagship Theorem 1 — AFL Closure, Regular Containment, Substitutions & GSMs -/

-- Helper DFA recognizing words of the form `(w.map Sum.inl) ++ [Sum.inr k]` over `α ⊕ Fin 2`.
private def taggedEndDFA (α : Type) (k : Fin 2) : DFA (α ⊕ Fin 2) (Fin 3) where
  step := fun q s => match q.1, s with
    | 0, Sum.inl _ => ⟨0, by omega⟩
    | 0, Sum.inr j => if j = k then ⟨1, by omega⟩ else ⟨2, by omega⟩
    | _, _ => ⟨2, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨1, by omega⟩}

-- Dead state `2` in `taggedEndDFA` is absorbing.
private theorem taggedEndDFA_dead (α : Type) (k : Fin 2) (w : List (α ⊕ Fin 2)) :
    (taggedEndDFA α k).evalFrom ⟨2, by omega⟩ w = ⟨2, by omega⟩ := by
  induction w with
  | nil => rfl
  | cons s ws ih => exact ih

-- State `1` in `taggedEndDFA` transitions to dead state `2` on any symbol.
private theorem taggedEndDFA_after_accept (α : Type) (k : Fin 2)
    (s : α ⊕ Fin 2) (w : List (α ⊕ Fin 2)) :
    (taggedEndDFA α k).evalFrom ⟨1, by omega⟩ (s :: w) = ⟨2, by omega⟩ :=
  taggedEndDFA_dead α k w

-- Exact language accepted by `taggedEndDFA α k`.
private theorem taggedEndDFA_accepts (α : Type) (k : Fin 2) (w : List (α ⊕ Fin 2)) :
    w ∈ (taggedEndDFA α k).accepts ↔ ∃ u : List α, w = u.map Sum.inl ++ [Sum.inr k] := by
  change (taggedEndDFA α k).evalFrom ⟨0, by omega⟩ w = ⟨1, by omega⟩ ↔ _
  induction w with
  | nil =>
    simp only [DFA.evalFrom_nil, Fin.mk.injEq, Nat.zero_ne_one, false_iff, not_exists]
    intro u hu
    have hlen := congr_arg List.length hu
    simp at hlen
  | cons s ws ih =>
    rw [DFA.evalFrom_cons]
    cases s with
    | inl a =>
      have hstep : (taggedEndDFA α k).step ⟨0, by omega⟩ (Sum.inl a) = ⟨0, by omega⟩ := rfl
      rw [hstep, ih]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨a :: u, rfl⟩
      · rintro ⟨u, hu⟩
        cases u with
        | nil => simp at hu
        | cons b us =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hu
          exact ⟨us, hu.2⟩
    | inr j =>
      by_cases hj : j = k
      · subst hj
        have hstep : (taggedEndDFA α j).step ⟨0, by omega⟩ (Sum.inr j) = ⟨1, by omega⟩ := by
          simp [taggedEndDFA]
        rw [hstep]
        cases ws with
        | nil =>
          simp only [DFA.evalFrom_nil, true_iff]
          exact ⟨[], rfl⟩
        | cons s' ws' =>
          rw [taggedEndDFA_after_accept]
          simp only [Fin.mk.injEq, OfNat.ofNat_ne_one, false_iff, not_exists]
          intro u hu
          cases u with
          | nil => simp at hu
          | cons _ _ => simp at hu
      · have hstep : (taggedEndDFA α k).step ⟨0, by omega⟩ (Sum.inr j) = ⟨2, by omega⟩ := by
          simp [taggedEndDFA, hj]
        rw [hstep, taggedEndDFA_dead]
        simp only [Fin.mk.injEq, OfNat.ofNat_ne_one, false_iff, not_exists]
        intro u hu
        cases u with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, Sum.inr.injEq] at hu
          exact hj hu.1
        | cons _ _ => simp at hu

-- Count of `Sum.inr` marker symbols in a word over `α ⊕ Fin 2`.
private def countMarkers {α : Type} : List (α ⊕ Fin 2) → ℕ
  | [] => 0
  | Sum.inl _ :: ws => countMarkers ws
  | Sum.inr _ :: ws => countMarkers ws + 1

private theorem countMarkers_append {α : Type} (u v : List (α ⊕ Fin 2)) :
    countMarkers (u ++ v) = countMarkers u + countMarkers v := by
  induction u with
  | nil => simp [countMarkers]
  | cons s us ih =>
    cases s with
    | inl _ => simp [countMarkers, ih]
    | inr _ => simp [countMarkers, ih]; omega

private theorem countMarkers_map_inl {α : Type} (u : List α) :
    countMarkers (u.map Sum.inl) = 0 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

-- Helper: words of the form `u.map inl ++ [inr k]` end with `inr k` and have marker count 1.
private theorem countMarkers_tagged {α : Type} (u : List α) (k : Fin 2) :
    countMarkers (u.map Sum.inl ++ [Sum.inr k]) = 1 := by
  rw [countMarkers_append, countMarkers_map_inl]
  rfl

-- Helper: `homWord` erasing markers recovers `u` from `u.map Sum.inl ++ [Sum.inr k]`.
private theorem dropMarkers_tagged {α : Type} (u : List α) (k : Fin 2) :
    homWord (fun s : α ⊕ Fin 2 => match s with | Sum.inl a => [a] | Sum.inr _ => [])
      (u.map Sum.inl ++ [Sum.inr k]) = u := by
  rw [homWord_append, homWord_singleton]
  simp only [List.append_nil]
  induction u with
  | nil => rfl
  | cons a us ih => simp [ih]

/-- **Flagship Theorem 1a (Ginsburg–Greibach Concatenation Closure from Trio + Union + `+`):**
Every Full Trio `ℱ` closed under binary union and positive Kleene closure `langPlus` is
automatically closed under language concatenation `L₁ * L₂`, via fresh endmarker tagging
`K₁ = { u#₀ | u ∈ L₁ }`, `K₂ = { v#₁ | v ∈ L₂ }`, intersecting `(K₁ + K₂)⁺` with
`R₀ * R₁`, and erasing `#₀, #₁`. -/
theorem fullTrio_union_plus_implies_concat {ℱ : LangFamily}
    (hFT : IsFullTrio ℱ)
    (hUnion : ∀ {α : Type} [Fintype α] (L₁ L₂ : Language α), ℱ L₁ → ℱ L₂ → ℱ (L₁ + L₂))
    (hPlus : ∀ {α : Type} [Fintype α] (L : Language α), ℱ L → ℱ (langPlus L)) :
    ∀ {α : Type} [Fintype α] (L₁ L₂ : Language α), ℱ L₁ → ℱ L₂ → ℱ (L₁ * L₂) := by
  intro α _ L₁ L₂ hL₁ hL₂
  let hDrop : α ⊕ Fin 2 → List α := fun s =>
    match s with
    | Sum.inl a => [a]
    | Sum.inr _ => []
  let R₀ : Language (α ⊕ Fin 2) := (taggedEndDFA α 0).accepts
  let R₁ : Language (α ⊕ Fin 2) := (taggedEndDFA α 1).accepts
  have hR₀ : R₀.IsRegular := ⟨Fin 3, inferInstance, taggedEndDFA α 0, rfl⟩
  have hR₁ : R₁.IsRegular := ⟨Fin 3, inferInstance, taggedEndDFA α 1, rfl⟩
  have hR₀₁ : (R₀ * R₁).IsRegular := isRegular_mul hR₀ hR₁
  let K₁ : Language (α ⊕ Fin 2) := invHom hDrop L₁ ⊓ R₀
  let K₂ : Language (α ⊕ Fin 2) := invHom hDrop L₂ ⊓ R₁
  have hK₁ : ℱ K₁ := hFT.closed_interReg _ R₀ (hFT.closed_invHom hDrop L₁ hL₁) hR₀
  have hK₂ : ℱ K₂ := hFT.closed_interReg _ R₁ (hFT.closed_invHom hDrop L₂ hL₂) hR₁
  have hStep : ℱ (homImg hDrop (langPlus (K₁ + K₂) ⊓ (R₀ * R₁))) :=
    hFT.closed_hom hDrop _
      (hFT.closed_interReg _ (R₀ * R₁) (hPlus _ (hUnion K₁ K₂ hK₁ hK₂)) hR₀₁)
  suffices heq : homImg hDrop (langPlus (K₁ + K₂) ⊓ (R₀ * R₁)) = L₁ * L₂ by
    rwa [← heq]
  ext z
  simp only [mem_homImg, Language.mem_inf, Language.mem_mul]
  constructor
  · rintro ⟨w, ⟨hwPlus, hwR⟩, rfl⟩
    obtain ⟨S, hSne, rfl, hS⟩ := mem_langPlus.mp hwPlus
    obtain ⟨p, hpR₀, q, hqR₁, hpq⟩ := hwR
    obtain ⟨u₀, rfl⟩ := (taggedEndDFA_accepts α 0 p).mp hpR₀
    obtain ⟨v₀, rfl⟩ := (taggedEndDFA_accepts α 1 q).mp hqR₁
    have hlen_each : ∀ y ∈ S, countMarkers y = 1 := by
      intro y hy
      rcases hS y hy with ⟨_, hyR₀⟩ | ⟨_, hyR₁⟩
      · obtain ⟨u, rfl⟩ := (taggedEndDFA_accepts α 0 y).mp hyR₀
        exact countMarkers_tagged u 0
      · obtain ⟨v, rfl⟩ := (taggedEndDFA_accepts α 1 y).mp hyR₁
        exact countMarkers_tagged v 1
    have hcount_flat : ∀ (T : List (List (α ⊕ Fin 2))),
        (∀ y ∈ T, countMarkers y = 1) → countMarkers T.flatten = T.length := by
      intro T hT
      induction T with
      | nil => rfl
      | cons y ys ih =>
        rw [List.flatten_cons, countMarkers_append, hT y List.mem_cons_self,
          ih (fun t ht => hT t (List.mem_cons_of_mem y ht)), List.length_cons]
        omega
    have hcnt : S.length = 2 := by
      have h1 := hcount_flat S hlen_each
      rw [← hpq, countMarkers_append, countMarkers_tagged, countMarkers_tagged] at h1
      omega
    rcases S with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨_, _⟩⟩⟩
    · simp at hcnt
    · simp at hcnt
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hpq ⊢
      have hs₁ := hS s₁ List.mem_cons_self
      have hs₂ := hS s₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      -- Every word in `K₁ ∪ K₂` is `(u.map inl) ++ [inr k]`.
      have htag : ∀ s, s ∈ K₁ + K₂ → ∃ (u : List α) (k : Fin 2),
          s = u.map Sum.inl ++ [Sum.inr k] ∧ (k = 0 → u ∈ L₁) ∧ (k = 1 → u ∈ L₂) := by
        intro s hs
        rcases hs with ⟨hsin, hsR₀⟩ | ⟨hsin, hsR₁⟩
        · obtain ⟨u, rfl⟩ := (taggedEndDFA_accepts α 0 s).mp hsR₀
          refine ⟨u, 0, rfl, fun _ => ?_, fun h => by simp at h⟩
          have hmem : homWord hDrop (u.map Sum.inl ++ [Sum.inr 0]) ∈ L₁ := hsin
          rwa [dropMarkers_tagged] at hmem
        · obtain ⟨u, rfl⟩ := (taggedEndDFA_accepts α 1 s).mp hsR₁
          refine ⟨u, 1, rfl, fun h => by simp at h, fun _ => ?_⟩
          have hmem : homWord hDrop (u.map Sum.inl ++ [Sum.inr 1]) ∈ L₂ := hsin
          rwa [dropMarkers_tagged] at hmem
      obtain ⟨u₁, k₁, rfl, hk₁0, _⟩ := htag s₁ hs₁
      obtain ⟨u₂, k₂, rfl, _, hk₂1⟩ := htag s₂ hs₂
      -- Splitting at the first marker identifies `u₁ = u₀`, `k₁ = 0`, `u₂ = v₀`, `k₂ = 1`.
      have hsplit : ∀ (a₁ a₂ : List α) (m₁ m₂ : Fin 2) (t₁ t₂ : List (α ⊕ Fin 2)),
          a₁.map Sum.inl ++ [Sum.inr m₁] ++ t₁ = a₂.map Sum.inl ++ [Sum.inr m₂] ++ t₂ →
            a₁ = a₂ ∧ m₁ = m₂ ∧ t₁ = t₂ := by
        intro a₁
        induction a₁ with
        | nil =>
          intro a₂ m₁ m₂ t₁ t₂ heq
          cases a₂ with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.singleton_append,
              List.cons.injEq, Sum.inr.injEq] at heq
            exact ⟨rfl, heq.1, heq.2⟩
          | cons b bs => simp at heq
        | cons a as ih =>
          intro a₂ m₁ m₂ t₁ t₂ heq
          cases a₂ with
          | nil => simp at heq
          | cons b bs =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at heq
            obtain ⟨rfl, rfl, rfl⟩ := ih bs m₁ m₂ t₁ t₂ heq.2
            exact ⟨by rw [heq.1], rfl, rfl⟩
      have heq1 := hsplit u₀ u₁ 0 k₁ (v₀.map Sum.inl ++ [Sum.inr 1])
        (u₂.map Sum.inl ++ [Sum.inr k₂]) (by simpa [List.append_assoc] using hpq)
      obtain ⟨rfl, hk₁_eq, htail⟩ := heq1
      have heq2 := hsplit v₀ u₂ 1 k₂ [] [] (by simpa using htail)
      obtain ⟨rfl, hk₂_eq, _⟩ := heq2
      refine ⟨u₀, hk₁0 hk₁_eq.symm, v₀, hk₂1 hk₂_eq.symm, ?_⟩
      rw [homWord_append, dropMarkers_tagged, dropMarkers_tagged]
    · simp at hcnt
  · rintro ⟨u, hu, v, hv, rfl⟩
    let w₁ : List (α ⊕ Fin 2) := u.map Sum.inl ++ [Sum.inr 0]
    let w₂ : List (α ⊕ Fin 2) := v.map Sum.inl ++ [Sum.inr 1]
    have hw₁K₁ : w₁ ∈ K₁ := by
      refine ⟨?_, (taggedEndDFA_accepts α 0 w₁).mpr ⟨u, rfl⟩⟩
      change homWord hDrop w₁ ∈ L₁
      rwa [dropMarkers_tagged]
    have hw₂K₂ : w₂ ∈ K₂ := by
      refine ⟨?_, (taggedEndDFA_accepts α 1 w₂).mpr ⟨v, rfl⟩⟩
      change homWord hDrop w₂ ∈ L₂
      rwa [dropMarkers_tagged]
    refine ⟨w₁ ++ w₂, ⟨?_, ?_⟩, ?_⟩
    · exact append_mem_langPlus (subset_langPlus (Or.inl hw₁K₁)) (subset_langPlus (Or.inr hw₂K₂))
    · exact ⟨w₁, (taggedEndDFA_accepts α 0 w₁).mpr ⟨u, rfl⟩,
        w₂, (taggedEndDFA_accepts α 1 w₂).mpr ⟨v, rfl⟩, rfl⟩
    · rw [homWord_append, dropMarkers_tagged, dropMarkers_tagged]

/-- **Regular Containment Theorem for Full Trios (`reg_subset_fullTrio`):**
Every nontrivial Full Trio contains ALL regular languages over finite alphabets. -/
theorem reg_subset_fullTrio {ℱ : LangFamily}
    (hFT : IsFullTrio ℱ) (hnt : IsNontrivialFamily ℱ) :
    ∀ {β : Type} [Fintype β] (R : Language β), R.IsRegular → ℱ R := by
  obtain ⟨α, hfinα, L, w, hL, hw⟩ := hnt
  let hErase : α → List Empty := fun _ => []
  have hErase_nil : ∀ z : List α, homWord hErase z = [] := by
    intro z; induction z with | nil => rfl | cons _ _ ih => exact ih
  have hOne : homImg hErase L = (1 : Language Empty) := by
    ext y
    simp only [mem_homImg, Language.mem_one]
    constructor
    · rintro ⟨x, _, rfl⟩; exact hErase_nil x
    · rintro rfl; exact ⟨w, hw, hErase_nil w⟩
  have hFOne : ℱ (1 : Language Empty) := by
    rw [← hOne]
    exact hFT.closed_hom hErase L hL
  intro β _ R hR
  let hToEmpty : β → List Empty := fun _ => []
  have hToEmpty_nil : ∀ z : List β, homWord hToEmpty z = [] := by
    intro z; induction z with | nil => rfl | cons _ _ ih => exact ih
  have hUniv : invHom hToEmpty (1 : Language Empty) = (Set.univ : Language β) := by
    ext x
    change homWord hToEmpty x = [] ↔ x ∈ (Set.univ : Set (List β))
    simp [hToEmpty_nil]
  have hFUniv : ℱ (Set.univ : Language β) := by
    rw [← hUniv]
    exact hFT.closed_invHom hToEmpty (1 : Language Empty) hFOne
  have hInf : (Set.univ : Language β) ⊓ R = R := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  rw [← hInf]
  exact hFT.closed_interReg (Set.univ : Language β) R hFUniv hR

/-- **Regular Containment Theorem for Full AFLs (`reg_subset_fullAFL`):**
Every nontrivial Full AFL contains ALL regular languages over finite alphabets. -/
theorem reg_subset_fullAFL {ℱ : LangFamily}
    (hAFL : IsFullAFL ℱ) (hnt : IsNontrivialFamily ℱ) :
    ∀ {β : Type} [Fintype β] (R : Language β), R.IsRegular → ℱ R :=
  reg_subset_fullTrio hAFL.toIsFullTrio hnt

/-- **Flagship Theorem 1b (Ginsburg–Greibach Full AFL Characterization):**
Every nontrivial Full Trio closed under binary union and positive Kleene closure `langPlus`
is automatically a Full AFL (closed under concatenation AND full Kleene star `∗`). -/
theorem fullTrio_union_plus_nontrivial_implies_fullAFL {ℱ : LangFamily}
    (hFT : IsFullTrio ℱ)
    (hUnion : ∀ {α : Type} [Fintype α] (L₁ L₂ : Language α), ℱ L₁ → ℱ L₂ → ℱ (L₁ + L₂))
    (hPlus : ∀ {α : Type} [Fintype α] (L : Language α), ℱ L → ℱ (langPlus L))
    (hnt : IsNontrivialFamily ℱ) :
    IsFullAFL ℱ where
  toIsFullTrio := hFT
  closed_union := hUnion
  closed_concat := fullTrio_union_plus_implies_concat hFT hUnion hPlus
  closed_kstar := by
    intro α _ L hL
    rw [kstar_eq_one_add_langPlus]
    exact hUnion 1 (langPlus L) (reg_subset_fullTrio hFT hnt 1 (isRegular_one α)) (hPlus L hL)

/-! ### Substitutions and Regular Substitution Closure -/

/-- Language substitution applied to a single word: `substWord σ [] = 1` and
`substWord σ (a :: w) = σ a * substWord σ w`. -/
def substWord {α β : Type} (σ : α → Language β) : List α → Language β
  | [] => 1
  | a :: w => σ a * substWord σ w

/-- Language substitution applied to a language: `substLang σ L = ⋃ w ∈ L, substWord σ w`. -/
def substLang {α β : Type} (σ : α → Language β) (L : Language α) : Language β :=
  { y | ∃ w ∈ L, y ∈ substWord σ w }

/-- A substitution `σ : α → Language β` is regular if every symbol maps to a regular language. -/
def IsRegularSubst {α β : Type} (σ : α → Language β) : Prop :=
  ∀ a : α, (σ a).IsRegular

/-- Membership characterization of `substLang`. -/
@[simp]
theorem mem_substLang {α β : Type} (σ : α → Language β) (L : Language α) (y : List β) :
    y ∈ substLang σ L ↔ ∃ w ∈ L, y ∈ substWord σ w := Iff.rfl

/-- `substWord` is multiplicative on word concatenation. -/
theorem substWord_append {α β : Type} (σ : α → Language β) (u v : List α) :
    substWord σ (u ++ v) = substWord σ u * substWord σ v := by
  induction u with
  | nil => simp [substWord]
  | cons a us ih => simp [substWord, ih, mul_assoc]

/-- `substWord σ [a] = σ a`. -/
@[simp]
theorem substWord_singleton {α β : Type} (σ : α → Language β) (a : α) :
    substWord σ [a] = σ a := by
  simp [substWord]

/-- `substWord` on a flattened list of words equals the concatenation of substituted words. -/
theorem mem_substWord_flatten {α β : Type} (σ : α → Language β) (ws : List (List α))
    (y : List β) :
    y ∈ substWord σ ws.flatten ↔
      ∃ ys : List (List β), ∃ hlen : ys.length = ws.length, y = ys.flatten ∧
        ∀ i : Fin ws.length, ys.get ⟨i.1, by rw [hlen]; exact i.isLt⟩ ∈ substWord σ (ws.get i) := by
  induction ws generalizing y with
  | nil =>
    simp only [List.flatten_nil, substWord, Language.mem_one, List.length_nil]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨ys, hlen, rfl, _⟩
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons w ws ih =>
    rw [List.flatten_cons, substWord_append, Language.mem_mul]
    constructor
    · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      obtain ⟨ys, hlen, rfl, hys⟩ := (ih y₂).mp hy₂
      refine ⟨y₁ :: ys, by simp [hlen], rfl, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => simpa using hy₁
      | succ j => simpa using hys j
    · rintro ⟨ys, hlen, rfl, hys⟩
      cases ys with
      | nil => simp at hlen
      | cons y₁ ys' =>
        have hlen' : ys'.length = ws.length := by simpa using hlen
        refine ⟨y₁, by simpa using hys ⟨0, Nat.zero_lt_succ _⟩, ys'.flatten, ?_, rfl⟩
        exact (ih ys'.flatten).mpr ⟨ys', hlen', rfl, fun j => by
          simpa using hys j.succ⟩

/-- Explicit finite-state `a`-transducer realizing a regular substitution `σ : α → Language β`
given a family of finite DFAs `D a` recognizing `σ a`. -/
noncomputable def regularSubstTransducer {α β : Type} [Fintype α] [Fintype β]
    (Q : α → Type) [∀ a, Fintype (Q a)] (D : ∀ a, DFA β (Q a)) :
    ATransducer α β := by
  classical
  let State := Option (Σ a : α, Q a)
  let enterTrans : List (ATransition State α β) :=
    (Finset.univ : Finset α).toList.map (fun a => ⟨none, [a], [], some ⟨a, (D a).start⟩⟩)
  let stepTrans : List (ATransition State α β) :=
    ((Finset.univ : Finset (Σ a : α, Q a)) ×ˢ (Finset.univ : Finset β)).toList.map
      (fun qb => ⟨some qb.1, [], [qb.2], some ⟨qb.1.1, (D qb.1.1).step qb.1.2 qb.2⟩⟩)
  let exitTrans : List (ATransition State α β) :=
    ((Finset.univ : Finset (Σ a : α, Q a)).filter (fun aq => aq.2 ∈ (D aq.1).accept)).toList.map
      (fun aq => ⟨some aq, [], [], none⟩)
  exact
    { Q := State
      start := none
      accept := fun s => s.isNone
      trans := enterTrans ++ stepTrans ++ exitTrans }

/-- Correctness of `regularSubstTransducer`: its transduction equals `substLang (fun a => (D a).accepts)`. -/
theorem regularSubstTransducer_transduce {α β : Type} [Fintype α] [Fintype β]
    (Q : α → Type) [∀ a, Fintype (Q a)] (D : ∀ a, DFA β (Q a)) (L : Language α) :
    (regularSubstTransducer Q D).transduce L = substLang (fun a => (D a).accepts) L := by
  classical
  let M := regularSubstTransducer Q D
  have hmem_enter : ∀ a : α,
      (⟨none, [a], [], some ⟨a, (D a).start⟩⟩ : ATransition M.Q α β) ∈ M.trans := by
    intro a
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
  have hmem_step : ∀ (a : α) (q : Q a) (b : β),
      (⟨some ⟨a, q⟩, [], [b], some ⟨a, (D a).step q b⟩⟩ : ATransition M.Q α β) ∈ M.trans := by
    intro a q b
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_map.mpr ⟨(⟨a, q⟩, b), Finset.mem_toList.mpr
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩), rfl⟩
  have hmem_exit : ∀ (a : α) (q : Q a), q ∈ (D a).accept →
      (⟨some ⟨a, q⟩, [], [], none⟩ : ATransition M.Q α β) ∈ M.trans := by
    intro a q hq
    refine List.mem_append_right _ ?_
    exact List.mem_map.mpr ⟨⟨a, q⟩, Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩), rfl⟩
  -- Soundness: characterize runs ending at `none` from any state `s`.
  have hsound : ∀ (s t : M.Q) (u : List α) (v : List β), M.Run s t u v → t = none →
      match s with
      | none => v ∈ substWord (fun a => (D a).accepts) u
      | some ⟨a, q⟩ => ∃ y₁ y₂ : List β, v = y₁ ++ y₂ ∧
          (D a).evalFrom q y₁ ∈ (D a).accept ∧ y₂ ∈ substWord (fun a => (D a).accepts) u := by
    intro s t u v hr ht
    induction hr with
    | nil q =>
      subst ht
      exact Set.mem_singleton []
    | @step q₁ q₂ q₃ u₁ u₂ v₁ v₂ htr _ ih =>
      subst ht
      have ih' := ih rfl
      rcases List.mem_append.mp htr with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨a, _, heq⟩ := List.mem_map.mp h1
          cases heq
          obtain ⟨y₁, y₂, rfl, hacc, hrest⟩ := ih'
          exact ⟨y₁, hacc, y₂, hrest, rfl⟩
        · obtain ⟨⟨⟨a, q⟩, b⟩, _, heq⟩ := List.mem_map.mp h2
          cases heq
          obtain ⟨y₁, y₂, rfl, hacc, hrest⟩ := ih'
          exact ⟨b :: y₁, y₂, rfl, hacc, hrest⟩
      · obtain ⟨⟨a, q⟩, hfilt, heq⟩ := List.mem_map.mp h3
        cases heq
        have hq : q ∈ (D a).accept := (Finset.mem_filter.mp (Finset.mem_toList.mp hfilt)).2
        exact ⟨[], v₂, rfl, hq, ih'⟩
  -- Completeness: build runs for a single DFA word, then for `substWord`.
  have hbuild_dfa : ∀ (a : α) (q : Q a) (y : List β),
      M.Run (some ⟨a, q⟩) (some ⟨a, (D a).evalFrom q y⟩) [] y := by
    intro a q y
    induction y generalizing q with
    | nil => exact ATransducer.Run.nil (M := M) (some ⟨a, q⟩)
    | cons b ys ih =>
      exact ATransducer.Run.step (hmem_step a q b) (ih ((D a).step q b))
  have hbuild_word : ∀ (w : List α) (y : List β),
      y ∈ substWord (fun a => (D a).accepts) w → M.Run none none w y := by
    intro w
    induction w with
    | nil =>
      intro y hy
      rw [substWord, Language.mem_one] at hy
      subst hy
      exact ATransducer.Run.nil (M := M) (none : M.Q)
    | cons a ws ih =>
      intro y hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Language.mem_mul.mp hy
      have h1 : M.Run none (some ⟨a, (D a).start⟩) [a] [] :=
        ATransducer.Run.single (hmem_enter a)
      have h2 : M.Run (some ⟨a, (D a).start⟩) (some ⟨a, (D a).eval y₁⟩) [] y₁ :=
        hbuild_dfa a (D a).start y₁
      have h3 : M.Run (some ⟨a, (D a).eval y₁⟩) none [] [] :=
        ATransducer.Run.single (hmem_exit a ((D a).eval y₁) hy₁)
      have h4 : M.Run none none ws y₂ := ih y₂ hy₂
      have h123 := (h1.trans h2).trans h3
      simpa using h123.trans h4
  ext y
  simp only [ATransducer.mem_transduce, mem_substLang]
  constructor
  · rintro ⟨w, hw, qf, hacc, hr⟩
    have hqf : qf = none := by
      cases qf with
      | none => rfl
      | some _ => simp [regularSubstTransducer] at hacc
    exact ⟨w, hw, hsound none qf w y hr hqf⟩
  · rintro ⟨w, hw, hy⟩
    exact ⟨w, hw, none, rfl, hbuild_word w y hy⟩

/-- Every Full Trio is closed under all regular substitutions over finite alphabets. -/
theorem fullTrio_closed_regular_subst {ℱ : LangFamily} (hFT : IsFullTrio ℱ)
    {α β : Type} [Fintype α] [Fintype β]
    {σ : α → Language β} (hσ : IsRegularSubst σ) {L : Language α} (hL : ℱ L) :
    ℱ (substLang σ L) := by
  have hQ : ∀ a : α, ∃ Q : Type, ∃ _ : Fintype Q, ∃ D : DFA β Q, D.accepts = σ a := hσ
  choose Q hfinQ D hD using hQ
  have heq : substLang σ L = (regularSubstTransducer Q D).transduce L := by
    rw [regularSubstTransducer_transduce Q D L]
    congr 1; funext a; exact (hD a).symm
  rw [heq]
  exact (isFullTrio_iff_closed_aTransducer ℱ).mp hFT (regularSubstTransducer Q D) L hL

/-- Every Full AFL is closed under all regular substitutions over finite alphabets. -/
theorem fullAFL_closed_regular_subst {ℱ : LangFamily} (hAFL : IsFullAFL ℱ)
    {α β : Type} [Fintype α] [Fintype β]
    {σ : α → Language β} (hσ : IsRegularSubst σ) {L : Language α} (hL : ℱ L) :
    ℱ (substLang σ L) :=
  fullTrio_closed_regular_subst hAFL.toIsFullTrio hσ hL

/-- Every Full Trio is closed under all deterministic GSM mappings. -/
theorem fullTrio_closed_gsm {ℱ : LangFamily} (hFT : IsFullTrio ℱ)
    {α β : Type} [Fintype α] [Fintype β]
    (G : GSM α β) {L : Language α} (hL : ℱ L) :
    ℱ (G.transduce L) := by
  rw [← G.toATransducer_transduce L]
  exact (isFullTrio_iff_closed_aTransducer ℱ).mp hFT G.toATransducer L hL

/-- Every Full AFL is closed under all deterministic GSM mappings. -/
theorem fullAFL_closed_gsm {ℱ : LangFamily} (hAFL : IsFullAFL ℱ)
    {α β : Type} [Fintype α] [Fintype β]
    (G : GSM α β) {L : Language α} (hL : ℱ L) :
    ℱ (G.transduce L) :=
  fullTrio_closed_gsm hAFL.toIsFullTrio G hL

/-! ## Section 2: `a`-Transducer Normalization and Composition -/

/-- An `a`-transducer is output-normalized if every transition emits at most 1 symbol. -/
def IsOutNormalized {α β : Type} (M : ATransducer α β) : Prop :=
  ∀ t ∈ M.trans, t.out.length ≤ 1

/-- An `a`-transducer is input-normalized if every transition consumes at most 1 symbol. -/
def IsInNormalized {α β : Type} (M : ATransducer α β) : Prop :=
  ∀ t ∈ M.trans, t.inp.length ≤ 1

/-- Subdivides every multi-symbol output edge of `M` into single-symbol output edges while
preserving the exact transduction relation. -/
noncomputable def normalizeOut {α β : Type} (M : ATransducer α β) : ATransducer α β := by
  classical
  let SubQ := M.Q ⊕ (Σ i : Fin M.trans.length, Fin (M.trans.get i).out.length)
  let edgeTrans (i : Fin M.trans.length) : List (ATransition SubQ α β) :=
    let t := M.trans.get i
    if hne : 0 < t.out.length then
      let entry : ATransition SubQ α β := ⟨Sum.inl t.src, t.inp, [], Sum.inr ⟨i, ⟨0, hne⟩⟩⟩
      let steps : List (ATransition SubQ α β) :=
        (List.finRange t.out.length).map (fun j =>
          if hj : j.1 + 1 < t.out.length then
            ⟨Sum.inr ⟨i, j⟩, [], [t.out.get j], Sum.inr ⟨i, ⟨j.1 + 1, hj⟩⟩⟩
          else
            ⟨Sum.inr ⟨i, j⟩, [], [t.out.get j], Sum.inl t.dst⟩)
      entry :: steps
    else
      [⟨Sum.inl t.src, t.inp, [], Sum.inl t.dst⟩]
  exact
    { Q := SubQ
      start := Sum.inl M.start
      accept := fun s => match s with | Sum.inl q => M.accept q | Sum.inr _ => false
      trans := (List.finRange M.trans.length).flatMap edgeTrans }

/-- Every transition of `normalizeOut M` emits at most 1 output symbol. -/
theorem normalizeOut_isOutNormalized {α β : Type} (M : ATransducer α β) :
    IsOutNormalized (normalizeOut M) := by
  classical
  intro t ht
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  dsimp only at hi
  split_ifs at hi with hne
  · rcases List.mem_cons.mp hi with rfl | hsteps
    · simp
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hsteps
      split_ifs <;> simp
  · rcases List.mem_singleton.mp hi with rfl
    simp

/-- `normalizeOut M` induces the exact same language transduction as `M`. -/
theorem normalizeOut_transduce {α β : Type} (M : ATransducer α β) (L : Language α) :
    (normalizeOut M).transduce L = M.transduce L := by
  classical
  let N := normalizeOut M
  -- Soundness via single structural induction on `N.Run s t u v`.
  have hsound : ∀ (s t : N.Q) (u : List α) (v : List β), N.Run s t u v →
      ∀ qf : M.Q, t = Sum.inl qf →
        match s with
        | Sum.inl q => M.Run q qf u v
        | Sum.inr ⟨i, j⟩ =>
          ∃ v_rest : List β, v = (M.trans.get i).out.drop j.1 ++ v_rest ∧
            M.Run (M.trans.get i).dst qf u v_rest := by
    intro s t u v hr
    induction hr with
    | nil s =>
      intro qf ht
      subst ht
      exact ATransducer.Run.nil qf
    | @step q₁ q₂ q₃ u₁ u₂ v₁ v₂ htr _ ih =>
      intro qf ht
      subst ht
      have ih' := ih qf rfl
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp htr
      dsimp only at hi
      split_ifs at hi with hne
      · rcases List.mem_cons.mp hi with heq | hsteps
        · cases heq
          obtain ⟨v_rest, rfl, hrun⟩ := ih'
          have hmem : M.trans.get i ∈ M.trans := List.get_mem M.trans i
          simpa using ATransducer.Run.step (M := M) hmem hrun
        · obtain ⟨j, _, hjeq⟩ := List.mem_map.mp hsteps
          split_ifs at hjeq with hj
          · cases hjeq
            obtain ⟨v_rest, rfl, hrun⟩ := ih'
            refine ⟨v_rest, ?_, hrun⟩
            have hdrop : (M.trans.get i).out.drop j.1 =
                (M.trans.get i).out.get j :: (M.trans.get i).out.drop (j.1 + 1) := by
              rw [← List.getElem_cons_drop j.isLt]; rfl
            rw [hdrop]; rfl
          · cases hjeq
            refine ⟨v₂, ?_, ih'⟩
            have hlast : j.1 + 1 = (M.trans.get i).out.length := by omega
            have hdrop : (M.trans.get i).out.drop j.1 = [(M.trans.get i).out.get j] := by
              have hd := List.getElem_cons_drop j.isLt
              have hnil : (M.trans.get i).out.drop (j.1 + 1) = [] := by rw [hlast]; simp
              rw [hnil] at hd
              exact hd.symm
            rw [hdrop]
      · rcases List.mem_singleton.mp hi with heq
        cases heq
        have hout_nil : (M.trans.get i).out = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hmem : ⟨(M.trans.get i).src, (M.trans.get i).inp, [], (M.trans.get i).dst⟩ ∈ M.trans := by
          rw [← hout_nil]; exact List.get_mem M.trans i
        exact ATransducer.Run.step hmem ih'
  -- Completeness: build a run for each single transition of `M`.
  have hbuild_suffix : ∀ (i : Fin M.trans.length) (k : ℕ) (j : Fin (M.trans.get i).out.length),
      (M.trans.get i).out.length - j.1 = k →
      N.Run (Sum.inr ⟨i, j⟩) (Sum.inl (M.trans.get i).dst) [] ((M.trans.get i).out.drop j.1) := by
    intro i k
    induction k with
    | zero => intro j hk; omega
    | succ k ih =>
      intro j hk
      have hne : 0 < (M.trans.get i).out.length := by omega
      have hdrop : (M.trans.get i).out.drop j.1 =
          (M.trans.get i).out.get j :: (M.trans.get i).out.drop (j.1 + 1) := by
        rw [← List.getElem_cons_drop j.isLt]; rfl
      rw [hdrop]
      by_cases hj : j.1 + 1 < (M.trans.get i).out.length
      · have htr : (⟨Sum.inr ⟨i, j⟩, [], [(M.trans.get i).out.get j],
            Sum.inr ⟨i, ⟨j.1 + 1, hj⟩⟩⟩ : ATransition N.Q α β) ∈ N.trans := by
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          dsimp only
          simp only [hne, dite_true]
          refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩)
          simp only [hj, dite_true]
          rfl
        have hk' : (M.trans.get i).out.length - (j.1 + 1) = k := by omega
        simpa using ATransducer.Run.step htr (ih ⟨j.1 + 1, hj⟩ hk')
      · have hnil : (M.trans.get i).out.drop (j.1 + 1) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hnil]
        have htr : (⟨Sum.inr ⟨i, j⟩, [], [(M.trans.get i).out.get j],
            Sum.inl (M.trans.get i).dst⟩ : ATransition N.Q α β) ∈ N.trans := by
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          dsimp only
          simp only [hne, dite_true]
          refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩)
          simp only [hj, dite_false]
          rfl
        simpa using ATransducer.Run.single htr
  have hcomplete : ∀ {q₁ q₂ : M.Q} {u : List α} {v : List β},
      M.Run q₁ q₂ u v → N.Run (Sum.inl q₁) (Sum.inl q₂) u v := by
    intro q₁ q₂ u v hr
    induction hr with
    | nil q => exact ATransducer.Run.nil (M := N) (Sum.inl q)
    | @step q₁ q₂ q₃ u₁ u₂ v₁ v₂ ht _ ih =>
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
      have hsingle : N.Run (Sum.inl (M.trans.get i).src) (Sum.inl (M.trans.get i).dst)
          (M.trans.get i).inp (M.trans.get i).out := by
        by_cases hne : 0 < (M.trans.get i).out.length
        · have hentry : (⟨Sum.inl (M.trans.get i).src, (M.trans.get i).inp, [],
              Sum.inr ⟨i, ⟨0, hne⟩⟩⟩ : ATransition N.Q α β) ∈ N.trans := by
            refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            dsimp only
            simp only [hne, dite_true]
            exact List.mem_cons_self
          have hsuf := hbuild_suffix i (M.trans.get i).out.length ⟨0, hne⟩ (by simp)
          simpa using (ATransducer.Run.single hentry).trans hsuf
        · have hout_nil : (M.trans.get i).out = [] := List.eq_nil_of_length_eq_zero (by omega)
          have htr : (⟨Sum.inl (M.trans.get i).src, (M.trans.get i).inp, [],
              Sum.inl (M.trans.get i).dst⟩ : ATransition N.Q α β) ∈ N.trans := by
            refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            dsimp only
            simp only [hne, dite_false]
            exact List.mem_singleton_self _
          rw [hout_nil]
          exact ATransducer.Run.single htr
      rw [hi] at hsingle
      exact hsingle.trans ih
  ext v
  simp only [ATransducer.mem_transduce]
  constructor
  · rintro ⟨u, hu, qf, hacc, hr⟩
    cases qf with
    | inr _ => simp [normalizeOut] at hacc
    | inl q => exact ⟨u, hu, q, hacc, hsound (Sum.inl M.start) (Sum.inl q) u v hr q rfl⟩
  · rintro ⟨u, hu, qf, hacc, hr⟩
    exact ⟨u, hu, Sum.inl qf, hacc, hcomplete hr⟩

/-- Subdivides every multi-symbol input edge of `M` into single-symbol input edges while
preserving the exact transduction relation. -/
noncomputable def normalizeIn {α β : Type} (M : ATransducer α β) : ATransducer α β := by
  classical
  let SubQ := M.Q ⊕ (Σ i : Fin M.trans.length, Fin (M.trans.get i).inp.length)
  let edgeTrans (i : Fin M.trans.length) : List (ATransition SubQ α β) :=
    let t := M.trans.get i
    if hne : 0 < t.inp.length then
      let entry : ATransition SubQ α β := ⟨Sum.inl t.src, [], t.out, Sum.inr ⟨i, ⟨0, hne⟩⟩⟩
      let steps : List (ATransition SubQ α β) :=
        (List.finRange t.inp.length).map (fun j =>
          if hj : j.1 + 1 < t.inp.length then
            ⟨Sum.inr ⟨i, j⟩, [t.inp.get j], [], Sum.inr ⟨i, ⟨j.1 + 1, hj⟩⟩⟩
          else
            ⟨Sum.inr ⟨i, j⟩, [t.inp.get j], [], Sum.inl t.dst⟩)
      entry :: steps
    else
      [⟨Sum.inl t.src, [], t.out, Sum.inl t.dst⟩]
  exact
    { Q := SubQ
      start := Sum.inl M.start
      accept := fun s => match s with | Sum.inl q => M.accept q | Sum.inr _ => false
      trans := (List.finRange M.trans.length).flatMap edgeTrans }

/-- Every transition of `normalizeIn M` consumes at most 1 input symbol. -/
theorem normalizeIn_isInNormalized {α β : Type} (M : ATransducer α β) :
    IsInNormalized (normalizeIn M) := by
  classical
  intro t ht
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  dsimp only at hi
  split_ifs at hi with hne
  · rcases List.mem_cons.mp hi with rfl | hsteps
    · simp
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hsteps
      split_ifs <;> simp
  · rcases List.mem_singleton.mp hi with rfl
    simp

/-- `normalizeIn M` induces the exact same language transduction as `M`. -/
theorem normalizeIn_transduce {α β : Type} (M : ATransducer α β) (L : Language α) :
    (normalizeIn M).transduce L = M.transduce L := by
  classical
  let N := normalizeIn M
  have hsound : ∀ (s t : N.Q) (u : List α) (v : List β), N.Run s t u v →
      ∀ qf : M.Q, t = Sum.inl qf →
        match s with
        | Sum.inl q => M.Run q qf u v
        | Sum.inr ⟨i, j⟩ =>
          ∃ u_rest : List α, u = (M.trans.get i).inp.drop j.1 ++ u_rest ∧
            M.Run (M.trans.get i).dst qf u_rest v := by
    intro s t u v hr
    induction hr with
    | nil s =>
      intro qf ht
      subst ht
      exact ATransducer.Run.nil qf
    | @step q₁ q₂ q₃ u₁ u₂ v₁ v₂ htr _ ih =>
      intro qf ht
      subst ht
      have ih' := ih qf rfl
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp htr
      dsimp only at hi
      split_ifs at hi with hne
      · rcases List.mem_cons.mp hi with heq | hsteps
        · cases heq
          obtain ⟨u_rest, rfl, hrun⟩ := ih'
          have hmem : M.trans.get i ∈ M.trans := List.get_mem M.trans i
          simpa using ATransducer.Run.step (M := M) hmem hrun
        · obtain ⟨j, _, hjeq⟩ := List.mem_map.mp hsteps
          split_ifs at hjeq with hj
          · cases hjeq
            obtain ⟨u_rest, rfl, hrun⟩ := ih'
            refine ⟨u_rest, ?_, hrun⟩
            have hdrop : (M.trans.get i).inp.drop j.1 =
                (M.trans.get i).inp.get j :: (M.trans.get i).inp.drop (j.1 + 1) := by
              rw [← List.getElem_cons_drop j.isLt]; rfl
            rw [hdrop]; rfl
          · cases hjeq
            refine ⟨u₂, ?_, ih'⟩
            have hlast : j.1 + 1 = (M.trans.get i).inp.length := by omega
            have hdrop : (M.trans.get i).inp.drop j.1 = [(M.trans.get i).inp.get j] := by
              have hd := List.getElem_cons_drop j.isLt
              have hnil : (M.trans.get i).inp.drop (j.1 + 1) = [] := by rw [hlast]; simp
              rw [hnil] at hd
              exact hd.symm
            rw [hdrop]
      · rcases List.mem_singleton.mp hi with heq
        cases heq
        have hinp_nil : (M.trans.get i).inp = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hmem : ⟨(M.trans.get i).src, [], (M.trans.get i).out, (M.trans.get i).dst⟩ ∈ M.trans := by
          rw [← hinp_nil]; exact List.get_mem M.trans i
        exact ATransducer.Run.step hmem ih'
  have hbuild_suffix : ∀ (i : Fin M.trans.length) (k : ℕ) (j : Fin (M.trans.get i).inp.length),
      (M.trans.get i).inp.length - j.1 = k →
      N.Run (Sum.inr ⟨i, j⟩) (Sum.inl (M.trans.get i).dst) ((M.trans.get i).inp.drop j.1) [] := by
    intro i k
    induction k with
    | zero => intro j hk; omega
    | succ k ih =>
      intro j hk
      have hne : 0 < (M.trans.get i).inp.length := by omega
      have hdrop : (M.trans.get i).inp.drop j.1 =
          (M.trans.get i).inp.get j :: (M.trans.get i).inp.drop (j.1 + 1) := by
        rw [← List.getElem_cons_drop j.isLt]; rfl
      rw [hdrop]
      by_cases hj : j.1 + 1 < (M.trans.get i).inp.length
      · have htr : (⟨Sum.inr ⟨i, j⟩, [(M.trans.get i).inp.get j], [],
            Sum.inr ⟨i, ⟨j.1 + 1, hj⟩⟩⟩ : ATransition N.Q α β) ∈ N.trans := by
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          dsimp only
          simp only [hne, dite_true]
          refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩)
          simp only [hj, dite_true]
          rfl
        have hk' : (M.trans.get i).inp.length - (j.1 + 1) = k := by omega
        simpa using ATransducer.Run.step htr (ih ⟨j.1 + 1, hj⟩ hk')
      · have hnil : (M.trans.get i).inp.drop (j.1 + 1) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hnil]
        have htr : (⟨Sum.inr ⟨i, j⟩, [(M.trans.get i).inp.get j], [],
            Sum.inl (M.trans.get i).dst⟩ : ATransition N.Q α β) ∈ N.trans := by
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          dsimp only
          simp only [hne, dite_true]
          refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩)
          simp only [hj, dite_false]
          rfl
        simpa using ATransducer.Run.single htr
  have hcomplete : ∀ {q₁ q₂ : M.Q} {u : List α} {v : List β},
      M.Run q₁ q₂ u v → N.Run (Sum.inl q₁) (Sum.inl q₂) u v := by
    intro q₁ q₂ u v hr
    induction hr with
    | nil q => exact ATransducer.Run.nil (M := N) (Sum.inl q)
    | @step q₁ q₂ q₃ u₁ u₂ v₁ v₂ ht _ ih =>
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
      have hsingle : N.Run (Sum.inl (M.trans.get i).src) (Sum.inl (M.trans.get i).dst)
          (M.trans.get i).inp (M.trans.get i).out := by
        by_cases hne : 0 < (M.trans.get i).inp.length
        · have hentry : (⟨Sum.inl (M.trans.get i).src, [], (M.trans.get i).out,
              Sum.inr ⟨i, ⟨0, hne⟩⟩⟩ : ATransition N.Q α β) ∈ N.trans := by
            refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            dsimp only
            simp only [hne, dite_true]
            exact List.mem_cons_self
          have hsuf := hbuild_suffix i (M.trans.get i).inp.length ⟨0, hne⟩ (by simp)
          simpa using (ATransducer.Run.single hentry).trans hsuf
        · have hinp_nil : (M.trans.get i).inp = [] := List.eq_nil_of_length_eq_zero (by omega)
          have htr : (⟨Sum.inl (M.trans.get i).src, [], (M.trans.get i).out,
              Sum.inl (M.trans.get i).dst⟩ : ATransition N.Q α β) ∈ N.trans := by
            refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            dsimp only
            simp only [hne, dite_false]
            exact List.mem_singleton_self _
          rw [hinp_nil]
          exact ATransducer.Run.single htr
      rw [hi] at hsingle
      exact hsingle.trans ih
  ext v
  simp only [ATransducer.mem_transduce]
  constructor
  · rintro ⟨u, hu, qf, hacc, hr⟩
    cases qf with
    | inr _ => simp [normalizeIn] at hacc
    | inl q => exact ⟨u, hu, q, hacc, hsound (Sum.inl M.start) (Sum.inl q) u v hr q rfl⟩
  · rintro ⟨u, hu, qf, hacc, hr⟩
    exact ⟨u, hu, Sum.inl qf, hacc, hcomplete hr⟩

/-- Splitting lemma for input-normalized `a`-transducers: any run consuming `u₁ ++ u₂`
splits at an intermediate state into a run on `u₁` followed by a run on `u₂`. -/
theorem run_split_append_of_inNormalized {α β : Type} {M : ATransducer α β}
    (hnorm : IsInNormalized M) {q₁ q₃ : M.Q} {u₁ u₂ : List α} {v : List β}
    (hr : M.Run q₁ q₃ (u₁ ++ u₂) v) :
    ∃ (q₂ : M.Q) (v₁ v₂ : List β), v = v₁ ++ v₂ ∧ M.Run q₁ q₂ u₁ v₁ ∧ M.Run q₂ q₃ u₂ v₂ := by
  generalize hu : u₁ ++ u₂ = u at hr
  induction hr generalizing u₁ u₂ with
  | nil q =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu
    exact ⟨q, [], [], rfl, ATransducer.Run.nil q, ATransducer.Run.nil q⟩
  | @step q₁ q₂ q₃ a₁ a₂ v₁ v₂ ht hrest ih =>
    have hlen : a₁.length ≤ 1 := hnorm ⟨q₁, a₁, v₁, q₂⟩ ht
    cases a₁ with
    | nil =>
      simp only [List.nil_append] at hu
      obtain ⟨qm, w₁, w₂, rfl, h1, h2⟩ := ih hu
      refine ⟨qm, v₁ ++ w₁, w₂, by simp [List.append_assoc], ?_, h2⟩
      simpa using ATransducer.Run.step ht h1
    | cons c cs =>
      cases cs with
      | cons _ _ => simp at hlen
      | nil =>
        cases u₁ with
        | nil =>
          simp only [List.nil_append, List.singleton_append] at hu
          refine ⟨q₁, [], v₁ ++ v₂, rfl, ATransducer.Run.nil q₁, ?_⟩
          rw [hu]
          exact ATransducer.Run.step ht hrest
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at hu
          obtain ⟨rfl, htail⟩ := hu
          obtain ⟨qm, w₁, w₂, rfl, h1, h2⟩ := ih htail
          refine ⟨qm, v₁ ++ w₁, w₂, by simp [List.append_assoc], ?_, h2⟩
          exact ATransducer.Run.step ht h1

-- Step-counted run relation used for clean induction in transducer composition.
private inductive RunN {α β : Type} (M : ATransducer α β) :
    ℕ → M.Q → M.Q → List α → List β → Prop
  | nil (q : M.Q) : RunN M 0 q q [] []
  | step {n : ℕ} {q₁ q₂ q₃ : M.Q} {u₁ u₂ : List α} {v₁ v₂ : List β}
      (ht : ⟨q₁, u₁, v₁, q₂⟩ ∈ M.trans) (hr : RunN M n q₂ q₃ u₂ v₂) :
      RunN M (n + 1) q₁ q₃ (u₁ ++ u₂) (v₁ ++ v₂)

private theorem run_iff_exists_runN {α β : Type} {M : ATransducer α β}
    {q₁ q₂ : M.Q} {u : List α} {v : List β} :
    M.Run q₁ q₂ u v ↔ ∃ n, RunN M n q₁ q₂ u v := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨0, RunN.nil q⟩
    | step ht _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, RunN.step ht hn⟩
  · rintro ⟨n, h⟩
    induction h with
    | nil q => exact ATransducer.Run.nil q
    | step ht _ ih => exact ATransducer.Run.step ht ih

/-- Product composition of an output-normalized `a`-transducer `M₁ : ATransducer α β` and an
input-normalized `a`-transducer `M₂ : ATransducer β γ`. -/
noncomputable def compNormalized {α β γ : Type}
    (M₁ : ATransducer α β) (M₂ : ATransducer β γ) : ATransducer α γ := by
  classical
  let eps1 : List (ATransition (M₁.Q × M₂.Q) α γ) :=
    (M₁.trans.filter (fun t => t.out.isEmpty)).flatMap fun t₁ =>
      (Finset.univ : Finset M₂.Q).toList.map fun q₂ =>
        ⟨(t₁.src, q₂), t₁.inp, [], (t₁.dst, q₂)⟩
  let eps2 : List (ATransition (M₁.Q × M₂.Q) α γ) :=
    (M₂.trans.filter (fun t => t.inp.isEmpty)).flatMap fun t₂ =>
      (Finset.univ : Finset M₁.Q).toList.map fun q₁ =>
        ⟨(q₁, t₂.src), [], t₂.out, (q₁, t₂.dst)⟩
  let sync : List (ATransition (M₁.Q × M₂.Q) α γ) :=
    M₁.trans.flatMap fun t₁ =>
      M₂.trans.flatMap fun t₂ =>
        if t₁.out = t₂.inp ∧ t₁.out.length = 1 then
          [⟨(t₁.src, t₂.src), t₁.inp, t₂.out, (t₁.dst, t₂.dst)⟩]
        else []
  exact
    { Q := M₁.Q × M₂.Q
      start := (M₁.start, M₂.start)
      accept := fun s => M₁.accept s.1 && M₂.accept s.2
      trans := eps1 ++ eps2 ++ sync }

/-- Correctness of `compNormalized` for output-normalized `M₁` and input-normalized `M₂`. -/
theorem compNormalized_transduce {α β γ : Type}
    {M₁ : ATransducer α β} {M₂ : ATransducer β γ}
    (h₁ : IsOutNormalized M₁) (h₂ : IsInNormalized M₂) (L : Language α) :
    (compNormalized M₁ M₂).transduce L = M₂.transduce (M₁.transduce L) := by
  classical
  let C := compNormalized M₁ M₂
  have hmem_eps1 : ∀ (t₁ : ATransition M₁.Q α β) (q₂ : M₂.Q),
      t₁ ∈ M₁.trans → t₁.out = [] →
      (⟨(t₁.src, q₂), t₁.inp, [], (t₁.dst, q₂)⟩ : ATransition C.Q α γ) ∈ C.trans := by
    intro t₁ q₂ ht₁ hout
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    refine List.mem_flatMap.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, by simp [hout]⟩, ?_⟩
    exact List.mem_map.mpr ⟨q₂, Finset.mem_toList.mpr (Finset.mem_univ q₂), rfl⟩
  have hmem_eps2 : ∀ (t₂ : ATransition M₂.Q β γ) (q₁ : M₁.Q),
      t₂ ∈ M₂.trans → t₂.inp = [] →
      (⟨(q₁, t₂.src), [], t₂.out, (q₁, t₂.dst)⟩ : ATransition C.Q α γ) ∈ C.trans := by
    intro t₂ q₁ ht₂ hinp
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, by simp [hinp]⟩, ?_⟩
    exact List.mem_map.mpr ⟨q₁, Finset.mem_toList.mpr (Finset.mem_univ q₁), rfl⟩
  have hmem_sync : ∀ (t₁ : ATransition M₁.Q α β) (t₂ : ATransition M₂.Q β γ) (b : β),
      t₁ ∈ M₁.trans → t₂ ∈ M₂.trans → t₁.out = [b] → t₂.inp = [b] →
      (⟨(t₁.src, t₂.src), t₁.inp, t₂.out, (t₁.dst, t₂.dst)⟩ : ATransition C.Q α γ) ∈ C.trans := by
    intro t₁ t₂ b ht₁ ht₂ ho hi
    refine List.mem_append_right _ ?_
    refine List.mem_flatMap.mpr ⟨t₁, ht₁, List.mem_flatMap.mpr ⟨t₂, ht₂, ?_⟩⟩
    simp only [ho, hi, List.length_singleton, and_self, ite_true]
    exact List.mem_singleton_self _
  -- Soundness: every `C`-run projects to matching `M₁`- and `M₂`-runs.
  have hsound : ∀ (s t : C.Q) (u : List α) (w : List γ), C.Run s t u w →
      ∃ v : List β, M₁.Run s.1 t.1 u v ∧ M₂.Run s.2 t.2 v w := by
    intro s t u w hr
    induction hr with
    | nil q => exact ⟨[], ATransducer.Run.nil q.1, ATransducer.Run.nil q.2⟩
    | @step s₁ s₂ s₃ u₁ u₂ w₁ w₂ htr _ ih =>
      obtain ⟨v, hr₁, hr₂⟩ := ih
      rcases List.mem_append.mp htr with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨t₁, ht₁f, hq₂⟩ := List.mem_flatMap.mp h1
          obtain ⟨q₂, _, heq⟩ := List.mem_map.mp hq₂
          obtain ⟨ht₁, hout⟩ := List.mem_filter.mp ht₁f
          have hout_nil : t₁.out = [] := List.isEmpty_iff.mp hout
          cases heq
          refine ⟨v, ?_, hr₂⟩
          have ht₁' : ⟨t₁.src, t₁.inp, [], t₁.dst⟩ ∈ M₁.trans := by
            rw [← hout_nil]; exact ht₁
          simpa using ATransducer.Run.step ht₁' hr₁
        · obtain ⟨t₂, ht₂f, hq₁⟩ := List.mem_flatMap.mp h2
          obtain ⟨q₁, _, heq⟩ := List.mem_map.mp hq₁
          obtain ⟨ht₂, hinp⟩ := List.mem_filter.mp ht₂f
          have hinp_nil : t₂.inp = [] := List.isEmpty_iff.mp hinp
          cases heq
          refine ⟨v, hr₁, ?_⟩
          have ht₂' : ⟨t₂.src, [], t₂.out, t₂.dst⟩ ∈ M₂.trans := by
            rw [← hinp_nil]; exact ht₂
          simpa using ATransducer.Run.step ht₂' hr₂
      · obtain ⟨t₁, ht₁, h3'⟩ := List.mem_flatMap.mp h3
        obtain ⟨t₂, ht₂, hif⟩ := List.mem_flatMap.mp h3'
        split_ifs at hif with hcond
        · rcases List.mem_singleton.mp hif with heq
          cases heq
          refine ⟨t₁.out ++ v, ATransducer.Run.step ht₁ hr₁, ?_⟩
          rw [hcond.1]
          exact ATransducer.Run.step ht₂ hr₂
        · cases hif
  -- Completeness: by induction on a bound `k` on `n₁ + n₂`.
  have hcomplete : ∀ (k : ℕ) (n₁ n₂ : ℕ), n₁ + n₂ ≤ k →
      ∀ (q₁ q₁' : M₁.Q) (q₂ q₂' : M₂.Q) (u : List α) (v₁ v₂ : List β) (w : List γ),
        v₁ = v₂ → RunN M₁ n₁ q₁ q₁' u v₁ → RunN M₂ n₂ q₂ q₂' v₂ w →
        C.Run (q₁, q₂) (q₁', q₂') u w := by
    intro k
    induction k with
    | zero =>
      intro n₁ n₂ hk q₁ q₁' q₂ q₂' u v₁ v₂ w _ hr₁ hr₂
      have hn₁ : n₁ = 0 := by omega
      have hn₂ : n₂ = 0 := by omega
      subst hn₁; subst hn₂
      cases hr₁; cases hr₂
      exact ATransducer.Run.nil (M := C) (q₁, q₂)
    | succ k ih =>
      intro n₁ n₂ hk q₁ q₁' q₂ q₂' u v₁ v₂ w hv hr₁ hr₂
      cases hr₁ with
      | nil =>
        cases hr₂ with
        | nil => exact ATransducer.Run.nil (M := C) (q₁, q₂)
        | @step m₂ q₂ q₂m q₂' b₁ b₂ w₁ w₂ ht₂ hrest₂ =>
          obtain ⟨hb₁, hb₂⟩ := List.append_eq_nil_iff.mp hv.symm
          subst hb₁; subst hb₂
          have htr := hmem_eps2 ⟨q₂, [], w₁, q₂m⟩ q₁ ht₂ rfl
          have hrec := ih 0 m₂ (by omega) q₁ q₁ q₂m q₂' [] [] [] w₂ rfl (RunN.nil q₁) hrest₂
          simpa using ATransducer.Run.step htr hrec
      | @step m₁ q₁ q₁m q₁' u₁ u₂ a₁ a₂ ht₁ hrest₁ =>
        have ha₁_len : a₁.length ≤ 1 := h₁ ⟨q₁, u₁, a₁, q₁m⟩ ht₁
        cases a₁ with
        | nil =>
          simp only [List.nil_append] at hv
          have htr := hmem_eps1 ⟨q₁, u₁, [], q₁m⟩ q₂ ht₁ rfl
          have hrec := ih m₁ n₂ (by omega) q₁m q₁' q₂ q₂' u₂ a₂ v₂ w hv hrest₁ hr₂
          simpa using ATransducer.Run.step htr hrec
        | cons b bs =>
          cases bs with
          | cons _ _ => simp at ha₁_len
          | nil =>
            cases hr₂ with
            | nil =>
              simp at hv
            | @step m₂ q₂ q₂m q₂' b₁ b₂ w₁ w₂ ht₂ hrest₂ =>
              have hb₁_len : b₁.length ≤ 1 := h₂ ⟨q₂, b₁, w₁, q₂m⟩ ht₂
              cases b₁ with
              | nil =>
                simp only [List.nil_append] at hv
                have htr := hmem_eps2 ⟨q₂, [], w₁, q₂m⟩ q₁ ht₂ rfl
                have hrec := ih (m₁ + 1) m₂ (by omega) q₁ q₁' q₂m q₂'
                  (u₁ ++ u₂) ([b] ++ a₂) b₂ w₂ hv (RunN.step ht₁ hrest₁) hrest₂
                simpa using ATransducer.Run.step htr hrec
              | cons b' bs' =>
                cases bs' with
                | cons _ _ => simp at hb₁_len
                | nil =>
                  simp only [List.singleton_append, List.cons.injEq] at hv
                  obtain ⟨rfl, htail⟩ := hv
                  have htr := hmem_sync ⟨q₁, u₁, [b], q₁m⟩ ⟨q₂, [b], w₁, q₂m⟩ b ht₁ ht₂ rfl rfl
                  have hrec := ih m₁ m₂ (by omega) q₁m q₁' q₂m q₂' u₂ a₂ b₂ w₂ htail hrest₁ hrest₂
                  exact ATransducer.Run.step htr hrec
  ext w
  simp only [ATransducer.mem_transduce]
  constructor
  · rintro ⟨u, hu, ⟨qf₁, qf₂⟩, hacc, hr⟩
    have hacc12 : M₁.accept qf₁ = true ∧ M₂.accept qf₂ = true := by
      simpa [C, compNormalized, Bool.and_eq_true] using hacc
    obtain ⟨v, hr₁, hr₂⟩ := hsound (M₁.start, M₂.start) (qf₁, qf₂) u w hr
    exact ⟨v, ⟨u, hu, qf₁, hacc12.1, hr₁⟩, qf₂, hacc12.2, hr₂⟩
  · rintro ⟨v, ⟨u, hu, qf₁, hacc₁, hr₁⟩, qf₂, hacc₂, hr₂⟩
    obtain ⟨n₁, hn₁⟩ := run_iff_exists_runN.mp hr₁
    obtain ⟨n₂, hn₂⟩ := run_iff_exists_runN.mp hr₂
    refine ⟨u, hu, (qf₁, qf₂), ?_,
      hcomplete (n₁ + n₂) n₁ n₂ le_rfl M₁.start qf₁ M₂.start qf₂ u v v w rfl hn₁ hn₂⟩
    simp [compNormalized, hacc₁, hacc₂]

/-- Identity `a`-transducer over a finite alphabet `α`. -/
noncomputable def idATransducer (α : Type) [Fintype α] : ATransducer α α :=
  homATransducer (fun a : α => [a])

/-- `idATransducer α` acts as the identity on all languages over `α`. -/
theorem idATransducer_transduce {α : Type} [Fintype α] (L : Language α) :
    (idATransducer α).transduce L = L := by
  rw [idATransducer, homATransducer_transduce, homImg_singleton_id]

/-- **Composition of `a`-Transducers (`aTransducer_comp`):**
For any finite-state `a`-transducers `M₁ : ATransducer α β` and `M₂ : ATransducer β γ`,
there exists a finite-state `a`-transducer `M₃ : ATransducer α γ` such that
`M₃.transduce L = M₂.transduce (M₁.transduce L)` for every language `L : Language α`. -/
theorem aTransducer_comp {α β γ : Type}
    (M₁ : ATransducer α β) (M₂ : ATransducer β γ) :
    ∃ M₃ : ATransducer α γ, ∀ L : Language α,
      M₃.transduce L = M₂.transduce (M₁.transduce L) := by
  refine ⟨compNormalized (normalizeOut M₁) (normalizeIn M₂), fun L => ?_⟩
  rw [compNormalized_transduce (normalizeOut_isOutNormalized M₁) (normalizeIn_isInNormalized M₂),
    normalizeOut_transduce, normalizeIn_transduce]

/-! ## Section 3: Flagship Theorem 2 — Principal Full Trio and Principal Full AFL -/

/-- The least Full Trio `M(L₀)` generated by a single language `L₀ : Language α₀`. -/
def principalFullTrio {α₀ : Type} (L₀ : Language α₀) : LangFamily :=
  fun {_β} L => ∀ ℱ : LangFamily, IsFullTrio ℱ → ℱ L₀ → ℱ L

/-- The least Full AFL `ℳ̂(L₀)` generated by a single language `L₀ : Language α₀`. -/
def principalFullAFL {α₀ : Type} (L₀ : Language α₀) : LangFamily :=
  fun {_β} L => ∀ ℱ : LangFamily, IsFullAFL ℱ → ℱ L₀ → ℱ L

/-- The family of all finite-state `a`-transducer images `{ M(L₀) | M is an a-transducer }`. -/
def aTransducerImages {α₀ : Type} (L₀ : Language α₀) : LangFamily :=
  fun {β} L => ∃ M : ATransducer α₀ β, M.transduce L₀ = L

/-- A language family `ℱ` is a **Principal Full Trio** if it agrees on finite alphabets with
`principalFullTrio L₀` for some single generator language `L₀` over a finite alphabet. -/
def IsPrincipalFullTrio (ℱ : LangFamily) : Prop :=
  ∃ (α₀ : Type) (_ : Fintype α₀) (L₀ : Language α₀),
    ∀ {β : Type} [Fintype β] (L : Language β), ℱ L ↔ principalFullTrio L₀ L

/-- A language family `ℱ` is a **Principal Full AFL** if it agrees on finite alphabets with
`principalFullAFL L₀` for some single generator language `L₀` over a finite alphabet. -/
def IsPrincipalFullAFL (ℱ : LangFamily) : Prop :=
  ∃ (α₀ : Type) (_ : Fintype α₀) (L₀ : Language α₀),
    ∀ {β : Type} [Fintype β] (L : Language β), ℱ L ↔ principalFullAFL L₀ L

/-- `principalFullTrio L₀` is a Full Trio. -/
theorem principalFullTrio_isFullTrio {α₀ : Type} (L₀ : Language α₀) :
    IsFullTrio (principalFullTrio L₀) where
  closed_hom := fun h L hL ℱ hFT hℱ0 => hFT.closed_hom h L (hL ℱ hFT hℱ0)
  closed_invHom := fun h L hL ℱ hFT hℱ0 => hFT.closed_invHom h L (hL ℱ hFT hℱ0)
  closed_interReg := fun L R hL hR ℱ hFT hℱ0 => hFT.closed_interReg L R (hL ℱ hFT hℱ0) hR

/-- `principalFullAFL L₀` is a Full AFL. -/
theorem principalFullAFL_isFullAFL {α₀ : Type} (L₀ : Language α₀) :
    IsFullAFL (principalFullAFL L₀) where
  closed_hom := fun h L hL ℱ hFA hℱ0 => hFA.closed_hom h L (hL ℱ hFA hℱ0)
  closed_invHom := fun h L hL ℱ hFA hℱ0 => hFA.closed_invHom h L (hL ℱ hFA hℱ0)
  closed_interReg := fun L R hL hR ℱ hFA hℱ0 => hFA.closed_interReg L R (hL ℱ hFA hℱ0) hR
  closed_union := fun L₁ L₂ h₁ h₂ ℱ hFA hℱ0 => hFA.closed_union L₁ L₂ (h₁ ℱ hFA hℱ0) (h₂ ℱ hFA hℱ0)
  closed_concat := fun L₁ L₂ h₁ h₂ ℱ hFA hℱ0 => hFA.closed_concat L₁ L₂ (h₁ ℱ hFA hℱ0) (h₂ ℱ hFA hℱ0)
  closed_kstar := fun L hL ℱ hFA hℱ0 => hFA.closed_kstar L (hL ℱ hFA hℱ0)

/-- The family of `a`-transducer images of `L₀` is a Full Trio. -/
theorem aTransducerImages_isFullTrio {α₀ : Type} (L₀ : Language α₀) :
    IsFullTrio (aTransducerImages L₀) := by
  rw [isFullTrio_iff_closed_aTransducer]
  intro α β _ _ M₂ L ⟨M₁, hM₁⟩
  obtain ⟨M₃, hM₃⟩ := aTransducer_comp M₁ M₂
  exact ⟨M₃, by rw [hM₃ L₀, hM₁]⟩

/-- **Flagship Theorem 2 (Principal Full Trio Generator Theorem — Ginsburg–Greibach 1969):**
For any generator language `L₀` over a finite alphabet `α₀`, the least Full Trio
`principalFullTrio L₀` coincides on finite alphabets with the family of all finite-state
`a`-transducer images `{ M.transduce L₀ | M is an a-transducer }`. -/
theorem principalFullTrio_eq_aTransducerImages {α₀ : Type} [Fintype α₀]
    (L₀ : Language α₀) {β : Type} [Fintype β] (L : Language β) :
    principalFullTrio L₀ L ↔ ∃ M : ATransducer α₀ β, M.transduce L₀ = L := by
  constructor
  · intro hP
    have hmem0 : aTransducerImages L₀ L₀ := ⟨idATransducer α₀, idATransducer_transduce L₀⟩
    exact hP (aTransducerImages L₀) (aTransducerImages_isFullTrio L₀) hmem0
  · rintro ⟨M, rfl⟩ ℱ hFT hℱ0
    exact (isFullTrio_iff_closed_aTransducer ℱ).mp hFT M L₀ hℱ0

/-- A generator language `L₀` always belongs to `principalFullTrio L₀`. -/
theorem mem_principalFullTrio_self {α₀ : Type} (L₀ : Language α₀) :
    principalFullTrio L₀ L₀ :=
  fun _ _ h0 => h0

/-- A generator language `L₀` always belongs to `principalFullAFL L₀`. -/
theorem mem_principalFullAFL_self {α₀ : Type} (L₀ : Language α₀) :
    principalFullAFL L₀ L₀ :=
  fun _ _ h0 => h0

/-- `principalFullTrio L₀` is contained in `principalFullAFL L₀`. -/
theorem principalFullTrio_subset_principalFullAFL {α₀ β : Type}
    (L₀ : Language α₀) {L : Language β} (h : principalFullTrio L₀ L) :
    principalFullAFL L₀ L :=
  fun ℱ hFA h0 => h ℱ hFA.toIsFullTrio h0

/-! ## Section 4: Exact AFL Substitution Composition Theorem (`Subst(ℒ₁, ℒ₂)`) -/

/-- Substitution composition `substFamily ℒ₁ ℒ₂ = Subst(ℒ₁, ℒ₂)`: all languages of the form
`substLang σ L` where `L ∈ ℒ₁` over a finite alphabet `α` and `σ : α → Language β` satisfies
`∀ a, ℒ₂ (σ a)`. -/
def substFamily (ℒ₁ ℒ₂ : LangFamily) : LangFamily :=
  fun {β} K => ∃ (α : Type) (_ : Fintype α) (L : Language α) (σ : α → Language β),
    ℒ₁ L ∧ (∀ a : α, ℒ₂ (σ a)) ∧ substLang σ L = K

/-- Three-state `a`-transducer realizing `{ pre ++ z | u ++ homWord h z ++ v ∈ K }`,
unifying left quotient, right quotient, prefixing, and inverse homomorphism in a single
finite-state transduction. -/
noncomputable def quotInvHomTransducer {β γ : Type} [Fintype γ]
    (h : γ → List β) (u v : List β) (pre : List γ) : ATransducer β γ where
  Q := Fin 3
  start := ⟨0, by omega⟩
  accept := fun q => q.1 == 2
  trans :=
    [⟨⟨0, by omega⟩, u, pre, ⟨1, by omega⟩⟩, ⟨⟨1, by omega⟩, v, [], ⟨2, by omega⟩⟩] ++
    (Finset.univ : Finset γ).toList.map (fun c => ⟨⟨1, by omega⟩, h c, [c], ⟨1, by omega⟩⟩)

/-- Exact transduction characterization of `quotInvHomTransducer`. -/
theorem quotInvHomTransducer_transduce {β γ : Type} [Fintype γ]
    (h : γ → List β) (u v : List β) (pre : List γ) (K : Language β) :
    (quotInvHomTransducer h u v pre).transduce K =
      { w | ∃ z : List γ, w = pre ++ z ∧ u ++ homWord h z ++ v ∈ K } := by
  let M := quotInvHomTransducer h u v pre
  have hmem_start : (⟨⟨0, by omega⟩, u, pre, ⟨1, by omega⟩⟩ : ATransition M.Q β γ) ∈ M.trans :=
    List.mem_append_left _ List.mem_cons_self
  have hmem_end : (⟨⟨1, by omega⟩, v, [], ⟨2, by omega⟩⟩ : ATransition M.Q β γ) ∈ M.trans :=
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hmem_loop : ∀ c : γ,
      (⟨⟨1, by omega⟩, h c, [c], ⟨1, by omega⟩⟩ : ATransition M.Q β γ) ∈ M.trans := by
    intro c
    exact List.mem_append_right _ (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩)
  -- Soundness from state 1 to state 2.
  have hsound12 : ∀ (q₁ q₂ : M.Q) (y : List β) (w : List γ), M.Run q₁ q₂ y w →
      q₂ = ⟨2, by omega⟩ →
        (q₁ = (⟨1, by omega⟩ : M.Q) → y = homWord h w ++ v) ∧
        (q₁ = (⟨2, by omega⟩ : M.Q) → y = [] ∧ w = []) ∧
        (q₁ = (⟨0, by omega⟩ : M.Q) → ∃ z : List γ, w = pre ++ z ∧ y = u ++ homWord h z ++ v) := by
    intro q₁ q₂ y w hr
    induction hr with
    | nil q =>
      intro hq
      subst hq
      refine ⟨fun h1 => ?_, fun _ => ⟨rfl, rfl⟩, fun h0 => ?_⟩
      · have : (2 : ℕ) = 1 := congr_arg Fin.val h1; omega
      · have : (2 : ℕ) = 0 := congr_arg Fin.val h0; omega
    | @step q₁ q₂ q₃ y₁ y₂ w₁ w₂ htr _ ih =>
      intro hq3
      obtain ⟨ih1, ih2, _⟩ := ih hq3
      rcases List.mem_append.mp htr with hse | hloop
      · rcases List.mem_cons.mp hse with heq | hse'
        · cases heq
          refine ⟨fun h1 => ?_, fun h2 => ?_, fun _ => ?_⟩
          · have : (0 : ℕ) = 1 := congr_arg Fin.val h1; omega
          · have : (0 : ℕ) = 2 := congr_arg Fin.val h2; omega
          · refine ⟨w₂, rfl, ?_⟩
            rw [ih1 rfl, List.append_assoc]
        · rcases List.mem_singleton.mp hse' with heq
          cases heq
          refine ⟨fun _ => ?_, fun h2 => ?_, fun h0 => ?_⟩
          · obtain ⟨rfl, rfl⟩ := ih2 rfl; simp
          · have : (1 : ℕ) = 2 := congr_arg Fin.val h2; omega
          · have : (1 : ℕ) = 0 := congr_arg Fin.val h0; omega
      · obtain ⟨c, _, heq⟩ := List.mem_map.mp hloop
        cases heq
        refine ⟨fun _ => ?_, fun h2 => ?_, fun h0 => ?_⟩
        · rw [ih1 rfl]; simp [List.append_assoc]
        · have : (1 : ℕ) = 2 := congr_arg Fin.val h2; omega
        · have : (1 : ℕ) = 0 := congr_arg Fin.val h0; omega
  -- Completeness: loop from 1 to 1 on any `z : List γ`.
  have hbuild_loop : ∀ z : List γ,
      M.Run ⟨1, by omega⟩ ⟨1, by omega⟩ (homWord h z) z := by
    intro z
    induction z with
    | nil => exact ATransducer.Run.nil (M := M) (⟨1, by omega⟩ : M.Q)
    | cons c zs ih => exact ATransducer.Run.step (hmem_loop c) ih
  ext w
  simp only [ATransducer.mem_transduce]
  constructor
  · rintro ⟨y, hyK, qf, hacc, hr⟩
    have hqf : qf = ⟨2, by omega⟩ := by
      have : qf.1 = 2 := by simpa [quotInvHomTransducer] using hacc
      exact Fin.ext this
    obtain ⟨z, rfl, rfl⟩ := (hsound12 ⟨0, by omega⟩ qf y w hr hqf).2.2 rfl
    exact ⟨z, rfl, hyK⟩
  · rintro ⟨z, rfl, hyK⟩
    refine ⟨u ++ homWord h z ++ v, hyK, ⟨2, by omega⟩, rfl, ?_⟩
    have hr : M.Run M.start ⟨2, by omega⟩ ((u ++ homWord h z) ++ v) ((pre ++ z) ++ []) := by
      have h1 := (ATransducer.Run.single hmem_start).trans (hbuild_loop z)
      exact h1.trans (ATransducer.Run.single hmem_end)
    simpa [List.append_assoc] using hr

-- Cut-state type for aligning `homWord h x` against `substLang σ L` in `invHom` closure.
private abbrev CutState {β γ : Type} (h : γ → List β) :=
  Option (Σ c : γ, { i : Fin ((h c).length + 1) // 0 < i.1 ∧ i.1 < (h c).length })

-- Alignment relation between cut states `(s₁, s₂)` and `(x : List γ, y : List β)`.
private def CutRel {β γ : Type} (h : γ → List β) :
    CutState h → CutState h → List γ → List β → Prop
  | none, none, x, y => y = homWord h x
  | none, some ⟨c₂, j⟩, x, y => y = homWord h x ++ (h c₂).take j.1.1
  | some ⟨c₁, i⟩, none, x, y => ∃ z : List γ, x = c₁ :: z ∧ y = (h c₁).drop i.1.1 ++ homWord h z
  | some ⟨c₁, i⟩, some ⟨c₂, j⟩, x, y =>
      (∃ z : List γ, x = c₁ :: z ∧ y = (h c₁).drop i.1.1 ++ homWord h z ++ (h c₂).take j.1.1) ∨
      (c₁ = c₂ ∧ i.1.1 ≤ j.1.1 ∧ x = [] ∧ y = ((h c₁).drop i.1.1).take (j.1.1 - i.1.1))

-- Helper list identities for `take` and `drop` stitching.
private theorem take_append_drop_take {β : Type} (w : List β) {i j : ℕ} (hij : i ≤ j) :
    w.take i ++ (w.drop i).take (j - i) = w.take j := by
  have h1 : (w.drop i).take (j - i) = (w.take j).drop i := by
    rw [List.drop_take]
  rw [h1]
  have h2 : w.take i = (w.take j).take i := by
    rw [List.take_take, Nat.min_eq_left hij]
  rw [h2, List.take_append_drop]

private theorem drop_take_append_drop {β : Type} (w : List β) {i j : ℕ} (hij : i ≤ j) :
    (w.drop i).take (j - i) ++ w.drop j = w.drop i := by
  have h1 : w.drop j = (w.drop i).drop (j - i) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hij]
  rw [h1, List.take_append_drop]

private theorem drop_take_append_drop_take {β : Type} (w : List β) {i m j : ℕ}
    (him : i ≤ m) (hmj : m ≤ j) :
    (w.drop i).take (m - i) ++ (w.drop m).take (j - m) = (w.drop i).take (j - i) := by
  have h1 : (w.drop m).take (j - m) = ((w.drop i).drop (m - i)).take ((j - i) - (m - i)) := by
    rw [List.drop_drop, Nat.add_sub_cancel' him]
    congr 1; omega
  rw [h1, take_append_drop_take (w.drop i) (by omega)]

-- Transitivity of `CutRel`: stitching two aligned pieces across any intermediate cut state.
private theorem CutRel.trans {β γ : Type} {h : γ → List β}
    {s₁ s₂ s₃ : CutState h} {x₁ x₂ : List γ} {y₁ y₂ : List β}
    (h₁ : CutRel h s₁ s₂ x₁ y₁) (h₂ : CutRel h s₂ s₃ x₂ y₂) :
    CutRel h s₁ s₃ (x₁ ++ x₂) (y₁ ++ y₂) := by
  cases s₁ with
  | none =>
    cases s₂ with
    | none =>
      cases s₃ with
      | none =>
        simp only [CutRel] at h₁ h₂ ⊢
        rw [h₁, h₂, homWord_append]
      | some c₃j =>
        rcases c₃j with ⟨c₃, j⟩
        simp only [CutRel] at h₁ h₂ ⊢
        rw [h₁, h₂, ← List.append_assoc, homWord_append]
    | some c₂m =>
      rcases c₂m with ⟨c₂, m⟩
      cases s₃ with
      | none =>
        simp only [CutRel] at h₁ h₂ ⊢
        obtain ⟨z₂, rfl, hy₂⟩ := h₂
        rw [h₁, hy₂, List.append_assoc, ← List.append_assoc ((h c₂).take m.1.1),
          List.take_append_drop, homWord_append, homWord_cons]
      | some c₃j =>
        rcases c₃j with ⟨c₃, j⟩
        simp only [CutRel] at h₁ h₂ ⊢
        rcases h₂ with ⟨z₂, rfl, hy₂⟩ | ⟨rfl, hmj, rfl, hy₂⟩
        · rw [h₁, hy₂, List.append_assoc, List.append_assoc,
            ← List.append_assoc ((h c₂).take m.1.1), List.take_append_drop,
            homWord_append, homWord_cons]
          simp only [List.append_assoc]
        · rw [List.append_nil, h₁, hy₂, List.append_assoc, take_append_drop_take (h c₂) hmj]
  | some c₁i =>
    rcases c₁i with ⟨c₁, i⟩
    cases s₂ with
    | none =>
      cases s₃ with
      | none =>
        simp only [CutRel] at h₁ h₂ ⊢
        obtain ⟨z₁, rfl, hy₁⟩ := h₁
        exact ⟨z₁ ++ x₂, rfl, by rw [hy₁, h₂, homWord_append, List.append_assoc]⟩
      | some c₃j =>
        rcases c₃j with ⟨c₃, j⟩
        simp only [CutRel] at h₁ h₂ ⊢
        obtain ⟨z₁, rfl, hy₁⟩ := h₁
        left
        refine ⟨z₁ ++ x₂, rfl, ?_⟩
        rw [hy₁, h₂, homWord_append]
        simp only [List.append_assoc]
    | some c₂m =>
      rcases c₂m with ⟨c₂, m⟩
      cases s₃ with
      | none =>
        simp only [CutRel] at h₁ h₂ ⊢
        obtain ⟨z₂, rfl, hy₂⟩ := h₂
        rcases h₁ with ⟨z₁, rfl, hy₁⟩ | ⟨rfl, him, rfl, hy₁⟩
        · refine ⟨z₁ ++ c₂ :: z₂, rfl, ?_⟩
          rw [hy₁, hy₂, List.append_assoc, List.append_assoc,
            ← List.append_assoc ((h c₂).take m.1.1), List.take_append_drop,
            homWord_append, homWord_cons]
        · refine ⟨z₂, rfl, ?_⟩
          rw [hy₁, hy₂, ← List.append_assoc, drop_take_append_drop (h c₁) him]
      | some c₃j =>
        rcases c₃j with ⟨c₃, j⟩
        simp only [CutRel] at h₁ h₂ ⊢
        rcases h₁ with ⟨z₁, rfl, hy₁⟩ | ⟨rfl, him, rfl, hy₁⟩
        · rcases h₂ with ⟨z₂, rfl, hy₂⟩ | ⟨rfl, hmj, rfl, hy₂⟩
          · left
            refine ⟨z₁ ++ c₂ :: z₂, rfl, ?_⟩
            rw [hy₁, hy₂, List.append_assoc, List.append_assoc, List.append_assoc,
              ← List.append_assoc ((h c₂).take m.1.1), List.take_append_drop,
              homWord_append, homWord_cons]
            simp only [List.append_assoc]
          · left
            refine ⟨z₁, by simp, ?_⟩
            rw [hy₁, hy₂, List.append_assoc, List.append_assoc,
              take_append_drop_take (h c₂) hmj]
            simp only [List.append_assoc]
        · rcases h₂ with ⟨z₂, rfl, hy₂⟩ | ⟨rfl, hmj, rfl, hy₂⟩
          · left
            refine ⟨z₂, rfl, ?_⟩
            rw [hy₁, hy₂, ← List.append_assoc, ← List.append_assoc,
              drop_take_append_drop (h c₁) him]
          · right
            refine ⟨rfl, le_trans him hmj, rfl, ?_⟩
            rw [hy₁, hy₂, drop_take_append_drop_take (h c₁) him hmj]

-- Regular chain DFA over `S × α × S` checking valid state chains from `s₀` to `s₀`.
private def chainDFA {S α : Type} [DecidableEq S] (s₀ : S) (acc : S → Bool) :
    DFA (S × α × S) (Option S) where
  step := fun q e => match q with
    | none => none
    | some s => if e.1 = s then some e.2.2 else none
  start := some s₀
  accept := { q | ∃ s, q = some s ∧ acc s = true }

private theorem chainDFA_dead {S α : Type} [DecidableEq S] (s₀ : S) (acc : S → Bool)
    (w : List (S × α × S)) : (chainDFA s₀ acc).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- `substFamily ℒ₁ ℒ₂` is closed under arbitrary homomorphisms when `ℒ₂` is a Full Trio. -/
theorem substFamily_closed_hom {ℒ₁ ℒ₂ : LangFamily} (h₂ : IsFullTrio ℒ₂)
    {β γ : Type} [Fintype β] [Fintype γ] (h : β → List γ) {K : Language β}
    (hK : substFamily ℒ₁ ℒ₂ K) : substFamily ℒ₁ ℒ₂ (homImg h K) := by
  obtain ⟨α, hfinα, L, σ, hL, hσ, rfl⟩ := hK
  refine ⟨α, hfinα, L, fun a => homImg h (σ a), hL, fun a => h₂.closed_hom h (σ a) (hσ a), ?_⟩
  have hword : ∀ w : List α, homImg h (substWord σ w) = substWord (fun a => homImg h (σ a)) w := by
    intro w
    induction w with
    | nil =>
      ext y; simp [substWord, mem_homImg, Language.mem_one, eq_comm]
    | cons a ws ih =>
      simp [substWord, homImg_mul, ih]
  ext z
  simp only [mem_substLang, mem_homImg]
  constructor
  · rintro ⟨w, hw, hz⟩
    rw [← hword w] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, ⟨w, hw, hy⟩, rfl⟩
  · rintro ⟨y, ⟨w, hw, hy⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [← hword w]
    exact ⟨y, hy, rfl⟩

/-- `substFamily ℒ₁ ℒ₂` is closed under regular intersection when `ℒ₁` and `ℒ₂` are Full Trios. -/
theorem substFamily_closed_interReg {ℒ₁ ℒ₂ : LangFamily}
    (h₁ : IsFullTrio ℒ₁) (h₂ : IsFullTrio ℒ₂)
    {β : Type} [Fintype β] {K R : Language β}
    (hK : substFamily ℒ₁ ℒ₂ K) (hR : R.IsRegular) :
    substFamily ℒ₁ ℒ₂ (K ⊓ R) := by
  classical
  obtain ⟨α, hfinα, L, σ, hL, hσ, rfl⟩ := hK
  obtain ⟨Q, hfinQ, D, rfl⟩ := hR
  let α' := Q × α × Q
  let hProj : α' → List α := fun e => [e.2.1]
  let Rchain : Language α' := (chainDFA D.start (fun q => decide (q ∈ D.accept))).accepts
  have hRchain : Rchain.IsRegular := ⟨Option Q, inferInstance, _, rfl⟩
  let L' : Language α' := invHom hProj L ⊓ Rchain
  have hL' : ℒ₁ L' := h₁.closed_interReg _ Rchain (h₁.closed_invHom hProj L hL) hRchain
  let σ' : α' → Language β := fun e => σ e.2.1 ⊓ { y : List β | D.evalFrom e.1 y = e.2.2 }
  have hσ' : ∀ e : α', ℒ₂ (σ' e) := by
    intro e
    have hRe : Language.IsRegular ({ y : List β | D.evalFrom e.1 y = e.2.2 } : Language β) :=
      ⟨Q, hfinQ, ⟨D.step, e.1, {e.2.2}⟩, rfl⟩
    exact h₂.closed_interReg (σ e.2.1) _ (hσ e.2.1) hRe
  refine ⟨α', inferInstance, L', σ', hL', hσ', ?_⟩
  have hsound : ∀ (w' : List α') (q₁ q₂ : Q) (y : List β),
      (chainDFA D.start (fun q => decide (q ∈ D.accept))).evalFrom (some q₁) w' = some q₂ →
      y ∈ substWord σ' w' →
        y ∈ substWord σ (homWord hProj w') ∧ D.evalFrom q₁ y = q₂ := by
    intro w'
    induction w' with
    | nil =>
      intro q₁ q₂ y hev hy
      simp only [DFA.evalFrom_nil, Option.some.injEq] at hev
      rw [substWord, Language.mem_one] at hy
      subst hev; subst hy
      exact ⟨Set.mem_singleton [], rfl⟩
    | cons e es ih =>
      intro q₁ q₂ y hev hy
      rw [DFA.evalFrom_cons] at hev
      change (chainDFA D.start (fun q => decide (q ∈ D.accept))).evalFrom
        (if e.1 = q₁ then some e.2.2 else none) es = some q₂ at hev
      split_ifs at hev with he1
      · obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Language.mem_mul.mp hy
        obtain ⟨hs₂, hd₂⟩ := ih e.2.2 q₂ y₂ hev hy₂
        refine ⟨?_, ?_⟩
        · simp only [homWord_cons, hProj, List.singleton_append, substWord]
          exact ⟨y₁, hy₁.1, y₂, hs₂, rfl⟩
        · rw [DFA.evalFrom_of_append, ← he1, hy₁.2, hd₂]
      · rw [chainDFA_dead] at hev; cases hev
  have hcomplete : ∀ (w : List α) (q₁ : Q) (y : List β),
      y ∈ substWord σ w →
        ∃ w' : List α', homWord hProj w' = w ∧
          (chainDFA D.start (fun q => decide (q ∈ D.accept))).evalFrom (some q₁) w' =
            some (D.evalFrom q₁ y) ∧
          y ∈ substWord σ' w' := by
    intro w
    induction w with
    | nil =>
      intro q₁ y hy
      rw [substWord, Language.mem_one] at hy
      subst hy
      exact ⟨[], rfl, rfl, Set.mem_singleton []⟩
    | cons a ws ih =>
      intro q₁ y hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Language.mem_mul.mp hy
      let qm := D.evalFrom q₁ y₁
      obtain ⟨ws', hproj, hev, hsub⟩ := ih qm y₂ hy₂
      refine ⟨(q₁, a, qm) :: ws', ?_, ?_, ?_⟩
      · simp [hProj, hproj]
      · rw [DFA.evalFrom_cons]
        change (chainDFA D.start (fun q => decide (q ∈ D.accept))).evalFrom
          (if q₁ = q₁ then some qm else none) ws' = some (D.evalFrom q₁ (y₁ ++ y₂))
        simp only [ite_true, DFA.evalFrom_of_append]
        exact hev
      · exact ⟨y₁, ⟨hy₁, rfl⟩, y₂, hsub, rfl⟩
  ext y
  simp only [mem_substLang, Language.mem_inf]
  constructor
  · rintro ⟨w', ⟨hwL, ⟨qf, hev, hacc⟩⟩, hy⟩
    obtain ⟨hsub, hd⟩ := hsound w' D.start qf y hev hy
    refine ⟨⟨homWord hProj w', hwL, hsub⟩, ?_⟩
    have hqf : qf ∈ D.accept := by simpa using hacc
    change D.evalFrom D.start y ∈ D.accept
    rwa [hd]
  · rintro ⟨⟨w, hwL, hy⟩, hacc⟩
    obtain ⟨w', hproj, hev, hsub⟩ := hcomplete w D.start y hy
    refine ⟨w', ⟨?_, ?_⟩, hsub⟩
    · change homWord hProj w' ∈ L; rwa [hproj]
    · refine ⟨D.eval y, hev, ?_⟩
      change decide (D.eval y ∈ D.accept) = true
      exact decide_eq_true hacc

/-- `substFamily ℒ₁ ℒ₂` is closed under binary union when `ℒ₁` is a Full Semi-AFL. -/
theorem substFamily_closed_union {ℒ₁ ℒ₂ : LangFamily} (h₁ : IsFullSemiAFL ℒ₁)
    {β : Type} [Fintype β] {K₁ K₂ : Language β}
    (hK₁ : substFamily ℒ₁ ℒ₂ K₁) (hK₂ : substFamily ℒ₁ ℒ₂ K₂) :
    substFamily ℒ₁ ℒ₂ (K₁ + K₂) := by
  obtain ⟨α₁, hfin₁, L₁, σ₁, hL₁, hσ₁, rfl⟩ := hK₁
  obtain ⟨α₂, hfin₂, L₂, σ₂, hL₂, hσ₂, rfl⟩ := hK₂
  let i₁ : α₁ → List (α₁ ⊕ α₂) := fun a => [Sum.inl a]
  let i₂ : α₂ → List (α₁ ⊕ α₂) := fun a => [Sum.inr a]
  let L : Language (α₁ ⊕ α₂) := homImg i₁ L₁ + homImg i₂ L₂
  have hL : ℒ₁ L :=
    h₁.closed_union _ _ (h₁.closed_hom i₁ L₁ hL₁) (h₁.closed_hom i₂ L₂ hL₂)
  let σ : α₁ ⊕ α₂ → Language β := Sum.elim σ₁ σ₂
  have hσ : ∀ s, ℒ₂ (σ s) := fun s => match s with | Sum.inl a => hσ₁ a | Sum.inr b => hσ₂ b
  have hsw1 : ∀ w : List α₁, substWord σ (homWord i₁ w) = substWord σ₁ w := by
    intro w; induction w with | nil => rfl | cons a ws ih => simp [i₁, σ, substWord, ih]
  have hsw2 : ∀ w : List α₂, substWord σ (homWord i₂ w) = substWord σ₂ w := by
    intro w; induction w with | nil => rfl | cons a ws ih => simp [i₂, σ, substWord, ih]
  refine ⟨α₁ ⊕ α₂, inferInstance, L, σ, hL, hσ, ?_⟩
  ext y
  simp only [mem_substLang, Language.mem_add, L, mem_homImg]
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩, hy⟩
    · exact Or.inl ⟨u, hu, by rwa [← hsw1 u]⟩
    · exact Or.inr ⟨v, hv, by rwa [← hsw2 v]⟩
  · rintro (⟨u, hu, hy⟩ | ⟨v, hv, hy⟩)
    · exact ⟨homWord i₁ u, Or.inl ⟨u, hu, rfl⟩, by rwa [hsw1 u]⟩
    · exact ⟨homWord i₂ v, Or.inr ⟨v, hv, rfl⟩, by rwa [hsw2 v]⟩

/-- `substFamily ℒ₁ ℒ₂` is closed under concatenation when `ℒ₁` is a Full AFL. -/
theorem substFamily_closed_concat {ℒ₁ ℒ₂ : LangFamily} (h₁ : IsFullAFL ℒ₁)
    {β : Type} [Fintype β] {K₁ K₂ : Language β}
    (hK₁ : substFamily ℒ₁ ℒ₂ K₁) (hK₂ : substFamily ℒ₁ ℒ₂ K₂) :
    substFamily ℒ₁ ℒ₂ (K₁ * K₂) := by
  obtain ⟨α₁, hfin₁, L₁, σ₁, hL₁, hσ₁, rfl⟩ := hK₁
  obtain ⟨α₂, hfin₂, L₂, σ₂, hL₂, hσ₂, rfl⟩ := hK₂
  let i₁ : α₁ → List (α₁ ⊕ α₂) := fun a => [Sum.inl a]
  let i₂ : α₂ → List (α₁ ⊕ α₂) := fun a => [Sum.inr a]
  let L : Language (α₁ ⊕ α₂) := homImg i₁ L₁ * homImg i₂ L₂
  have hL : ℒ₁ L :=
    h₁.closed_concat _ _ (h₁.closed_hom i₁ L₁ hL₁) (h₁.closed_hom i₂ L₂ hL₂)
  let σ : α₁ ⊕ α₂ → Language β := Sum.elim σ₁ σ₂
  have hσ : ∀ s, ℒ₂ (σ s) := fun s => match s with | Sum.inl a => hσ₁ a | Sum.inr b => hσ₂ b
  have hsw1 : ∀ w : List α₁, substWord σ (homWord i₁ w) = substWord σ₁ w := by
    intro w; induction w with | nil => rfl | cons a ws ih => simp [i₁, σ, substWord, ih]
  have hsw2 : ∀ w : List α₂, substWord σ (homWord i₂ w) = substWord σ₂ w := by
    intro w; induction w with | nil => rfl | cons a ws ih => simp [i₂, σ, substWord, ih]
  refine ⟨α₁ ⊕ α₂, inferInstance, L, σ, hL, hσ, ?_⟩
  ext y
  simp only [mem_substLang, Language.mem_mul, L, mem_homImg]
  constructor
  · rintro ⟨w, ⟨w₁, ⟨u, hu, rfl⟩, w₂, ⟨v, hv, rfl⟩, rfl⟩, hy⟩
    rw [substWord_append, hsw1 u, hsw2 v] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Language.mem_mul.mp hy
    exact ⟨y₁, ⟨u, hu, hy₁⟩, y₂, ⟨v, hv, hy₂⟩, rfl⟩
  · rintro ⟨y₁, ⟨u, hu, hy₁⟩, y₂, ⟨v, hv, hy₂⟩, rfl⟩
    refine ⟨homWord i₁ u ++ homWord i₂ v,
      ⟨homWord i₁ u, ⟨u, hu, rfl⟩, homWord i₂ v, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
    rw [substWord_append, hsw1 u, hsw2 v]
    exact ⟨y₁, hy₁, y₂, hy₂, rfl⟩

/-- `substFamily ℒ₁ ℒ₂` is closed under Kleene star `∗` when `ℒ₁` is a Full AFL. -/
theorem substFamily_closed_kstar {ℒ₁ ℒ₂ : LangFamily} (h₁ : IsFullAFL ℒ₁)
    {β : Type} [Fintype β] {K : Language β}
    (hK : substFamily ℒ₁ ℒ₂ K) : substFamily ℒ₁ ℒ₂ K∗ := by
  obtain ⟨α, hfinα, L, σ, hL, hσ, rfl⟩ := hK
  refine ⟨α, hfinα, L∗, σ, h₁.closed_kstar L hL, hσ, ?_⟩
  ext y
  simp only [mem_substLang, Language.mem_kstar]
  constructor
  · rintro ⟨w, ⟨ws, rfl, hws⟩, hy⟩
    obtain ⟨ys, hlen, rfl, hys⟩ := (mem_substWord_flatten σ ws y).mp hy
    refine ⟨ys, rfl, ?_⟩
    intro z hz
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hz
    let j : Fin ws.length := ⟨i.1, by omega⟩
    refine ⟨ws.get j, hws _ (List.get_mem ws j), ?_⟩
    have hget := hys j
    rwa [show ys.get ⟨j.1, _⟩ = z from hi] at hget
  · rintro ⟨ys, rfl, hys⟩
    have hex : ∀ i : Fin ys.length, ∃ w ∈ L, ys.get i ∈ substWord σ w :=
      fun i => hys (ys.get i) (List.get_mem ys i)
    choose ws hwsL hwsMem using hex
    let wList : List (List α) := List.ofFn ws
    refine ⟨wList.flatten, ⟨wList, rfl, ?_⟩, ?_⟩
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact hwsL i
    · refine (mem_substWord_flatten σ wList ys.flatten).mpr ⟨ys, by simp [wList], rfl, ?_⟩
      intro i
      have hget_w : wList.get i = ws ⟨i.1, by simpa [wList] using i.isLt⟩ := by
        simp [wList]
      rw [hget_w]
      exact hwsMem ⟨i.1, by simpa [wList] using i.isLt⟩

-- Canonical cut-position decomposition of an index `p ≤ (homWord h x).length`.
private theorem exists_cut_position {β γ : Type} (h : γ → List β) (x : List γ)
    (p : ℕ) (hp : p ≤ (homWord h x).length) :
    ∃ (r off : ℕ), r ≤ x.length ∧
      (off = 0 ∨ ∃ hr : r < x.length, 0 < off ∧ off < (h (x.get ⟨r, hr⟩)).length) ∧
      (homWord h (x.take r)).length + off = p := by
  induction x generalizing p with
  | nil =>
    have hp0 : p = 0 := by simpa using hp
    exact ⟨0, 0, le_rfl, Or.inl rfl, by simp [hp0]⟩
  | cons c xs ih =>
    by_cases hlt : p < (h c).length
    · by_cases hp0 : p = 0
      · exact ⟨0, 0, Nat.zero_le _, Or.inl rfl, by simp [hp0]⟩
      · refine ⟨0, p, Nat.zero_le _, Or.inr ⟨Nat.zero_lt_succ _, by omega, hlt⟩, by simp⟩
    · have hp' : p - (h c).length ≤ (homWord h xs).length := by
        simp only [homWord_cons, List.length_append] at hp; omega
      obtain ⟨r, off, hr, hoff, heq⟩ := ih (p - (h c).length) hp'
      refine ⟨r + 1, off, Nat.succ_le_succ hr, ?_, ?_⟩
      · rcases hoff with rfl | ⟨hr', hpos, hlt'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Nat.succ_lt_succ hr', hpos, hlt'⟩
      · simp only [List.take_succ_cons, homWord_cons, List.length_append]
        clear hoff ih
        omega

-- Slicing a word `x` between two cut positions produces a `CutRel`-related substring of `homWord h x`.
private def mkCutState {β γ : Type} (h : γ → List β) (x : List γ)
    (r off : ℕ)
    (hoff : off = 0 ∨ ∃ hr : r < x.length, 0 < off ∧ off < (h (x.get ⟨r, hr⟩)).length) :
    CutState h :=
  if h0 : off = 0 then none
  else
    let hex := hoff.resolve_left h0
    let hr : r < x.length := hex.choose
    let hb := hex.choose_spec
    some ⟨x.get ⟨r, hr⟩, ⟨⟨off, by omega⟩, hb.1, hb.2⟩⟩

-- Slice helper `x.drop r₁ |>.take (r₂ - r₁)`.
private def listSlice {α : Type} (x : List α) (r₁ r₂ : ℕ) : List α :=
  (x.drop r₁).take (r₂ - r₁)

private theorem listSlice_append_listSlice {α : Type} (x : List α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    listSlice x a b ++ listSlice x b c = listSlice x a c :=
  drop_take_append_drop_take x hab hbc

-- Exact substring extracted from `homWord h x` between `(r₁, off₁)` and `(r₂, off₂)`.
private theorem cut_slice_rel {β γ : Type} (h : γ → List β) (x : List γ)
    {r₁ off₁ r₂ off₂ : ℕ}
    (_hr₁ : r₁ ≤ x.length) (_hr₂ : r₂ ≤ x.length)
    (h1 : off₁ = 0 ∨ ∃ hr : r₁ < x.length, 0 < off₁ ∧ off₁ < (h (x.get ⟨r₁, hr⟩)).length)
    (h2 : off₂ = 0 ∨ ∃ hr : r₂ < x.length, 0 < off₂ ∧ off₂ < (h (x.get ⟨r₂, hr⟩)).length)
    (hle : (homWord h (x.take r₁)).length + off₁ ≤ (homWord h (x.take r₂)).length + off₂)
    (hrle : r₁ ≤ r₂) :
    CutRel h (mkCutState h x r₁ off₁ h1) (mkCutState h x r₂ off₂ h2)
      (listSlice x r₁ r₂)
      (((homWord h x).drop ((homWord h (x.take r₁)).length + off₁)).take
        (((homWord h (x.take r₂)).length + off₂) - ((homWord h (x.take r₁)).length + off₁))) := by
  have hprefix : ∀ (r : ℕ) (off : ℕ)
      (ho : off = 0 ∨ ∃ hr : r < x.length, 0 < off ∧ off < (h (x.get ⟨r, hr⟩)).length),
      (homWord h x).take ((homWord h (x.take r)).length + off) =
        homWord h (x.take r) ++
          if h0 : off = 0 then []
          else (h (x.get ⟨r, (ho.resolve_left h0).choose⟩)).take off := by
    intro r off ho
    have hhw : homWord h x = homWord h (x.take r) ++ homWord h (x.drop r) := by
      rw [← homWord_append, List.take_append_drop]
    conv_lhs => rw [hhw]
    rw [List.take_append]
    have hlen1 : (homWord h (x.take r)).length ≤ (homWord h (x.take r)).length + off :=
      Nat.le_add_right _ _
    rw [List.take_of_length_le hlen1, Nat.add_sub_cancel_left]
    split_ifs with h0
    · subst h0; simp
    · let hr := (ho.resolve_left h0).choose
      have hb := (ho.resolve_left h0).choose_spec
      have hdrop : x.drop r = x.get ⟨r, hr⟩ :: x.drop (r + 1) := by
        rw [← List.getElem_cons_drop hr]; rfl
      rw [hdrop, homWord_cons, List.take_append_of_le_length (by omega)]
  -- Compare prefix lengths using `take_append_drop_take`!
  set p₁ := (homWord h (x.take r₁)).length + off₁
  set p₂ := (homWord h (x.take r₂)).length + off₂
  set seg := ((homWord h x).drop p₁).take (p₂ - p₁)
  have hstitch : (homWord h x).take p₁ ++ seg = (homWord h x).take p₂ :=
    take_append_drop_take (homWord h x) hle
  rw [hprefix r₁ off₁ h1, hprefix r₂ off₂ h2] at hstitch
  have htake_split : x.take r₂ = x.take r₁ ++ listSlice x r₁ r₂ := by
    simpa [listSlice] using (take_append_drop_take x hrle).symm
  rw [htake_split, homWord_append] at hstitch
  by_cases ho1 : off₁ = 0
  · by_cases ho2 : off₂ = 0
    · simp only [mkCutState, ho1, ho2, dite_true, CutRel]
      simp only [ho1, ho2, dite_true, List.append_nil] at hstitch
      exact List.append_cancel_left hstitch
    · simp only [mkCutState, ho1, ho2, dite_true, dite_false, CutRel]
      simp only [ho1, ho2, dite_true, dite_false, List.append_nil, List.append_assoc] at hstitch
      exact List.append_cancel_left hstitch
  · let hr1lt : r₁ < x.length := (h1.resolve_left ho1).choose
    have hb1 := (h1.resolve_left ho1).choose_spec
    by_cases ho2 : off₂ = 0
    · have hrlt : r₁ < r₂ := by
        by_contra hge
        have heq : r₁ = r₂ := by omega
        subst heq; subst ho2; omega
      have hslice_cons : listSlice x r₁ r₂ = x.get ⟨r₁, hr1lt⟩ :: listSlice x (r₁ + 1) r₂ := by
        unfold listSlice
        have hdrop : x.drop r₁ = x.get ⟨r₁, hr1lt⟩ :: x.drop (r₁ + 1) := by
          rw [← List.getElem_cons_drop hr1lt]; rfl
        rw [hdrop]
        have hsub : r₂ - r₁ = (r₂ - (r₁ + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons]
      simp only [mkCutState, ho1, ho2, dite_false, dite_true, CutRel]
      refine ⟨listSlice x (r₁ + 1) r₂, hslice_cons, ?_⟩
      simp only [ho1, ho2, dite_false, dite_true, List.append_nil] at hstitch
      rw [hslice_cons, homWord_cons] at hstitch
      have hcancel : (h (x.get ⟨r₁, hr1lt⟩)).take off₁ ++ seg =
          h (x.get ⟨r₁, hr1lt⟩) ++ homWord h (listSlice x (r₁ + 1) r₂) := by
        have hst' : homWord h (x.take r₁) ++ ((h (x.get ⟨r₁, hr1lt⟩)).take off₁ ++ seg) =
            homWord h (x.take r₁) ++ (h (x.get ⟨r₁, hr1lt⟩) ++ homWord h (listSlice x (r₁ + 1) r₂)) := by
          simpa [List.append_assoc] using hstitch
        exact List.append_cancel_left hst'
      have htd : (h (x.get ⟨r₁, hr1lt⟩)).take off₁ ++ (h (x.get ⟨r₁, hr1lt⟩)).drop off₁ =
          h (x.get ⟨r₁, hr1lt⟩) := List.take_append_drop off₁ _
      conv_rhs at hcancel => rw [← htd, List.append_assoc]
      exact List.append_cancel_left hcancel
    · let hr2lt : r₂ < x.length := (h2.resolve_left ho2).choose
      have hb2 := (h2.resolve_left ho2).choose_spec
      by_cases hreq : r₁ = r₂
      · subst hreq
        have hoffle : off₁ ≤ off₂ := by omega
        simp only [mkCutState, ho1, ho2, dite_false, CutRel]
        right
        refine ⟨trivial, hoffle, by simp [listSlice], ?_⟩
        simp only [ho1, ho2, dite_false, listSlice, Nat.sub_self, List.take_zero,
          homWord_nil, List.append_nil] at hstitch
        have hcancel : (h (x.get ⟨r₁, hr1lt⟩)).take off₁ ++ seg =
            (h (x.get ⟨r₁, hr1lt⟩)).take off₂ := by
          have hst' : homWord h (x.take r₁) ++ ((h (x.get ⟨r₁, hr1lt⟩)).take off₁ ++ seg) =
              homWord h (x.take r₁) ++ (h (x.get ⟨r₁, hr1lt⟩)).take off₂ := by
            simpa [List.append_assoc] using hstitch
          exact List.append_cancel_left hst'
        have htd := take_append_drop_take (h (x.get ⟨r₁, hr1lt⟩)) hoffle
        exact List.append_cancel_left (hcancel.trans htd.symm)
      · have hrlt : r₁ < r₂ := by omega
        have hslice_cons : listSlice x r₁ r₂ = x.get ⟨r₁, hr1lt⟩ :: listSlice x (r₁ + 1) r₂ := by
          unfold listSlice
          have hdrop : x.drop r₁ = x.get ⟨r₁, hr1lt⟩ :: x.drop (r₁ + 1) := by
            rw [← List.getElem_cons_drop hr1lt]; rfl
          rw [hdrop]
          have hsub : r₂ - r₁ = (r₂ - (r₁ + 1)) + 1 := by omega
          rw [hsub, List.take_succ_cons]
        simp only [mkCutState, ho1, ho2, dite_false, CutRel]
        left
        refine ⟨listSlice x (r₁ + 1) r₂, hslice_cons, ?_⟩
        simp only [ho1, ho2, dite_false] at hstitch
        rw [hslice_cons, homWord_cons] at hstitch
        have hcancel : (h (x.get ⟨r₁, hr1lt⟩)).take off₁ ++ seg =
            h (x.get ⟨r₁, hr1lt⟩) ++ homWord h (listSlice x (r₁ + 1) r₂) ++
              (h (x.get ⟨r₂, hr2lt⟩)).take off₂ := by
          have hst' : homWord h (x.take r₁) ++ ((h (x.get ⟨r₁, hr1lt⟩)).take off₁ ++ seg) =
              homWord h (x.take r₁) ++
                (h (x.get ⟨r₁, hr1lt⟩) ++ homWord h (listSlice x (r₁ + 1) r₂) ++
                  (h (x.get ⟨r₂, hr2lt⟩)).take off₂) := by
            simpa [List.append_assoc] using hstitch
          exact List.append_cancel_left hst'
        have htd : (h (x.get ⟨r₁, hr1lt⟩)).take off₁ ++ (h (x.get ⟨r₁, hr1lt⟩)).drop off₁ =
            h (x.get ⟨r₁, hr1lt⟩) := List.take_append_drop off₁ _
        conv_rhs at hcancel => rw [← htd, List.append_assoc, List.append_assoc]
        simpa [List.append_assoc] using List.append_cancel_left hcancel

-- Helper: any non-decreasing sequence of indices in `homWord h x` yields lexicographically
-- non-decreasing `(r, off)` cut positions (using the earliest `r` when `off = 0`).
private theorem exists_monotone_cuts {β γ : Type} (h : γ → List β) (x : List γ)
    {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂) (hp₂ : p₂ ≤ (homWord h x).length)
    {r₁ off₁ : ℕ} (hr₁ : r₁ ≤ x.length)
    (_h1 : off₁ = 0 ∨ ∃ hr : r₁ < x.length, 0 < off₁ ∧ off₁ < (h (x.get ⟨r₁, hr⟩)).length)
    (heq₁ : (homWord h (x.take r₁)).length + off₁ = p₁) :
    ∃ (r₂ off₂ : ℕ), r₁ ≤ r₂ ∧ r₂ ≤ x.length ∧
      (off₂ = 0 ∨ ∃ hr : r₂ < x.length, 0 < off₂ ∧ off₂ < (h (x.get ⟨r₂, hr⟩)).length) ∧
      (homWord h (x.take r₂)).length + off₂ = p₂ := by
  have hsplit : x = x.take r₁ ++ x.drop r₁ := (List.take_append_drop r₁ x).symm
  have hrem_le : p₂ - (homWord h (x.take r₁)).length ≤ (homWord h (x.drop r₁)).length := by
    have hlen : (homWord h x).length =
        (homWord h (x.take r₁)).length + (homWord h (x.drop r₁)).length := by
      conv_lhs => rw [hsplit, homWord_append, List.length_append]
    omega
  obtain ⟨dr, off₂, hdr, hoff₂, heq₂⟩ :=
    exists_cut_position h (x.drop r₁) (p₂ - (homWord h (x.take r₁)).length) hrem_le
  have hlen_drop : (x.drop r₁).length = x.length - r₁ := List.length_drop
  refine ⟨r₁ + dr, off₂, Nat.le_add_right r₁ dr, by omega, ?_, ?_⟩
  · rcases hoff₂ with rfl | ⟨hdrlt, hpos, hlt⟩
    · exact Or.inl rfl
    · right
      refine ⟨by omega, hpos, ?_⟩
      have hget : (x.drop r₁).get ⟨dr, hdrlt⟩ = x.get ⟨r₁ + dr, by omega⟩ := by
        simp [List.getElem_drop]
      rwa [← hget]
  · have htake : x.take (r₁ + dr) = x.take r₁ ++ (x.drop r₁).take dr := by
      simpa [Nat.add_sub_cancel_left] using (take_append_drop_take x (Nat.le_add_right r₁ dr)).symm
    rw [htake, homWord_append, List.length_append, Nat.add_assoc, heq₂]
    clear hoff₂
    omega

/-- `substFamily ℒ₁ ℒ₂` is closed under inverse homomorphisms when `ℒ₁` and `ℒ₂` are
nontrivial Full AFLs. -/
theorem substFamily_closed_invHom {ℒ₁ ℒ₂ : LangFamily}
    (h₁ : IsFullAFL ℒ₁) (h₂ : IsFullAFL ℒ₂)
    (hnt₁ : IsNontrivialFamily ℒ₁) (hnt₂ : IsNontrivialFamily ℒ₂)
    {β γ : Type} [Fintype β] [Fintype γ] (h : γ → List β) {K : Language β}
    (hK : substFamily ℒ₁ ℒ₂ K) :
    substFamily ℒ₁ ℒ₂ (invHom h K) := by
  classical
  obtain ⟨α, hfinα, L, σ, hL, hσ, rfl⟩ := hK
  -- Step 1: Handle the nonempty part `L₀ := L ⊓ { w | w ≠ [] }` via cut-state chaining.
  let L₀ : Language α := L ⊓ { w : List α | w ≠ [] }
  have hL₀ : ℒ₁ L₀ := h₁.closed_interReg L _ hL (isRegular_nonempty α)
  let S := CutState h
  let α' := S × α × S
  let hProj : α' → List α := fun e => [e.2.1]
  let Rchain : Language α' := (chainDFA (none : S) (fun s => decide (s = none))).accepts
  have hRchain : Rchain.IsRegular := ⟨Option S, inferInstance, _, rfl⟩
  let L' : Language α' := invHom hProj L₀ ⊓ Rchain
  have hL' : ℒ₁ L' := h₁.closed_interReg _ Rchain (h₁.closed_invHom hProj L₀ hL₀) hRchain
  let τ : α' → Language γ := fun e => { x : List γ | ∃ y ∈ σ e.2.1, CutRel h e.1 e.2.2 x y }
  have hτ : ∀ e : α', ℒ₂ (τ e) := by
    rintro ⟨s₁, a, s₂⟩
    cases s₁ with
    | none =>
      cases s₂ with
      | none =>
        have heq : τ (none, a, none) = invHom h (σ a) := by
          ext x
          change (∃ y ∈ σ a, y = homWord h x) ↔ homWord h x ∈ σ a
          simp
        rw [heq]
        exact h₂.closed_invHom h (σ a) (hσ a)
      | some c₂j =>
        rcases c₂j with ⟨c₂, j⟩
        have heq : τ (none, a, some ⟨c₂, j⟩) =
            (quotInvHomTransducer h [] ((h c₂).take j.1.1) []).transduce (σ a) := by
          rw [quotInvHomTransducer_transduce]
          ext x; simp [τ, CutRel]
        rw [heq]
        exact (isFullTrio_iff_closed_aTransducer ℒ₂).mp h₂.toIsFullTrio _ (σ a) (hσ a)
    | some c₁i =>
      rcases c₁i with ⟨c₁, i⟩
      cases s₂ with
      | none =>
        have heq : τ (some ⟨c₁, i⟩, a, none) =
            (quotInvHomTransducer h ((h c₁).drop i.1.1) [] [c₁]).transduce (σ a) := by
          rw [quotInvHomTransducer_transduce]
          ext x
          simp only [τ, CutRel, List.append_nil, List.singleton_append]
          constructor
          · rintro ⟨y, hy, z, rfl, rfl⟩; exact ⟨z, rfl, hy⟩
          · rintro ⟨z, rfl, hy⟩; exact ⟨_, hy, z, rfl, rfl⟩
        rw [heq]
        exact (isFullTrio_iff_closed_aTransducer ℒ₂).mp h₂.toIsFullTrio _ (σ a) (hσ a)
      | some c₂j =>
        rcases c₂j with ⟨c₂, j⟩
        let K_cross : Language γ :=
          (quotInvHomTransducer h ((h c₁).drop i.1.1) ((h c₂).take j.1.1) [c₁]).transduce (σ a)
        let K_in : Language γ :=
          if c₁ = c₂ ∧ i.1.1 ≤ j.1.1 ∧ ((h c₁).drop i.1.1).take (j.1.1 - i.1.1) ∈ σ a
          then 1 else 0
        have hK_cross : ℒ₂ K_cross :=
          (isFullTrio_iff_closed_aTransducer ℒ₂).mp h₂.toIsFullTrio _ (σ a) (hσ a)
        have hK_in : ℒ₂ K_in := by
          dsimp only [K_in]
          split_ifs
          · exact reg_subset_fullAFL h₂ hnt₂ 1 (isRegular_one γ)
          · exact reg_subset_fullAFL h₂ hnt₂ 0 (isRegular_zero γ)
        have heq : τ (some ⟨c₁, i⟩, a, some ⟨c₂, j⟩) = K_cross + K_in := by
          ext x
          change x ∈ τ (some ⟨c₁, i⟩, a, some ⟨c₂, j⟩) ↔ x ∈ K_cross ∨ x ∈ K_in
          simp only [K_cross, quotInvHomTransducer_transduce, List.singleton_append, K_in]
          constructor
          · rintro ⟨y, hy, ⟨z, rfl, rfl⟩ | ⟨rfl, hij, rfl, rfl⟩⟩
            · exact Or.inl ⟨z, rfl, hy⟩
            · refine Or.inr ?_
              have hcond : c₁ = c₁ ∧ i.1.1 ≤ j.1.1 ∧
                  ((h c₁).drop i.1.1).take (j.1.1 - i.1.1) ∈ σ a := ⟨rfl, hij, hy⟩
              simp [hcond]
          · rintro (⟨z, rfl, hy⟩ | hin)
            · exact ⟨_, hy, Or.inl ⟨z, rfl, rfl⟩⟩
            · split_ifs at hin with hcond
              · have hxnil : x = [] := hin
                subst hxnil
                exact ⟨_, hcond.2.2, Or.inr ⟨hcond.1, hcond.2.1, rfl, rfl⟩⟩
              · cases hin
        rw [heq]
        exact h₂.closed_union K_cross K_in hK_cross hK_in
  -- Prove `substLang τ L' = invHom h (substLang σ L₀)`.
  have hsound_chain : ∀ (w' : List α') (s₁ s₂ : S) (x : List γ),
      (chainDFA (none : S) (fun s => decide (s = none))).evalFrom (some s₁) w' = some s₂ →
      x ∈ substWord τ w' →
        ∃ y ∈ substWord σ (homWord hProj w'), CutRel h s₁ s₂ x y := by
    intro w'
    induction w' with
    | nil =>
      intro s₁ s₂ x hev hx
      simp only [DFA.evalFrom_nil, Option.some.injEq] at hev
      subst hev
      rw [substWord, Language.mem_one] at hx
      subst hx
      refine ⟨[], Set.mem_singleton [], ?_⟩
      cases s₁ with
      | none => rfl
      | some c₁i => exact Or.inr ⟨rfl, le_rfl, rfl, by simp⟩
    | cons e es ih =>
      intro s₁ s₂ x hev hx
      rw [DFA.evalFrom_cons] at hev
      change (chainDFA (none : S) (fun s => decide (s = none))).evalFrom
        (if e.1 = s₁ then some e.2.2 else none) es = some s₂ at hev
      split_ifs at hev with he1
      · obtain ⟨x₁, ⟨y₁, hy₁, hrel₁⟩, x₂, hx₂, rfl⟩ := Language.mem_mul.mp hx
        obtain ⟨y₂, hy₂, hrel₂⟩ := ih e.2.2 s₂ x₂ hev hx₂
        refine ⟨y₁ ++ y₂, ?_, ?_⟩
        · simp only [homWord_cons, hProj, List.singleton_append, substWord]
          exact ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        · rw [← he1]
          exact CutRel.trans hrel₁ hrel₂
      · rw [chainDFA_dead] at hev; cases hev
  have hbuild_chain : ∀ (w : List α), w ≠ [] →
      ∀ (x : List γ) (r₁ off₁ : ℕ)
        (hr₁ : r₁ ≤ x.length)
        (h1 : off₁ = 0 ∨ ∃ hr : r₁ < x.length, 0 < off₁ ∧ off₁ < (h (x.get ⟨r₁, hr⟩)).length),
        (homWord h x).drop ((homWord h (x.take r₁)).length + off₁) ∈ substWord σ w →
        ∃ w' : List α', homWord hProj w' = w ∧
          (chainDFA (none : S) (fun s => decide (s = none))).evalFrom
            (some (mkCutState h x r₁ off₁ h1)) w' = some none ∧
          listSlice x r₁ x.length ∈ substWord τ w' := by
    intro w
    induction w with
    | nil => intro hne; exact absurd rfl hne
    | cons a ws ih =>
      intro _ x r₁ off₁ hr₁ h1 hmem
      set p₁ := (homWord h (x.take r₁)).length + off₁
      set p_end := (homWord h x).length
      have hp₁_le : p₁ ≤ p_end := by
        rcases h1 with rfl | ⟨hr1lt, _, hlt⟩
        · simp only [p₁, p_end, Nat.add_zero]
          have hsp : x = x.take r₁ ++ x.drop r₁ := (List.take_append_drop r₁ x).symm
          conv_rhs => rw [hsp, homWord_append, List.length_append]
          exact Nat.le_add_right _ _
        · have hsp : x = x.take r₁ ++ x.get ⟨r₁, hr1lt⟩ :: x.drop (r₁ + 1) := by
            conv_lhs => rw [← List.take_append_drop r₁ x, ← List.getElem_cons_drop hr1lt]
            rfl
          change p₁ ≤ (homWord h x).length
          conv_rhs => rw [hsp, homWord_append, homWord_cons, List.length_append, List.length_append]
          omega
      cases ws with
      | nil =>
        rw [substWord_singleton] at hmem
        have hrel := cut_slice_rel h x hr₁ le_rfl h1 (Or.inl rfl)
          (by simpa [List.take_length] using hp₁_le) hr₁
        have hseg : ((homWord h x).drop p₁).take
            ((homWord h (x.take x.length)).length + 0 - p₁) = (homWord h x).drop p₁ := by
          simp only [List.take_length, Nat.add_zero]
          exact List.take_of_length_le (by simp [p₁])
        rw [hseg] at hrel
        have hmk_end : mkCutState h x x.length 0 (Or.inl rfl) = none := rfl
        rw [hmk_end] at hrel
        refine ⟨[(mkCutState h x r₁ off₁ h1, a, none)], by simp [hProj], ?_, ?_⟩
        · rw [DFA.evalFrom_singleton]
          change (if mkCutState h x r₁ off₁ h1 = mkCutState h x r₁ off₁ h1 then some none else none) =
            some none
          simp
        · rw [substWord_singleton]
          exact ⟨(homWord h x).drop p₁, hmem, hrel⟩
      | cons b ws' =>
        obtain ⟨y₁, hy₁, y₂, hy₂, heq_y⟩ := Language.mem_mul.mp hmem
        have hp₂_le : p₁ + y₁.length ≤ p_end := by
          have hlen := congr_arg List.length heq_y
          simp only [List.length_append, List.length_drop] at hlen
          omega
        obtain ⟨r₂, off₂, hr12, hr₂, h2, heq₂⟩ :=
          exists_monotone_cuts h x (Nat.le_add_right p₁ y₁.length) hp₂_le hr₁ h1 rfl
        have hy₁_eq : ((homWord h x).drop p₁).take (p₁ + y₁.length - p₁) = y₁ := by
          rw [Nat.add_sub_cancel_left, ← heq_y, List.take_left]
        have hy₂_eq : (homWord h x).drop (p₁ + y₁.length) = y₂ := by
          rw [← List.drop_drop, ← heq_y, List.drop_left]
        have hrel₁ := cut_slice_rel h x hr₁ hr₂ h1 h2
          (by omega) hr12
        rw [heq₂, hy₁_eq] at hrel₁
        have hy₂_mem : (homWord h x).drop ((homWord h (x.take r₂)).length + off₂) ∈
            substWord σ (b :: ws') := by
          rw [heq₂, hy₂_eq]; exact hy₂
        obtain ⟨ws'', hproj, hev, hsub⟩ :=
          ih (List.cons_ne_nil b ws') x r₂ off₂ hr₂ h2 hy₂_mem
        refine ⟨(mkCutState h x r₁ off₁ h1, a, mkCutState h x r₂ off₂ h2) :: ws'',
          by simp [hProj, hproj], ?_, ?_⟩
        · rw [DFA.evalFrom_cons]
          change (chainDFA (none : S) (fun s => decide (s = none))).evalFrom
            (if mkCutState h x r₁ off₁ h1 = mkCutState h x r₁ off₁ h1
             then some (mkCutState h x r₂ off₂ h2) else none) ws'' = some none
          simp only [ite_true]
          exact hev
        · refine ⟨listSlice x r₁ r₂, ⟨y₁, hy₁, hrel₁⟩, listSlice x r₂ x.length, hsub, ?_⟩
          exact listSlice_append_listSlice x hr12 hr₂
  have hpart0 : substLang τ L' = invHom h (substLang σ L₀) := by
    ext x
    simp only [mem_substLang, mem_invHom]
    constructor
    · rintro ⟨w', ⟨hwL₀, ⟨sf, hev, hacc⟩⟩, hx⟩
      have hsf : sf = none := by simpa using hacc
      subst hsf
      obtain ⟨y, hy, hrel⟩ := hsound_chain w' none none x hev hx
      simp only [CutRel] at hrel
      rw [← hrel]
      exact ⟨homWord hProj w', hwL₀, hy⟩
    · rintro ⟨w, ⟨hwL, hwne⟩, hmem⟩
      have hmem0 : (homWord h x).drop ((homWord h (x.take 0)).length + 0) ∈ substWord σ w := by
        simpa using hmem
      obtain ⟨w', hproj, hev, hsub⟩ := hbuild_chain w hwne x 0 0 (Nat.zero_le _) (Or.inl rfl) hmem0
      have hslice_all : listSlice x 0 x.length = x := by
        simp [listSlice]
      rw [hslice_all] at hsub
      refine ⟨w', ⟨?_, ?_⟩, hsub⟩
      · change homWord hProj w' ∈ L₀
        rw [hproj]
        exact ⟨hwL, hwne⟩
      · exact ⟨none, hev, rfl⟩
  have hsf0 : substFamily ℒ₁ ℒ₂ (invHom h (substLang σ L₀)) :=
    ⟨α', inferInstance, L', τ, hL', hτ, hpart0⟩
  -- Step 2: Combine with `invHom h 1` if `[] ∈ L`.
  by_cases hnil : [] ∈ L
  · let Reps : Language γ := invHom h (1 : Language β)
    have hReps_reg : Reps.IsRegular := isRegular_invHom h (isRegular_one β)
    have hReps_sf : substFamily ℒ₁ ℒ₂ Reps := by
      refine ⟨Unit, inferInstance, {[()]}, fun _ => Reps,
        reg_subset_fullAFL h₁ hnt₁ {[()]} (isRegular_singleton [()]),
        fun _ => reg_subset_fullAFL h₂ hnt₂ Reps hReps_reg, ?_⟩
      ext x
      simp only [mem_substLang]
      constructor
      · rintro ⟨w, hw, hx⟩
        have hweq : w = [()] := hw
        subst hweq
        simpa [substWord] using hx
      · intro hx
        exact ⟨[()], Set.mem_singleton _, by simpa [substWord] using hx⟩
    have hunion : invHom h (substLang σ L) = invHom h (substLang σ L₀) + Reps := by
      ext x
      simp only [mem_invHom, mem_substLang, Language.mem_add, Reps, Language.mem_one, L₀]
      constructor
      · rintro ⟨w, hwL, hmem⟩
        by_cases hw : w = []
        · subst hw
          rw [substWord, Language.mem_one] at hmem
          exact Or.inr hmem
        · exact Or.inl ⟨w, ⟨hwL, hw⟩, hmem⟩
      · rintro (⟨w, ⟨hwL, _⟩, hmem⟩ | h0)
        · exact ⟨w, hwL, hmem⟩
        · exact ⟨[], hnil, by rw [h0]; exact Set.mem_singleton []⟩
    rw [hunion]
    exact substFamily_closed_union h₁.toIsFullSemiAFL hsf0 hReps_sf
  · have hLeq : L₀ = L := by
      ext w
      constructor
      · exact fun h => h.1
      · intro hw
        exact ⟨hw, fun h0 => hnil (h0 ▸ hw)⟩
    rwa [hLeq] at hsf0

/-- **AFL Substitution Composition Theorem (Ginsburg–Greibach 1969):**
If `ℒ₁` and `ℒ₂` are nontrivial Full AFLs, then their substitution composition
`substFamily ℒ₁ ℒ₂` (`Subst(ℒ₁, ℒ₂)`) is a Full AFL. -/
theorem substFamily_isFullAFL {ℒ₁ ℒ₂ : LangFamily}
    (h₁ : IsFullAFL ℒ₁) (h₂ : IsFullAFL ℒ₂)
    (hnt₁ : IsNontrivialFamily ℒ₁) (hnt₂ : IsNontrivialFamily ℒ₂) :
    IsFullAFL (substFamily ℒ₁ ℒ₂) where
  closed_hom := fun h _ hK => substFamily_closed_hom h₂.toIsFullTrio h hK
  closed_invHom := fun h _ hK => substFamily_closed_invHom h₁ h₂ hnt₁ hnt₂ h hK
  closed_interReg := fun _ _ hK hR =>
    substFamily_closed_interReg h₁.toIsFullTrio h₂.toIsFullTrio hK hR
  closed_union := fun _ _ hK₁ hK₂ => substFamily_closed_union h₁.toIsFullSemiAFL hK₁ hK₂
  closed_concat := fun _ _ hK₁ hK₂ => substFamily_closed_concat h₁ hK₁ hK₂
  closed_kstar := fun _ hK => substFamily_closed_kstar h₁ hK

end PNP.GG69AFLClosureAndCharacterizationCore

