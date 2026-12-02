/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IntuitionisticSequentLJAndHarropCore

/-!
# The Buss–Mints Feasible Disjunction Property for `IPC-Frege`

This module formalizes the polynomial-time disjunction property of intuitionistic propositional
logic in the style of Buss and Mints (*The Complexity of the Disjunction and Existential
Properties in Intuitionistic Logic*, *Ann. Pure Appl. Logic* 99(1–3):93–104, 1999,
`doi:10.1016/S0168-0072(99)00002-0`): from an `IPC-Frege` derivation of `A ∨ B` from Harrop
hypotheses one computes, without cut elimination, a bit selecting a disjunct together with an
`IPC-Frege` derivation of that disjunct whose length is linear in the size of the input.

## Method

Let `π` derive `A ∨ B` from Harrop hypotheses `Γ`, and let `F` be the list of all subformula
occurrences of `Γ` and of the lines of `π` (so `F.length` is the total symbol size). Starting from
the lines of `π` followed by the hypotheses, the procedure `saturate` repeatedly appends a formula
`Y ∈ F` that is not yet derived but follows from derived formulas by

* modus ponens (`1` new line),
* a one-premise axiom application `X → Y` (`2` new lines), or
* a two-premise axiom application `X → (X' → Y)` (`3` new lines).

Each round adds a new member of `F`, so at most `F.length` rounds occur and the final list `D`
is a valid derivation with at most `π.lines + Γ.length + 3 * F.length` lines. At the fixed point,
membership in `D` satisfies the closure conditions `SlashClosed` of
`PNP.IntuitionisticSequentLJAndHarropCore` over `F`, so the decidable slash `slashB` relative to
`D` is sound for every line of `π`. In particular `A ∨ B` is slashed, hence `A` or `B` is slashed,
hence lies in `D`. The selection bit `bussMintsSelect π` evaluates the slash of `A`.

## Main Results

- `bussMintsSelect_correct`: the selected disjunct belongs to the saturated derivation.
- `bussMints_fdp` / `bussMints_harrop_fdp`: explicit derivations `π_A` or `π_B` with
  `lines ≤ π.lines + Γ.length + 3 * (listSize Γ + π.symbolSize)`.
- `bussMints_rounds_le` and `bussMints_cost_bound`: the saturation stops after at most
  `F.length` rounds; each round inspects at most `F.length * (F.length + 1)² * (|D| + 1)`
  candidate premises and membership comparisons (a combinatorial cost model, not a
  machine-level running-time theorem). Every line of the output has size at most
  `3 * F.length + 2`, so the output symbol size is polynomial as well.
- `bussMints_harrop_rule`: the feasible Harrop rule `⊢ H → B ∨ C` implies
  `⊢ (H → B) ∨ (H → C)` for Harrop `H`, with a linear-size output derivation, and
  `bussMints_visser_harrop_rule`, its extension under an outer disjunction.
- `bussMints_lj_fdp`: the feasible disjunction property transferred to DAG-like `LJ` with cut.
-/

namespace PNP.BussMintsLocalSearchDPAlgorithm

open PNP.IntuitionisticFrege PNP.IntuitionisticSequentLJ

/-! ## Section 1: Subformula Regions -/

/-- All subformula occurrences of `φ` (with repetitions), in prefix order. -/
def subformulas : IPCForm → List IPCForm
  | .var p => [.var p]
  | .bot => [.bot]
  | .imp A B => .imp A B :: (subformulas A ++ subformulas B)
  | .conj A B => .conj A B :: (subformulas A ++ subformulas B)
  | .disj A B => .disj A B :: (subformulas A ++ subformulas B)

/-- The number of subformula occurrences equals the symbol size. -/
theorem subformulas_length : ∀ φ : IPCForm, (subformulas φ).length = φ.size
  | .var _ => rfl
  | .bot => rfl
  | .imp A B => by
      simp [subformulas, IPCForm.size, subformulas_length A, subformulas_length B]; omega
  | .conj A B => by
      simp [subformulas, IPCForm.size, subformulas_length A, subformulas_length B]; omega
  | .disj A B => by
      simp [subformulas, IPCForm.size, subformulas_length A, subformulas_length B]; omega

/-- Every formula is among its own subformulas. -/
theorem self_mem_subformulas (φ : IPCForm) : φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

/-- The subformula list is closed under immediate subformulas. -/
theorem subformulas_closed : ∀ (φ ψ : IPCForm), ψ ∈ subformulas φ →
    (∀ A B, ψ = .imp A B ∨ ψ = .conj A B ∨ ψ = .disj A B →
      A ∈ subformulas φ ∧ B ∈ subformulas φ)
  | .var p, ψ, h, A, B, hψ => by
      simp only [subformulas, List.mem_singleton] at h
      subst h; rcases hψ with h | h | h <;> cases h
  | .bot, ψ, h, A, B, hψ => by
      simp only [subformulas, List.mem_singleton] at h
      subst h; rcases hψ with h | h | h <;> cases h
  | .imp C D, ψ, h, A, B, hψ => by
      simp only [subformulas, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · rcases hψ with h | h | h <;> cases h
        exact ⟨Or.inr (Or.inl (self_mem_subformulas _)), Or.inr (Or.inr (self_mem_subformulas _))⟩
      · have := subformulas_closed C ψ h A B hψ; exact ⟨Or.inr (Or.inl this.1), Or.inr (Or.inl this.2)⟩
      · have := subformulas_closed D ψ h A B hψ; exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩
  | .conj C D, ψ, h, A, B, hψ => by
      simp only [subformulas, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · rcases hψ with h | h | h <;> cases h
        exact ⟨Or.inr (Or.inl (self_mem_subformulas _)), Or.inr (Or.inr (self_mem_subformulas _))⟩
      · have := subformulas_closed C ψ h A B hψ; exact ⟨Or.inr (Or.inl this.1), Or.inr (Or.inl this.2)⟩
      · have := subformulas_closed D ψ h A B hψ; exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩
  | .disj C D, ψ, h, A, B, hψ => by
      simp only [subformulas, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · rcases hψ with h | h | h <;> cases h
        exact ⟨Or.inr (Or.inl (self_mem_subformulas _)), Or.inr (Or.inr (self_mem_subformulas _))⟩
      · have := subformulas_closed C ψ h A B hψ; exact ⟨Or.inr (Or.inl this.1), Or.inr (Or.inl this.2)⟩
      · have := subformulas_closed D ψ h A B hψ; exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩

/-- The subformula region of a list of formulas. -/
def subRegion (L : List IPCForm) : List IPCForm :=
  L.flatMap subformulas

/-- The region has exactly `listSize L` entries. -/
theorem subRegion_length (L : List IPCForm) : (subRegion L).length = IPCForm.listSize L := by
  induction L with
  | nil => rfl
  | cons φ L ih =>
      simp only [subRegion, List.flatMap_cons, List.length_append, subformulas_length] at ih ⊢
      simp only [IPCForm.listSize, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Every member of `L` lies in its region. -/
theorem mem_subRegion {L : List IPCForm} {φ : IPCForm} (h : φ ∈ L) : φ ∈ subRegion L :=
  List.mem_flatMap.2 ⟨φ, h, self_mem_subformulas φ⟩

/-- The region is closed under immediate subformulas. -/
theorem subRegion_closed {L : List IPCForm} {ψ : IPCForm} (h : ψ ∈ subRegion L) (A B : IPCForm)
    (hψ : ψ = .imp A B ∨ ψ = .conj A B ∨ ψ = .disj A B) : A ∈ subRegion L ∧ B ∈ subRegion L := by
  obtain ⟨φ, hφ, hψφ⟩ := List.mem_flatMap.1 h
  have := subformulas_closed φ ψ hψφ A B hψ
  exact ⟨List.mem_flatMap.2 ⟨φ, hφ, this.1⟩, List.mem_flatMap.2 ⟨φ, hφ, this.2⟩⟩

/-- Every subformula occurrence of `φ` is no larger than `φ`. -/
theorem size_le_of_mem_subformulas : ∀ {φ ψ : IPCForm}, ψ ∈ subformulas φ → ψ.size ≤ φ.size
  | .var _, ψ, h => by simp only [subformulas, List.mem_singleton] at h; rw [h]
  | .bot, ψ, h => by simp only [subformulas, List.mem_singleton] at h; rw [h]
  | .imp A B, ψ, h => by
      simp only [subformulas, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact Nat.le_refl _
      · have := size_le_of_mem_subformulas h; simp only [IPCForm.size]; omega
      · have := size_le_of_mem_subformulas h; simp only [IPCForm.size]; omega
  | .conj A B, ψ, h => by
      simp only [subformulas, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact Nat.le_refl _
      · have := size_le_of_mem_subformulas h; simp only [IPCForm.size]; omega
      · have := size_le_of_mem_subformulas h; simp only [IPCForm.size]; omega
  | .disj A B, ψ, h => by
      simp only [subformulas, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact Nat.le_refl _
      · have := size_le_of_mem_subformulas h; simp only [IPCForm.size]; omega
      · have := size_le_of_mem_subformulas h; simp only [IPCForm.size]; omega

/-- A member of a list has size at most the total symbol size of the list. -/
theorem size_le_listSize {L : List IPCForm} {φ : IPCForm} (h : φ ∈ L) :
    φ.size ≤ IPCForm.listSize L :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- Every member of the region of `L` has size at most `listSize L`. -/
theorem size_le_of_mem_subRegion {L : List IPCForm} {ψ : IPCForm} (h : ψ ∈ subRegion L) :
    ψ.size ≤ IPCForm.listSize L := by
  obtain ⟨φ, hφ, hψ⟩ := List.mem_flatMap.1 h
  exact Nat.le_trans (size_le_of_mem_subformulas hψ) (size_le_listSize hφ)

/-- `listSize` of an append. -/
theorem listSize_append (L₁ L₂ : List IPCForm) :
    IPCForm.listSize (L₁ ++ L₂) = IPCForm.listSize L₁ + IPCForm.listSize L₂ := by
  simp [IPCForm.listSize]

/-! ## Section 2: One-Step Justification Search (Generic Hilbert Calculi) -/

section Generic

variable {α : Type} [DecidableEq α] (H : HilbertSig α)

/-- Appending justified lines `G` after `L` is a growth step of `G.length` lines. -/
theorem grows_lines' {Γ L G : List α} (h : H.linesOK Γ L G = true) :
    H.Grows Γ L (L ++ G) G.length := by
  refine ⟨fun hv => ?_, List.prefix_append _ _, by simp⟩
  unfold HilbertSig.Valid at *
  rw [H.linesOK_append, hv, Bool.true_and, List.nil_append, h]

/-- Search for a one-step justification of `Y` from derived lines `D` with premises drawn from
the region `F`, returning the lines to append: modus ponens (`[Y]`), a one-premise axiom
application (`[X → Y, Y]`), or a two-premise axiom application (`[X → (X' → Y), X' → Y, Y]`). -/
def justify (F D : List α) (Y : α) : Option (List α) :=
  if F.any (fun X => decide (X ∈ D) && decide (H.imp X Y ∈ D)) then some [Y] else
    match F.find? (fun X => decide (X ∈ D) && H.isAx (H.imp X Y)) with
    | some X => some [H.imp X Y, Y]
    | none =>
        match (F.flatMap (fun X => F.map (Prod.mk X))).find?
            (fun q => decide (q.1 ∈ D) && decide (q.2 ∈ D) && H.isAx (H.imp q.1 (H.imp q.2 Y))) with
        | some q => some [H.imp q.1 (H.imp q.2 Y), H.imp q.2 Y, Y]
        | none => none

/-- Soundness of `justify`: the returned lines are justified after `D`, contain `Y`, number at
most `3`, and each is `Y`, `X → Y`, or `X → (X' → Y)` for premises `X, X' ∈ F`. -/
theorem justify_sound {Γ F D : List α} {Y : α} {G : List α} (h : justify H F D Y = some G) :
    H.linesOK Γ D G = true ∧ Y ∈ G ∧ G.length ≤ 3 ∧
      ∀ z ∈ G, z = Y ∨ ∃ X ∈ F, ∃ X' ∈ F, z = H.imp X Y ∨ z = H.imp X (H.imp X' Y) := by
  unfold justify at h
  by_cases h₁ : F.any (fun X => decide (X ∈ D) && decide (H.imp X Y ∈ D)) = true
  · simp only [h₁, ↓reduceIte, Option.some.injEq] at h
    subst h
    obtain ⟨X, -, hX⟩ := List.any_eq_true.1 h₁
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hX
    refine ⟨?_, by simp, by simp, by simp⟩
    simp only [HilbertSig.linesOK, Bool.and_true]
    exact H.lineOK_mp Γ hX.1 hX.2
  · simp only [h₁, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : F.find? (fun X => decide (X ∈ D) && H.isAx (H.imp X Y)) with
    | some X =>
        rw [hf] at h
        simp only [Option.some.injEq] at h
        subst h
        have hXF := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        refine ⟨?_, by simp, by simp, ?_⟩
        · simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
          exact ⟨H.lineOK_ax Γ D hp.2, H.lineOK_mp Γ (ψ := X) (by simp [hp.1]) (by simp)⟩
        · intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact Or.inr ⟨X, hXF, X, hXF, Or.inl rfl⟩
          · exact Or.inl rfl
    | none =>
        rw [hf] at h
        cases hq : (F.flatMap (fun X => F.map (Prod.mk X))).find?
            (fun q => decide (q.1 ∈ D) && decide (q.2 ∈ D) && H.isAx (H.imp q.1 (H.imp q.2 Y))) with
        | none => rw [hq] at h; cases h
        | some q =>
            rw [hq] at h
            simp only [Option.some.injEq] at h
            subst h
            have hqm := List.mem_of_find?_eq_some hq
            have hp := List.find?_some hq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            obtain ⟨⟨hX, hX'⟩, hax⟩ := hp
            obtain ⟨X, hXF, hq'⟩ := List.mem_flatMap.1 hqm
            obtain ⟨X', hX'F, hqe⟩ := List.mem_map.1 hq'
            subst hqe
            simp only at hX hX' hax
            refine ⟨?_, by simp, by simp, ?_⟩
            · simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
              refine ⟨H.lineOK_ax Γ D hax, ?_, ?_⟩
              · exact H.lineOK_mp Γ (ψ := X) (by simp [hX]) (by simp)
              · exact H.lineOK_mp Γ (ψ := X') (by simp [hX']) (by simp)
            · intro z hz
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact Or.inr ⟨X, hXF, X', hX'F, Or.inr rfl⟩
              · exact Or.inr ⟨X', hX'F, X', hX'F, Or.inl rfl⟩
              · exact Or.inl rfl

/-- Completeness of `justify` for modus ponens with premise in `F`. -/
theorem justify_mp {F D : List α} {X Y : α} (hXF : X ∈ F) (hX : X ∈ D)
    (hXY : H.imp X Y ∈ D) : (justify H F D Y).isSome = true := by
  have h₁ : F.any (fun X => decide (X ∈ D) && decide (H.imp X Y ∈ D)) = true :=
    List.any_eq_true.2 ⟨X, hXF, by simp [hX, hXY]⟩
  simp [justify, h₁]

/-- Completeness of `justify` for one-premise axiom applications with premise in `F`. -/
theorem justify_ax1 {F D : List α} {X Y : α} (hXF : X ∈ F) (hX : X ∈ D)
    (hax : H.isAx (H.imp X Y) = true) : (justify H F D Y).isSome = true := by
  unfold justify
  split
  · rfl
  · have hfs : (F.find? (fun X => decide (X ∈ D) && H.isAx (H.imp X Y))).isSome = true :=
      List.find?_isSome.2 ⟨X, hXF, by simp [hX, hax]⟩
    cases hf : F.find? (fun X => decide (X ∈ D) && H.isAx (H.imp X Y)) with
    | none => rw [hf] at hfs; cases hfs
    | some _ => rfl

/-- Completeness of `justify` for two-premise axiom applications with premises in `F`. -/
theorem justify_ax2 {F D : List α} {X X' Y : α} (hXF : X ∈ F) (hX'F : X' ∈ F)
    (hX : X ∈ D) (hX' : X' ∈ D) (hax : H.isAx (H.imp X (H.imp X' Y)) = true) :
    (justify H F D Y).isSome = true := by
  unfold justify
  split
  · rfl
  · cases hf : F.find? (fun X => decide (X ∈ D) && H.isAx (H.imp X Y)) with
    | some _ => rfl
    | none =>
        have hqs : ((F.flatMap (fun X => F.map (Prod.mk X))).find?
            (fun q => decide (q.1 ∈ D) && decide (q.2 ∈ D) &&
              H.isAx (H.imp q.1 (H.imp q.2 Y)))).isSome = true :=
          List.find?_isSome.2 ⟨(X, X'), List.mem_flatMap.2 ⟨X, hXF, List.mem_map.2 ⟨X', hX'F, rfl⟩⟩,
            by simp [hX, hX', hax]⟩
        cases hq : (F.flatMap (fun X => F.map (Prod.mk X))).find?
            (fun q => decide (q.1 ∈ D) && decide (q.2 ∈ D) && H.isAx (H.imp q.1 (H.imp q.2 Y))) with
        | none => rw [hq] at hqs; cases hqs
        | some _ => rfl

/-! ## Section 3: Saturation to a Fixed Point (Generic Hilbert Calculi) -/

/-- Find a not-yet-derived member of the region `F` with a one-step justification, returning
the lines to append. -/
def findNew (F D : List α) : Option (List α) :=
  match F.find? (fun Y => !decide (Y ∈ D) && (justify H F D Y).isSome) with
  | some Y => justify H F D Y
  | none => none

/-- Soundness of `findNew`: the appended lines are justified, number at most `3`, contain a new
member of `F`, and are built from members of `F`. -/
theorem findNew_sound {Γ F D G : List α} (h : findNew H F D = some G) :
    H.linesOK Γ D G = true ∧ G.length ≤ 3 ∧ (∃ Y ∈ F, Y ∉ D ∧ Y ∈ G) ∧
      ∀ z ∈ G, ∃ Y ∈ F, z = Y ∨ ∃ X ∈ F, ∃ X' ∈ F, z = H.imp X Y ∨ z = H.imp X (H.imp X' Y) := by
  unfold findNew at h
  cases hf : F.find? (fun Y => !decide (Y ∈ D) && (justify H F D Y).isSome) with
  | none => rw [hf] at h; cases h
  | some Y =>
      rw [hf] at h
      have hY := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      have hs := justify_sound H (Γ := Γ) h
      exact ⟨hs.1, hs.2.2.1, ⟨Y, hY, hp.1, hs.2.1⟩, fun z hz => ⟨Y, hY, hs.2.2.2 z hz⟩⟩

/-- At a fixed point (`findNew F D = none`), every non-derived member of `F` has no one-step
justification. -/
theorem findNew_none {F D : List α} (h : findNew H F D = none) {Y : α} (hY : Y ∈ F) :
    Y ∈ D ∨ justify H F D Y = none := by
  unfold findNew at h
  cases hf : F.find? (fun Y => !decide (Y ∈ D) && (justify H F D Y).isSome) with
  | some Y' =>
      rw [hf] at h
      simp only at h
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, h] at hp
      cases hp.2
  | none =>
      have := List.find?_eq_none.1 hf Y hY
      by_cases hD : Y ∈ D
      · exact Or.inl hD
      · right
        simp only [hD, decide_false, Bool.not_false, Bool.true_and, Bool.not_eq_true,
          Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
        exact this

/-- Saturate `D` with fresh justified members of `F`, for at most `n` rounds. -/
def saturate (F : List α) : Nat → List α → List α
  | 0, D => D
  | n + 1, D =>
      match findNew H F D with
      | none => D
      | some G => saturate F n (D ++ G)

/-- Number of saturation rounds actually performed with fuel `n`. -/
def roundsUsed (F : List α) : Nat → List α → Nat
  | 0, _ => 0
  | n + 1, D =>
      match findNew H F D with
      | none => 0
      | some G => roundsUsed F n (D ++ G) + 1

/-- Number of members of `F` (with multiplicity) not yet derived. -/
def missing (F D : List α) : Nat :=
  (F.filter (fun Y => !decide (Y ∈ D))).length

/-- Adding lines containing a new member of `F` strictly decreases `missing`. -/
theorem missing_lt {F D G : List α} {Y : α} (hY : Y ∈ F) (hD : Y ∉ D) (hG : Y ∈ G) :
    missing F (D ++ G) < missing F D := by
  unfold missing
  have hsub : (F.filter (fun Y => !decide (Y ∈ D ++ G))).Sublist
      (F.filter (fun Y => !decide (Y ∈ D))) := by
    apply List.monotone_filter_right
    intro x hx
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append, not_or] at hx ⊢
    exact hx.1
  rcases Nat.lt_or_eq_of_le hsub.length_le with h | h
  · exact h
  · exfalso
    have heq := hsub.eq_of_length h
    have h₁ : Y ∈ F.filter (fun Y => !decide (Y ∈ D)) := by simp [hY, hD]
    rw [← heq] at h₁
    simp [hG] at h₁

/-- `missing F D ≤ F.length`. -/
theorem missing_le (F D : List α) : missing F D ≤ F.length :=
  List.length_filter_le _ _

/-- Saturation is a growth step of at most `3 * n` lines. -/
theorem saturate_grows (Γ F : List α) :
    ∀ (n : Nat) (D : List α), H.Grows Γ D (saturate H F n D) (3 * n)
  | 0, D => H.grows_refl Γ D
  | n + 1, D => by
      unfold saturate
      cases hf : findNew H F D with
      | none => exact H.grows_mono (H.grows_refl Γ D) (Nat.zero_le _)
      | some G =>
          have hs := findNew_sound H (Γ := Γ) hf
          have g₁ : H.Grows Γ D (D ++ G) 3 := H.grows_mono (grows_lines' H hs.1) hs.2.1
          exact H.grows_mono (H.grows_trans g₁ (saturate_grows Γ F n (D ++ G))) (by omega)

/-- Saturation adds only lines of size at most `3 * S + 2` when every member of `F` has size at
most `S`, for any size function with `sz (X → Y) = 1 + sz X + sz Y`. -/
theorem saturate_size (sz : α → Nat) (hsz : ∀ a b, sz (H.imp a b) = 1 + sz a + sz b)
    (F : List α) (S : Nat) (hF : ∀ y ∈ F, sz y ≤ S) :
    ∀ (n : Nat) (D : List α), (∀ x ∈ D, sz x ≤ 3 * S + 2) →
      ∀ x ∈ saturate H F n D, sz x ≤ 3 * S + 2
  | 0, _, hD => hD
  | n + 1, D, hD => by
      unfold saturate
      cases hf : findNew H F D with
      | none => exact hD
      | some G =>
          have hs := findNew_sound H (Γ := []) hf
          refine saturate_size sz hsz F S hF n (D ++ G) ?_
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hD x hx
          · obtain ⟨Y, hY, hz⟩ := hs.2.2.2 x hx
            have hYs := hF Y hY
            rcases hz with rfl | ⟨X, hX, X', hX', rfl | rfl⟩
            · omega
            · have := hF X hX; rw [hsz]; omega
            · have := hF X hX; have := hF X' hX'; rw [hsz, hsz]; omega

/-- With enough fuel, saturation reaches a fixed point. -/
theorem saturate_fixed (F : List α) :
    ∀ (n : Nat) (D : List α), missing F D ≤ n → findNew H F (saturate H F n D) = none
  | 0, D, h => by
      unfold saturate
      cases hf : findNew H F D with
      | none => rfl
      | some G =>
          obtain ⟨_, _, ⟨Y, hY, hD, hG⟩, _⟩ := findNew_sound H (Γ := []) hf
          have := missing_lt hY hD hG
          omega
  | n + 1, D, h => by
      unfold saturate
      cases hf : findNew H F D with
      | none => exact hf
      | some G =>
          obtain ⟨_, _, ⟨Y, hY, hD, hG⟩, _⟩ := findNew_sound H (Γ := []) hf
          exact saturate_fixed F n (D ++ G) (by have := missing_lt hY hD hG; omega)

/-- The number of rounds used is at most `missing F D`. -/
theorem roundsUsed_le (F : List α) :
    ∀ (n : Nat) (D : List α), roundsUsed H F n D ≤ missing F D
  | 0, _ => Nat.zero_le _
  | n + 1, D => by
      unfold roundsUsed
      cases hf : findNew H F D with
      | none => exact Nat.zero_le _
      | some G =>
          obtain ⟨_, _, ⟨Y, hY, hD, hG⟩, _⟩ := findNew_sound H (Γ := []) hf
          have := missing_lt hY hD hG
          have := roundsUsed_le F n (D ++ G)
          simp only
          omega

end Generic

/-! ## Section 4: Slash Closure at the Fixed Point -/

/-- The decidable slash relative to a Boolean provability predicate `p`. -/
def slashB (p : IPCForm → Bool) : IPCForm → Bool
  | .var v => p (.var v)
  | .bot => p .bot
  | .imp A B => p (.imp A B) && (!slashB p A || slashB p B)
  | .conj A B => slashB p A && slashB p B
  | .disj A B => slashB p A || slashB p B

/-- `slashB` decides the slash `Slash` of `PNP.IntuitionisticSequentLJAndHarropCore`. -/
theorem slashB_iff (p : IPCForm → Bool) : ∀ X : IPCForm,
    slashB p X = true ↔ Slash (fun Y => p Y = true) X
  | .var _ => Iff.rfl
  | .bot => Iff.rfl
  | .imp A B => by
      simp only [slashB, Slash, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        ← slashB_iff p A, ← slashB_iff p B]
      constructor
      · rintro ⟨h₁, h₂ | h₂⟩
        · exact ⟨h₁, fun h => by rw [h] at h₂; cases h₂⟩
        · exact ⟨h₁, fun _ => h₂⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨h₁, ?_⟩
        cases h : slashB p A
        · exact Or.inl rfl
        · exact Or.inr (h₂ h)
  | .conj A B => by
      simp only [slashB, Slash, Bool.and_eq_true, slashB_iff p A, slashB_iff p B]
  | .disj A B => by
      simp only [slashB, Slash, Bool.or_eq_true, slashB_iff p A, slashB_iff p B]

/-- At a fixed point of saturation over a subformula region, membership in `D` satisfies the
slash closure conditions over the region. -/
theorem fixed_slashClosed {L D : List IPCForm} (hfix : findNew ipcSig (subRegion L) D = none) :
    SlashClosed (fun Y => Y ∈ D) (fun Y => Y ∈ subRegion L) where
  subImp := fun h => subRegion_closed h _ _ (Or.inl rfl)
  subConj := fun h => subRegion_closed h _ _ (Or.inr (Or.inl rfl))
  subDisj := fun h => subRegion_closed h _ _ (Or.inr (Or.inr rfl))
  mp := fun hY hXF hX hXY => by
    rcases findNew_none ipcSig hfix hY with h | h
    · exact h
    · have := justify_mp ipcSig hXF hX hXY; rw [h] at this; cases this
  ax1 := fun {X Y} a hY hXF hX ha => by
    rcases findNew_none ipcSig hfix hY with h | h
    · exact h
    · have := justify_ax1 ipcSig (Y := Y) hXF hX
        (by show ipcSig.isAx (X.imp Y) = true; rw [← ha]; exact ipcSig_isAx a)
      rw [h] at this; cases this
  ax2 := fun {X X' Y} a hY hXF hX'F hX hX' ha => by
    rcases findNew_none ipcSig hfix hY with h | h
    · exact h
    · have := justify_ax2 ipcSig (Y := Y) hXF hX'F hX hX'
        (by show ipcSig.isAx (X.imp (X'.imp Y)) = true; rw [← ha]; exact ipcSig_isAx a)
      rw [h] at this; cases this

/-! ## Section 5: The Buss–Mints Selection Algorithm -/

/-- A list of hypothesis lines is valid. -/
theorem linesOK_hyps (Γ : List IPCForm) :
    ∀ (prev Δ : List IPCForm), (∀ x ∈ Δ, x ∈ Γ) → ipcSig.linesOK Γ prev Δ = true
  | _, [], _ => rfl
  | prev, x :: Δ, h => by
      rw [HilbertSig.linesOK, Bool.and_eq_true]
      exact ⟨ipcSig.lineOK_hyp prev (h x (by simp)),
        linesOK_hyps Γ _ Δ (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- Validity is monotone in the hypothesis context. -/
theorem linesOK_mono_ctx {Γ Γ' : List IPCForm} (hs : ∀ x ∈ Γ, x ∈ Γ') :
    ∀ (L prev : List IPCForm), ipcSig.linesOK Γ prev L = true → ipcSig.linesOK Γ' prev L = true
  | [], _, _ => rfl
  | φ :: L, prev, h => by
      rw [HilbertSig.linesOK, Bool.and_eq_true] at h ⊢
      refine ⟨?_, linesOK_mono_ctx hs L _ h.2⟩
      rcases (ipcSig.lineOK_iff Γ prev φ).1 h.1 with h' | h' | ⟨ψ, h₁, h₂⟩
      · exact ipcSig.lineOK_hyp prev (hs φ h')
      · exact ipcSig.lineOK_ax Γ' prev h'
      · exact ipcSig.lineOK_mp Γ' h₁ h₂

/-- The subformula region of the hypotheses `Γ` and the lines `L`. -/
def bmRegion (Γ L : List IPCForm) : List IPCForm :=
  subRegion (Γ ++ L)

/-- The Buss–Mints saturation of the lines `L` followed by the hypotheses `Γ`, with fuel equal to
the region size (enough to reach a fixed point). -/
def bmSaturate (Γ L : List IPCForm) : List IPCForm :=
  saturate ipcSig (bmRegion Γ L) (bmRegion Γ L).length (L ++ Γ)

/-- Specification of `bmSaturate`: validity, containment of the seed, a linear line bound, a
linear bound on every line size, and the fixed-point property. -/
theorem bmSaturate_spec {Γ L : List IPCForm} (hv : ipcSig.Valid Γ L) :
    ipcSig.Valid Γ (bmSaturate Γ L) ∧ (∀ x ∈ L ++ Γ, x ∈ bmSaturate Γ L) ∧
      (bmSaturate Γ L).length ≤ L.length + Γ.length + 3 * IPCForm.listSize (Γ ++ L) ∧
      (∀ x ∈ bmSaturate Γ L, x.size ≤ 3 * IPCForm.listSize (Γ ++ L) + 2) ∧
      findNew ipcSig (bmRegion Γ L) (bmSaturate Γ L) = none := by
  have hseed : ipcSig.Valid Γ (L ++ Γ) :=
    ipcSig.valid_append hv (linesOK_hyps Γ [] Γ (fun _ h => h))
  have g := saturate_grows ipcSig Γ (bmRegion Γ L) (bmRegion Γ L).length (L ++ Γ)
  refine ⟨g.1 hseed, fun x hx => ipcSig.mem_of_grows g hx, ?_, ?_, ?_⟩
  · have := g.2.2
    rw [List.length_append] at this
    have hl := subRegion_length (Γ ++ L)
    unfold bmSaturate
    simp only [bmRegion] at this ⊢
    omega
  · refine saturate_size ipcSig IPCForm.size (fun _ _ => rfl) _ _
      (fun y hy => size_le_of_mem_subRegion hy) _ _ ?_
    intro x hx
    have : x ∈ Γ ++ L := by
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h
    have := size_le_listSize this
    omega
  · exact saturate_fixed ipcSig _ _ _ (missing_le _ _)

/-- **Slash soundness at the fixed point**: relative to membership in the saturation, every line
of a valid derivation from Harrop hypotheses is slashed. -/
theorem bm_slash {Γ L : List IPCForm} (hv : ipcSig.Valid Γ L) (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true) :
    ∀ x ∈ L, Slash (fun Y => Y ∈ bmSaturate Γ L) x := by
  have hs := bmSaturate_spec hv
  have hc := fixed_slashClosed (L := Γ ++ L) hs.2.2.2.2
  have hhyp : ∀ γ ∈ Γ, Slash (fun Y => Y ∈ bmSaturate Γ L) γ := fun γ hγ =>
    hc.slash_harrop γ (hΓ γ hγ) (mem_subRegion (List.mem_append_left _ hγ))
      (hs.2.1 γ (List.mem_append_right _ hγ))
  exact slash_sound_lines hc hv (fun x hx => hs.2.1 x (List.mem_append_left _ hx))
    (fun x hx => mem_subRegion (List.mem_append_right _ hx)) hhyp

/-- The selection bit: the decidable slash of the left disjunct relative to the saturation. -/
def fdpSelect (Γ L : List IPCForm) (A : IPCForm) : Bool :=
  slashB (fun Y => decide (Y ∈ bmSaturate Γ L)) A

/-- **Correctness of the selection bit**: if `A ∨ B` is a line of a valid derivation from Harrop
hypotheses, the selected disjunct belongs to the saturation. -/
theorem fdp_core {Γ L : List IPCForm} {A B : IPCForm} (hv : ipcSig.Valid Γ L)
    (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true) (hAB : A.disj B ∈ L) :
    (fdpSelect Γ L A = true → A ∈ bmSaturate Γ L) ∧
      (fdpSelect Γ L A = false → B ∈ bmSaturate Γ L) := by
  have hs := bmSaturate_spec hv
  have hc := fixed_slashClosed (L := Γ ++ L) hs.2.2.2.2
  have hreg : A.disj B ∈ subRegion (Γ ++ L) := mem_subRegion (List.mem_append_right _ hAB)
  have hsub := subRegion_closed hreg A B (Or.inr (Or.inr rfl))
  have hsl := bm_slash hv hΓ _ hAB
  have hP : (fun Y => decide (Y ∈ bmSaturate Γ L) = true) = (fun Y => Y ∈ bmSaturate Γ L) :=
    funext fun _ => propext decide_eq_true_iff
  constructor
  · intro h
    have h' := (slashB_iff _ A).1 h
    rw [hP] at h'
    exact hc.slash_to_P A hsub.1 h'
  · intro h
    rcases hsl with hA | hB
    · exfalso
      have h' := (slashB_iff (fun Y => decide (Y ∈ bmSaturate Γ L)) A).2 (by rw [hP]; exact hA)
      unfold fdpSelect at h
      rw [h] at h'
      cases h'
    · exact hc.slash_to_P B hsub.2 hB

/-- The Buss–Mints selection bit for an `IPC-Frege` derivation of `A ∨ B`: `true` selects `A`,
`false` selects `B`. -/
def bussMintsSelect {Γ : List IPCForm} {A B : IPCForm} (π : IPCFrege Γ (.disj A B)) : Bool :=
  fdpSelect Γ (ipcFregeRun [] π.steps) A

/-- The saturated derivation computed from `π`. -/
def bussMintsSaturation {Γ : List IPCForm} {φ : IPCForm} (π : IPCFrege Γ φ) : List IPCForm :=
  bmSaturate Γ (ipcFregeRun [] π.steps)

/-- **Soundness of the selection bit (`bussMintsSelect_correct`).** -/
theorem bussMintsSelect_correct {Γ : List IPCForm} {A B : IPCForm}
    (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true) (π : IPCFrege Γ (.disj A B)) :
    (bussMintsSelect π = true → A ∈ bussMintsSaturation π) ∧
      (bussMintsSelect π = false → B ∈ bussMintsSaturation π) :=
  fdp_core (ipcFrege_run_valid π).1 hΓ (ipcFrege_run_valid π).2.1

/-- The polynomial bound `π.lines + Γ.length + 3 * (listSize Γ + π.symbolSize)` on the number of
lines of the output derivation. -/
def bmBound {Γ : List IPCForm} {φ : IPCForm} (π : IPCFrege Γ φ) : Nat :=
  π.lines + Γ.length + 3 * (IPCForm.listSize Γ + π.symbolSize)

/-- Validity, line bound, and line-size bound of `bussMintsSaturation`. -/
theorem bussMintsSaturation_spec {Γ : List IPCForm} {φ : IPCForm} (π : IPCFrege Γ φ) :
    ipcSig.Valid Γ (bussMintsSaturation π) ∧ (bussMintsSaturation π).length ≤ bmBound π ∧
      ∀ x ∈ bussMintsSaturation π, x.size ≤ 3 * (IPCForm.listSize Γ + π.symbolSize) + 2 := by
  have hv := ipcFrege_run_valid π
  have hs := bmSaturate_spec hv.1
  have hsz : IPCForm.listSize (Γ ++ ipcFregeRun [] π.steps) = IPCForm.listSize Γ + π.symbolSize :=
    listSize_append _ _
  refine ⟨hs.1, ?_, ?_⟩
  · have := hs.2.2.1
    rw [hsz, hv.2.2] at this
    exact this
  · intro x hx
    have := hs.2.2.2.1 x hx
    rwa [hsz] at this

/-- Total symbol size is bounded by length times a uniform line-size bound. -/
theorem listSize_le_mul {L : List IPCForm} {c : Nat} (h : ∀ x ∈ L, x.size ≤ c) :
    IPCForm.listSize L ≤ L.length * c := by
  induction L with
  | nil => simp [IPCForm.listSize]
  | cons x L ih =>
      have h₁ := h x (by simp)
      have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [IPCForm.listSize, List.map_cons, List.sum_cons, List.length_cons,
        Nat.succ_mul] at h₂ ⊢
      omega

/-- The symbol size of an extracted derivation is at most the symbol size of the source lines. -/
theorem extractIPCFrege_symbolSize (Γ L : List IPCForm) (hv : ipcSig.Valid Γ L) (φ : IPCForm)
    (h : φ ∈ L) : (extractIPCFrege Γ L hv φ h).symbolSize ≤ IPCForm.listSize L := by
  unfold extractIPCFrege linesToIPCFrege IPCFrege.symbolSize
  simp only
  rw [(toSteps_spec Γ _ [] (ipcSig.valid_take hv _)).2, List.nil_append]
  have := listSize_append (L.take (L.idxOf φ + 1)) (L.drop (L.idxOf φ + 1))
  rw [List.take_append_drop] at this
  change IPCForm.listSize _ ≤ _
  omega

/-- **The Buss–Mints feasible disjunction algorithm.** From an `IPC-Frege` derivation of `A ∨ B`
from Harrop hypotheses, output an `IPC-Frege` derivation of the selected disjunct. -/
def bussMintsProof {Γ : List IPCForm} {A B : IPCForm} (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true)
    (π : IPCFrege Γ (.disj A B)) : IPCFrege Γ A ⊕ IPCFrege Γ B :=
  if h : bussMintsSelect π = true then
    .inl (extractIPCFrege Γ (bussMintsSaturation π) (bussMintsSaturation_spec π).1 A
      ((bussMintsSelect_correct hΓ π).1 h))
  else
    .inr (extractIPCFrege Γ (bussMintsSaturation π) (bussMintsSaturation_spec π).1 B
      ((bussMintsSelect_correct hΓ π).2 (by simpa using h)))

/-- Number of lines of a sum of derivations. -/
def sumLines {Γ : List IPCForm} {A B : IPCForm} : IPCFrege Γ A ⊕ IPCFrege Γ B → Nat
  | .inl π => π.lines
  | .inr π => π.lines

/-- Symbol size of a sum of derivations. -/
def sumSymbolSize {Γ : List IPCForm} {A B : IPCForm} : IPCFrege Γ A ⊕ IPCFrege Γ B → Nat
  | .inl π => π.symbolSize
  | .inr π => π.symbolSize

/-- **Harrop-premise feasible disjunction property (`bussMints_harrop_fdp`).** The output of
`bussMintsProof` derives the disjunct selected by `bussMintsSelect`, has at most `bmBound π`
lines, and has symbol size at most `bmBound π * (3 * (listSize Γ + π.symbolSize) + 2)`. -/
theorem bussMints_harrop_fdp {Γ : List IPCForm} {A B : IPCForm}
    (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true) (π : IPCFrege Γ (.disj A B)) :
    (bussMintsSelect π = true ↔ (bussMintsProof hΓ π).isLeft = true) ∧
      sumLines (bussMintsProof hΓ π) ≤ bmBound π ∧
      sumSymbolSize (bussMintsProof hΓ π) ≤
        bmBound π * (3 * (IPCForm.listSize Γ + π.symbolSize) + 2) := by
  have hs := bussMintsSaturation_spec π
  have hsym : IPCForm.listSize (bussMintsSaturation π) ≤
      bmBound π * (3 * (IPCForm.listSize Γ + π.symbolSize) + 2) :=
    Nat.le_trans (listSize_le_mul hs.2.2) (Nat.mul_le_mul_right _ hs.2.1)
  unfold bussMintsProof
  split
  · rename_i h
    refine ⟨by simp [h], ?_, ?_⟩
    · exact Nat.le_trans (extractIPCFrege_lines _ _ _ _ _) hs.2.1
    · exact Nat.le_trans (extractIPCFrege_symbolSize _ _ _ _ _) hsym
  · rename_i h
    refine ⟨by simp [h], ?_, ?_⟩
    · exact Nat.le_trans (extractIPCFrege_lines _ _ _ _ _) hs.2.1
    · exact Nat.le_trans (extractIPCFrege_symbolSize _ _ _ _ _) hsym

/-- **Feasible disjunction property for `IPC-Frege` (`bussMints_fdp`)**: the special case of no
hypotheses, with output size `π.lines + 3 * π.symbolSize`. -/
theorem bussMints_fdp {A B : IPCForm} (π : IPCFrege [] (.disj A B)) :
    let out := bussMintsProof (fun _ h => absurd h List.not_mem_nil) π
    (bussMintsSelect π = true ↔ out.isLeft = true) ∧
      sumLines out ≤ π.lines + 3 * π.symbolSize ∧
      sumSymbolSize out ≤ (π.lines + 3 * π.symbolSize) * (3 * π.symbolSize + 2) := by
  have h := bussMints_harrop_fdp (fun _ h => absurd h List.not_mem_nil) π
  simp only [bmBound, List.length_nil, IPCForm.listSize, List.map_nil, List.sum_nil,
    Nat.add_zero, Nat.zero_add] at h
  exact h

/-! ## Section 6: Cost Model -/

/-- Candidate inspections in one saturation round over region `F` with derived lines `D`: for
each candidate conclusion in `F`, the justification search inspects at most
`F.length + F.length + F.length ^ 2` premise choices, each with membership tests against `D`. -/
def roundCost (F D : List IPCForm) : Nat :=
  F.length * (F.length + 1) ^ 2 * (D.length + 1)

/-- **Round bound (`bussMints_rounds_le`)**: saturation performs at most
`listSize Γ + π.symbolSize` rounds. -/
theorem bussMints_rounds_le {Γ : List IPCForm} {φ : IPCForm} (π : IPCFrege Γ φ) :
    roundsUsed ipcSig (bmRegion Γ (ipcFregeRun [] π.steps))
      (bmRegion Γ (ipcFregeRun [] π.steps)).length
      (ipcFregeRun [] π.steps ++ Γ) ≤ IPCForm.listSize Γ + π.symbolSize := by
  refine Nat.le_trans (roundsUsed_le ipcSig _ _ _) (Nat.le_trans (missing_le _ _) ?_)
  rw [bmRegion, subRegion_length, listSize_append]
  exact Nat.le_refl _

/-- **Cost bound (`bussMints_cost_bound`)**: with `s = listSize Γ + π.symbolSize`, the total
number of candidate inspections over all rounds, measured against the final saturation, is at
most `s * (s * (s + 1) ^ 2 * (bmBound π + 1))`. This is a combinatorial cost model for the
search, not a machine-level running-time theorem. -/
theorem bussMints_cost_bound {Γ : List IPCForm} {φ : IPCForm} (π : IPCFrege Γ φ) :
    roundsUsed ipcSig (bmRegion Γ (ipcFregeRun [] π.steps))
        (bmRegion Γ (ipcFregeRun [] π.steps)).length (ipcFregeRun [] π.steps ++ Γ) *
      roundCost (bmRegion Γ (ipcFregeRun [] π.steps)) (bussMintsSaturation π) ≤
      (IPCForm.listSize Γ + π.symbolSize) *
        ((IPCForm.listSize Γ + π.symbolSize) * (IPCForm.listSize Γ + π.symbolSize + 1) ^ 2 *
          (bmBound π + 1)) := by
  have hr := bussMints_rounds_le π
  have hF : (bmRegion Γ (ipcFregeRun [] π.steps)).length = IPCForm.listSize Γ + π.symbolSize := by
    rw [bmRegion, subRegion_length, listSize_append]; rfl
  have hD := (bussMintsSaturation_spec π).2.1
  unfold roundCost
  refine Nat.mul_le_mul hr ?_
  rw [hF]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hD)

/-! ## Section 7: Feasible Admissible Rules -/

/-- One step of the deduction theorem for a single hypothesis `H`: realize `H → φ` for a line
`φ` of a derivation from `[H]`. -/
def deduceStep (H : IPCForm) (prev : List IPCForm) (φ : IPCForm) (L : List IPCForm) :
    List IPCForm :=
  if φ = H then gI H L
  else if ipcSig.isAx φ then gK φ H (L ++ [φ])
  else
    match findMP prev φ with
    | some ψ => gPMP [H] ψ φ L
    | none => L

/-- Specification of `deduceStep`: at most `17` lines. -/
theorem deduceStep_spec {H : IPCForm} {prev : List IPCForm} {φ : IPCForm} {L : List IPCForm}
    (hφ : ipcSig.lineOK [H] prev φ = true) (hL : ∀ x ∈ prev, H.imp x ∈ L) :
    ipcSig.Grows [] L (deduceStep H prev φ L) 17 ∧ H.imp φ ∈ deduceStep H prev φ L := by
  unfold deduceStep
  by_cases h₁ : φ = H
  · subst h₁
    simp only [↓reduceIte]
    have g := gI_spec [] L φ
    exact ⟨ipcSig.grows_mono g.1 (by omega), g.2⟩
  · simp only [h₁, ↓reduceIte]
    by_cases h₂ : ipcSig.isAx φ = true
    · simp only [h₂, ↓reduceIte]
      have g₁ := ipcSig.grows_snoc (Γ := []) (L := L) (ipcSig.lineOK_ax [] L h₂)
      have g₂ := gK_spec (Γ := []) (L := L ++ [φ]) (X := φ) H (by simp)
      exact ⟨ipcSig.grows_mono (ipcSig.grows_trans g₁ g₂.1) (by omega), g₂.2⟩
    · simp only [h₂, Bool.false_eq_true, ↓reduceIte]
      have hmp : ∃ ψ ∈ prev, ψ.imp φ ∈ prev := by
        rcases (ipcSig.lineOK_iff [H] prev φ).1 hφ with h | h | h
        · exact absurd (List.mem_singleton.1 h) h₁
        · exact absurd h h₂
        · exact h
      have hfs : (findMP prev φ).isSome = true := by
        rcases hmp with ⟨ψ, hψ₁, hψ₂⟩
        exact findMP_isSome hψ₁ hψ₂
      cases hf : findMP prev φ with
      | none => rw [hf] at hfs; cases hfs
      | some ψ =>
          have hs := findMP_sound hf
          have m₁ : IPCForm.wrapImp [H] (ψ.imp φ) ∈ L := by simpa using hL _ hs.2
          have m₂ : IPCForm.wrapImp [H] ψ ∈ L := by simpa using hL _ hs.1
          have g := gPMP_spec (Γ := []) m₁ m₂
          exact ⟨ipcSig.grows_mono g.1 (by simp), by simpa using g.2⟩

/-- The deduction theorem for one hypothesis, as an explicit line transformation. -/
def deduceLines (H : IPCForm) : List IPCForm → List IPCForm → List IPCForm → List IPCForm
  | _, [], L => L
  | prev, φ :: D, L => deduceLines H (prev ++ [φ]) D (deduceStep H prev φ L)

/-- **Deduction theorem with a linear line bound**: a valid derivation `D` from `[H]` becomes a
valid derivation from `[]` of `H → x` for every line `x` of `D`, using at most `17 * D.length`
new lines. -/
theorem deduceLines_spec (H : IPCForm) :
    ∀ (D prev L : List IPCForm), ipcSig.linesOK [H] prev D = true → (∀ x ∈ prev, H.imp x ∈ L) →
      ipcSig.Grows [] L (deduceLines H prev D L) (17 * D.length) ∧
        ∀ x ∈ prev ++ D, H.imp x ∈ deduceLines H prev D L
  | [], prev, L, _, hL => ⟨ipcSig.grows_mono (ipcSig.grows_refl [] L) (Nat.zero_le _),
      by simpa [deduceLines] using hL⟩
  | φ :: D, prev, L, hD, hL => by
      rw [HilbertSig.linesOK, Bool.and_eq_true] at hD
      have g := deduceStep_spec hD.1 hL
      have hL' : ∀ x ∈ prev ++ [φ], H.imp x ∈ deduceStep H prev φ L := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ipcSig.mem_of_grows g.1 (hL x hx)
        · rw [List.mem_singleton.1 hx]; exact g.2
      have ih := deduceLines_spec H D (prev ++ [φ]) _ hD.2 hL'
      refine ⟨ipcSig.grows_mono (ipcSig.grows_trans g.1 ih.1) ?_,
        fun x hx => ih.2 x (by simpa using hx)⟩
      simp only [List.length_cons]
      omega

/-- Lines realizing the feasible Harrop rule: from valid lines `L` containing `H → B ∨ C`, derive
`(H → B) ∨ (H → C)` by saturating `L, H, B ∨ C` under the Harrop hypothesis `H`, selecting a
disjunct, and discharging `H` by the deduction theorem. -/
def harropRuleLines (H B C : IPCForm) (L : List IPCForm) : List IPCForm :=
  let L₁ := L ++ [H, B.disj C]
  let E := deduceLines H [] (bmSaturate [H] L₁) []
  if fdpSelect [H] L₁ B then
    E ++ [(IPCAxiom.disjIL (H.imp B) (H.imp C)).formula, (H.imp B).disj (H.imp C)]
  else
    E ++ [(IPCAxiom.disjIR (H.imp B) (H.imp C)).formula, (H.imp B).disj (H.imp C)]

/-- Specification of `harropRuleLines`, with a linear line bound in `L.length + listSize L`. -/
theorem harropRuleLines_spec {H B C : IPCForm} {L : List IPCForm} (hH : IsHarrop H = true)
    (hv : ipcSig.Valid [] L) (hm : H.imp (B.disj C) ∈ L) :
    ipcSig.Valid [] (harropRuleLines H B C L) ∧
      (H.imp B).disj (H.imp C) ∈ harropRuleLines H B C L ∧
      (harropRuleLines H B C L).length ≤ 17 * (L.length + 3 + 9 * IPCForm.listSize L) + 2 := by
  set L₁ := L ++ [H, B.disj C] with hL₁
  have hv₁ : ipcSig.Valid [H] L₁ := by
    have h₀ : ipcSig.Valid [H] L := linesOK_mono_ctx (fun _ h => absurd h List.not_mem_nil) L [] hv
    have h₁ := ipcSig.valid_snoc h₀ (ipcSig.lineOK_hyp L (List.mem_singleton_self H))
    have h₂ := ipcSig.valid_snoc h₁
      (ipcSig.lineOK_mp [H] (ψ := H) (φ := B.disj C) (by simp) (by simp [hm]))
    simpa [hL₁] using h₂
  have hΓ : ∀ γ ∈ [H], IsHarrop γ = true := by
    intro γ hγ; rw [List.mem_singleton.1 hγ]; exact hH
  have hcore := fdp_core hv₁ hΓ (A := B) (B := C) (by simp [hL₁])
  have hs := bmSaturate_spec hv₁
  have hd := deduceLines_spec H (bmSaturate [H] L₁) [] [] hs.1 (fun _ h => absurd h List.not_mem_nil)
  have hE := hd.1.1 (ipcSig.valid_nil [])
  have hsz : H.size + (B.disj C).size ≤ IPCForm.listSize L := by
    have := size_le_listSize hm
    simp only [IPCForm.size] at this ⊢
    omega
  have hlen : (deduceLines H [] (bmSaturate [H] L₁) []).length ≤
      17 * (L.length + 3 + 9 * IPCForm.listSize L) := by
    have h1 := hd.1.2.2
    have h2 := hs.2.2.1
    have h3 : IPCForm.listSize ([H] ++ L₁) = H.size + IPCForm.listSize L + H.size + (B.disj C).size := by
      simp [hL₁, IPCForm.listSize]; omega
    rw [h3] at h2
    have hl1 : L₁.length = L.length + 2 := by simp [hL₁]
    rw [hl1, List.length_singleton] at h2
    have : (bmSaturate [H] L₁).length ≤ L.length + 3 + 9 * IPCForm.listSize L := by omega
    simp only [List.length_nil, Nat.zero_add] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ this)
  unfold harropRuleLines
  simp only [← hL₁]
  split
  · rename_i hsel
    have hB := hcore.1 hsel
    have hHB := hd.2 B (by simpa using hB)
    have hb : ipcSig.linesOK [] (deduceLines H [] (bmSaturate [H] L₁) [])
        [(IPCAxiom.disjIL (H.imp B) (H.imp C)).formula, (H.imp B).disj (H.imp C)] = true := by
      simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
      exact ⟨lineOK_axf _ _ _, ipcSig.lineOK_mp [] (ψ := H.imp B) (by simp [hHB])
        (by simp [IPCAxiom.formula])⟩
    exact ⟨(grows_lines hb).1 hE, by simp, by simp; omega⟩
  · rename_i hsel
    have hC := hcore.2 (by simpa using hsel)
    have hHC := hd.2 C (by simpa using hC)
    have hb : ipcSig.linesOK [] (deduceLines H [] (bmSaturate [H] L₁) [])
        [(IPCAxiom.disjIR (H.imp B) (H.imp C)).formula, (H.imp B).disj (H.imp C)] = true := by
      simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
      exact ⟨lineOK_axf _ _ _, ipcSig.lineOK_mp [] (ψ := H.imp C) (by simp [hHC])
        (by simp [IPCAxiom.formula])⟩
    exact ⟨(grows_lines hb).1 hE, by simp, by simp; omega⟩

/-- **Feasible Harrop rule (`bussMints_harrop_rule`)**: for a Harrop formula `H`, an `IPC-Frege`
derivation of `H → B ∨ C` yields an `IPC-Frege` derivation of `(H → B) ∨ (H → C)` with at most
`17 * (π.lines + 3 + 9 * π.symbolSize) + 2` lines. -/
def bussMintsHarropRule {H B C : IPCForm} (hH : IsHarrop H = true)
    (π : IPCFrege [] (H.imp (B.disj C))) : IPCFrege [] ((H.imp B).disj (H.imp C)) :=
  extractIPCFrege [] (harropRuleLines H B C (ipcFregeRun [] π.steps))
    (harropRuleLines_spec hH (ipcFrege_run_valid π).1 (ipcFrege_run_valid π).2.1).1 _
    (harropRuleLines_spec hH (ipcFrege_run_valid π).1 (ipcFrege_run_valid π).2.1).2.1

/-- Line bound for `bussMintsHarropRule`. -/
theorem bussMints_harrop_rule {H B C : IPCForm} (hH : IsHarrop H = true)
    (π : IPCFrege [] (H.imp (B.disj C))) :
    (bussMintsHarropRule hH π).lines ≤ 17 * (π.lines + 3 + 9 * π.symbolSize) + 2 := by
  have hv := ipcFrege_run_valid π
  have h := (harropRuleLines_spec (B := B) (C := C) hH hv.1 hv.2.1).2.2
  rw [hv.2.2] at h
  exact Nat.le_trans (extractIPCFrege_lines _ _ _ _ _) h

/-- **Feasible Harrop rule under an outer disjunction (`bussMints_visser_harrop_rule`)**: for a
Harrop formula `H`, an `IPC-Frege` derivation of `(H → B ∨ C) ∨ E` yields an `IPC-Frege`
derivation of `((H → B) ∨ (H → C)) ∨ E` whose number of lines is bounded by an explicit polynomial
in `n = π.lines` and `S = π.symbolSize`. This is the restriction of Visser's rules to Harrop
antecedents. -/
theorem bussMints_visser_harrop_rule {H B C E : IPCForm} (hH : IsHarrop H = true)
    (π : IPCFrege [] ((H.imp (B.disj C)).disj E)) :
    ∃ π' : IPCFrege [] (((H.imp B).disj (H.imp C)).disj E),
      π'.lines ≤ 17 * ((π.lines + 3 * π.symbolSize) + 3 +
        9 * ((π.lines + 3 * π.symbolSize) * (3 * π.symbolSize + 2))) + 4 := by
  have hs := bussMintsSaturation_spec π
  have hv := ipcFrege_run_valid π
  have hcore := fdp_core (A := H.imp (B.disj C)) (B := E) hv.1
    (fun _ h => absurd h List.not_mem_nil) hv.2.1
  set D := bussMintsSaturation π with hDdef
  have hDlen : D.length ≤ π.lines + 3 * π.symbolSize := by
    have := hs.2.1; simp [bmBound, IPCForm.listSize] at this; exact this
  have hDsz : IPCForm.listSize D ≤ (π.lines + 3 * π.symbolSize) * (3 * π.symbolSize + 2) := by
    have h₁ := listSize_le_mul hs.2.2
    simp only [IPCForm.listSize, List.map_nil, List.sum_nil, Nat.zero_add] at h₁
    exact Nat.le_trans h₁ (Nat.mul_le_mul_right _ hDlen)
  by_cases hsel : fdpSelect [] (ipcFregeRun [] π.steps) (H.imp (B.disj C)) = true
  · have hm : H.imp (B.disj C) ∈ D := hcore.1 hsel
    have hr := harropRuleLines_spec (B := B) (C := C) hH hs.1 hm
    set R := harropRuleLines H B C D
    have hb : ipcSig.linesOK [] R
        [(IPCAxiom.disjIL ((H.imp B).disj (H.imp C)) E).formula,
          ((H.imp B).disj (H.imp C)).disj E] = true := by
      simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
      exact ⟨lineOK_axf _ _ _, ipcSig.lineOK_mp [] (ψ := (H.imp B).disj (H.imp C))
        (by simp [hr.2.1]) (by simp [IPCAxiom.formula])⟩
    have hv' := (grows_lines hb).1 hr.1
    refine ⟨extractIPCFrege [] _ hv' _ (by simp), ?_⟩
    refine Nat.le_trans (extractIPCFrege_lines _ _ _ _ _) ?_
    have h₁ := hr.2.2
    simp only [List.length_append, List.length_cons, List.length_nil]
    have : 17 * (D.length + 3 + 9 * IPCForm.listSize D) ≤
        17 * ((π.lines + 3 * π.symbolSize) + 3 +
          9 * ((π.lines + 3 * π.symbolSize) * (3 * π.symbolSize + 2))) := by
      apply Nat.mul_le_mul_left; omega
    omega
  · have hE : E ∈ D := hcore.2 (by simpa using hsel)
    have hb : ipcSig.linesOK [] D
        [(IPCAxiom.disjIR ((H.imp B).disj (H.imp C)) E).formula,
          ((H.imp B).disj (H.imp C)).disj E] = true := by
      simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
      exact ⟨lineOK_axf _ _ _, ipcSig.lineOK_mp [] (ψ := E) (by simp [hE])
        (by simp [IPCAxiom.formula])⟩
    have hv' := (grows_lines hb).1 hs.1
    refine ⟨extractIPCFrege [] _ hv' _ (by simp), ?_⟩
    refine Nat.le_trans (extractIPCFrege_lines _ _ _ _ _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-! ## Section 8: Transfer to DAG-Like `LJ` with Cut -/

/-- **Feasible disjunction property for DAG-like `LJ` with cut (`bussMints_lj_fdp`)**: from a DAG
`LJ` derivation of `Γ ⇒ A ∨ B` with Harrop `Γ`, compute DAG `LJ` derivations of `Γ ⇒ A` or
`Γ ⇒ B`, via the polynomial simulations of `PNP.IntuitionisticSequentLJAndHarropCore` and the
Buss–Mints algorithm. The output has at most `10 * bmBound π` sequent lines, where
`π = ljDAGToIPCFrege d` has at most `d.size * 50 * (d.symbolSize + 1)² + 2|Γ|` lines. -/
def bussMintsLJ {Γ : List IPCForm} {A B : IPCForm} (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true)
    (d : LJDAG Γ (.disj A B)) : LJDAG Γ A ⊕ LJDAG Γ B :=
  match bussMintsProof hΓ (ljDAGToIPCFrege d) with
  | .inl π => .inl (ipcFregeToLJDAG π)
  | .inr π => .inr (ipcFregeToLJDAG π)

/-- Size bound for `bussMintsLJ`. -/
theorem bussMints_lj_fdp {Γ : List IPCForm} {A B : IPCForm} (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true)
    (d : LJDAG Γ (.disj A B)) :
    (match bussMintsLJ hΓ d with
      | .inl d' => d'.size
      | .inr d' => d'.size) ≤ 10 * bmBound (ljDAGToIPCFrege d) ∧
      (ljDAGToIPCFrege d).lines ≤ d.size * (50 * (d.symbolSize + 1) ^ 2) + 2 * Γ.length := by
  refine ⟨?_, ljDAGToIPCFrege_lines d⟩
  have h := (bussMints_harrop_fdp hΓ (ljDAGToIPCFrege d)).2.1
  unfold bussMintsLJ
  cases hp : bussMintsProof hΓ (ljDAGToIPCFrege d) with
  | inl π =>
      rw [hp] at h
      exact Nat.le_trans (ipcFregeToLJDAG_size π) (Nat.mul_le_mul_left _ h)
  | inr π =>
      rw [hp] at h
      exact Nat.le_trans (ipcFregeToLJDAG_size π) (Nat.mul_le_mul_left _ h)

end PNP.BussMintsLocalSearchDPAlgorithm
