/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ViKPTWitnessing

/-!
# `ViProof` Structural Combinators & `V0ExtProof` String-Definition Extensionality Congruence

Constructive Gentzen structural combinators for `ViProof` (`viStruct`, `viCut1`, `viExStrEM`,
`viV0Ext`, `viIffR/L₁/L₂`, `viRewriteR/L`) together with `V0ExtProof` alpha-renaming
(`v0Ext_freshen_iff`, `s0_substStrRaw_substNum_iff`) and string-definition extensionality congruence
(`v0Ext_substStr_extCong`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Structural `ViProof` Combinators & `V0ExtProof` Extensionality Congruence -/

/-- Generalized weakening on the left with a list prefix `pre`. -/
def viWeakLPrefix {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (pre : List SOFormula) {Γ Δ : List SOFormula},
      ViProof i L Γ Δ → ViProof i L (pre ++ Γ) Δ
  | [], _, _, pf => pf
  | φ :: pre, _, _, pf => .weakL φ (viWeakLPrefix pre pf)

/-- Generalized weakening on the right with a list prefix `pre`. -/
def viWeakRPrefix {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (pre : List SOFormula) {Γ Δ : List SOFormula},
      ViProof i L Γ Δ → ViProof i L Γ (pre ++ Δ)
  | [], _, _, pf => pf
  | φ :: pre, _, _, pf => .weakR φ (viWeakRPrefix pre pf)

/-- Swap the first two formulas in the antecedent of a `ViProof` sequent. -/
def viSwapL {i : Nat} {L : List (Nat × NumTerm)} {a b : SOFormula} {Γ Δ : List SOFormula}
    (pf : ViProof i L (a :: b :: Γ) Δ) : ViProof i L (b :: a :: Γ) Δ :=
  .exchL (Γ₁ := []) a b pf

/-- Swap the first two formulas in the succedent of a `ViProof` sequent. -/
def viSwapR {i : Nat} {L : List (Nat × NumTerm)} {a b : SOFormula} {Γ Δ : List SOFormula}
    (pf : ViProof i L Γ (a :: b :: Δ)) : ViProof i L Γ (b :: a :: Δ) :=
  .exchR (Δ₁ := []) a b pf

/-- Move `x` rightward past `rem` inside `pfx ++ x :: rem ++ post` in the antecedent. -/
private def viMoveRightL {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (pfx rem : List SOFormula) (x : SOFormula) {post Δ : List SOFormula},
      ViProof i L (pfx ++ x :: rem ++ post) Δ → ViProof i L (pfx ++ rem ++ x :: post) Δ
  | pfx, [], x, post, Δ, pf => by
      simpa only [List.append_assoc, List.nil_append, List.singleton_append, List.cons_append] using pf
  | pfx, a :: rem, x, post, Δ, pf =>
      have pf0 : ViProof i L (pfx ++ x :: a :: (rem ++ post)) Δ := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf
      have pf1 : ViProof i L ((pfx ++ [a]) ++ x :: rem ++ post) Δ := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          ViProof.exchL (Γ₁ := pfx) x a pf0
      have pf2 := viMoveRightL (pfx ++ [a]) rem x pf1
      by simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf2

/-- Move `x` leftward past `rem` inside `pfx ++ rem ++ x :: post` in the antecedent. -/
private def viMoveLeftL {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (pfx rem : List SOFormula) (x : SOFormula) {post Δ : List SOFormula},
      ViProof i L (pfx ++ rem ++ x :: post) Δ → ViProof i L (pfx ++ x :: rem ++ post) Δ
  | pfx, [], x, post, Δ, pf => by
      simpa only [List.append_assoc, List.nil_append, List.singleton_append, List.cons_append] using pf
  | pfx, a :: rem, x, post, Δ, pf =>
      have pf1 : ViProof i L ((pfx ++ [a]) ++ rem ++ x :: post) Δ := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf
      have pf2 := viMoveLeftL (pfx ++ [a]) rem x pf1
      have pf3 : ViProof i L (pfx ++ a :: x :: (rem ++ post)) Δ := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf2
      by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          ViProof.exchL (Γ₁ := pfx) a x pf3

/-- Move `x` rightward past `rem` inside `pfx ++ x :: rem ++ post` in the succedent. -/
private def viMoveRightR {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (pfx rem : List SOFormula) (x : SOFormula) {post Γ : List SOFormula},
      ViProof i L Γ (pfx ++ x :: rem ++ post) → ViProof i L Γ (pfx ++ rem ++ x :: post)
  | pfx, [], x, post, Γ, pf => by
      simpa only [List.append_assoc, List.nil_append, List.singleton_append, List.cons_append] using pf
  | pfx, a :: rem, x, post, Γ, pf =>
      have pf0 : ViProof i L Γ (pfx ++ x :: a :: (rem ++ post)) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf
      have pf1 : ViProof i L Γ ((pfx ++ [a]) ++ x :: rem ++ post) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          ViProof.exchR (Δ₁ := pfx) x a pf0
      have pf2 := viMoveRightR (pfx ++ [a]) rem x pf1
      by simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf2

/-- Move `x` leftward past `rem` inside `pfx ++ rem ++ x :: post` in the succedent. -/
private def viMoveLeftR {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (pfx rem : List SOFormula) (x : SOFormula) {post Γ : List SOFormula},
      ViProof i L Γ (pfx ++ rem ++ x :: post) → ViProof i L Γ (pfx ++ x :: rem ++ post)
  | pfx, [], x, post, Γ, pf => by
      simpa only [List.append_assoc, List.nil_append, List.singleton_append, List.cons_append] using pf
  | pfx, a :: rem, x, post, Γ, pf =>
      have pf1 : ViProof i L Γ ((pfx ++ [a]) ++ rem ++ x :: post) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf
      have pf2 := viMoveLeftR (pfx ++ [a]) rem x pf1
      have pf3 : ViProof i L Γ (pfx ++ a :: x :: (rem ++ post)) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf2
      by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          ViProof.exchR (Δ₁ := pfx) a x pf3

/-- Pull `x` from `pre ++ x :: post` to the head of the antecedent. -/
def viPullHeadL {i : Nat} {L : List (Nat × NumTerm)}
    (pre : List SOFormula) (x : SOFormula) {post Δ : List SOFormula}
    (pf : ViProof i L (x :: pre ++ post) Δ) : ViProof i L (pre ++ x :: post) Δ :=
  viMoveRightL [] pre x (by simpa only [List.nil_append, List.append_assoc] using pf)

/-- Push `x` from `pre ++ x :: post` to the head of the antecedent. -/
def viPushHeadL {i : Nat} {L : List (Nat × NumTerm)}
    (pre : List SOFormula) (x : SOFormula) {post Δ : List SOFormula}
    (pf : ViProof i L (pre ++ x :: post) Δ) : ViProof i L (x :: pre ++ post) Δ :=
  by simpa only [List.nil_append, List.append_assoc] using viMoveLeftL [] pre x pf

/-- Pull `x` from `pre ++ x :: post` to the head of the succedent. -/
def viPullHeadR {i : Nat} {L : List (Nat × NumTerm)}
    (pre : List SOFormula) (x : SOFormula) {post Γ : List SOFormula}
    (pf : ViProof i L Γ (x :: pre ++ post)) : ViProof i L Γ (pre ++ x :: post) :=
  viMoveRightR [] pre x (by simpa only [List.nil_append, List.append_assoc] using pf)

/-- Push `x` from `pre ++ x :: post` to the head of the succedent. -/
def viPushHeadR {i : Nat} {L : List (Nat × NumTerm)}
    (pre : List SOFormula) (x : SOFormula) {post Γ : List SOFormula}
    (pf : ViProof i L Γ (pre ++ x :: post)) : ViProof i L Γ (x :: pre ++ post) :=
  by simpa only [List.nil_append, List.append_assoc] using viMoveLeftR [] pre x pf

/-- Remove a duplicate `x` when `x ∈ post` (with prefix `pre`) in the antecedent. -/
def viElimDupAfterL {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (pre : List SOFormula) {x : SOFormula} {post Δ : List SOFormula},
      x ∈ post → ViProof i L (pre ++ x :: post) Δ → ViProof i L (pre ++ post) Δ
  | pre, x, a :: post, Δ, hx, pf => by
      by_cases hxa : x = a
      · subst hxa
        have pf1 : ViProof i L ((x :: pre) ++ x :: post) Δ := by
          simpa only [List.cons_append, List.append_assoc] using viPushHeadL pre x pf
        have pf2 : ViProof i L (x :: x :: (pre ++ post)) Δ := by
          simpa only [List.cons_append, List.append_assoc] using viPushHeadL (x :: pre) x pf1
        exact viPullHeadL pre x (.contrL x pf2)
      · have hx' : x ∈ post := (List.mem_cons.mp hx).resolve_left hxa
        have pf0 : ViProof i L (pre ++ x :: a :: post) Δ := pf
        have pf1 : ViProof i L ((pre ++ [a]) ++ x :: post) Δ := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            ViProof.exchL (Γ₁ := pre) x a pf0
        have pf2 := viElimDupAfterL (pre ++ [a]) hx' pf1
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf2

/-- Contract a duplicate head `x` when `x ∈ Γ` in the antecedent. -/
def viDupHeadL {i : Nat} {L : List (Nat × NumTerm)} {x : SOFormula} {Γ Δ : List SOFormula}
    (hx : x ∈ Γ) (pf : ViProof i L (x :: Γ) Δ) : ViProof i L Γ Δ :=
  viElimDupAfterL [] hx pf

/-- Remove a duplicate `x` when `x ∈ post` (with prefix `pre`) in the succedent. -/
def viElimDupAfterR {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (pre : List SOFormula) {x : SOFormula} {post Γ : List SOFormula},
      x ∈ post → ViProof i L Γ (pre ++ x :: post) → ViProof i L Γ (pre ++ post)
  | pre, x, a :: post, Γ, hx, pf => by
      by_cases hxa : x = a
      · subst hxa
        have pf1 : ViProof i L Γ ((x :: pre) ++ x :: post) := by
          simpa only [List.cons_append, List.append_assoc] using viPushHeadR pre x pf
        have pf2 : ViProof i L Γ (x :: x :: (pre ++ post)) := by
          simpa only [List.cons_append, List.append_assoc] using viPushHeadR (x :: pre) x pf1
        exact viPullHeadR pre x (.contrR x pf2)
      · have hx' : x ∈ post := (List.mem_cons.mp hx).resolve_left hxa
        have pf0 : ViProof i L Γ (pre ++ x :: a :: post) := pf
        have pf1 : ViProof i L Γ ((pre ++ [a]) ++ x :: post) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            ViProof.exchR (Δ₁ := pre) x a pf0
        have pf2 := viElimDupAfterR (pre ++ [a]) hx' pf1
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using pf2

/-- Contract a duplicate head `x` when `x ∈ Δ` in the succedent. -/
def viDupHeadR {i : Nat} {L : List (Nat × NumTerm)} {x : SOFormula} {Γ Δ : List SOFormula}
    (hx : x ∈ Δ) (pf : ViProof i L Γ (x :: Δ)) : ViProof i L Γ Δ :=
  viElimDupAfterR [] hx pf

private def viDropLPrefix {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (xs Γ' Δ : List SOFormula),
      (∀ γ ∈ xs, γ ∈ Γ') → ViProof i L (xs ++ Γ') Δ → ViProof i L Γ' Δ
  | [], _, _, _, pf => pf
  | x :: xs, Γ', Δ, h, pf =>
      viDropLPrefix xs Γ' Δ (fun γ hγ => h γ (List.mem_cons_of_mem x hγ))
        (viElimDupAfterL [] (List.mem_append_right xs (h x List.mem_cons_self)) pf)

private def viDropRPrefix {i : Nat} {L : List (Nat × NumTerm)} :
    ∀ (ys Γ Δ' : List SOFormula),
      (∀ δ ∈ ys, δ ∈ Δ') → ViProof i L Γ (ys ++ Δ') → ViProof i L Γ Δ'
  | [], _, _, _, pf => pf
  | y :: ys, Γ, Δ', h, pf =>
      viDropRPrefix ys Γ Δ' (fun δ hδ => h δ (List.mem_cons_of_mem y hδ))
        (viElimDupAfterR [] (List.mem_append_right ys (h y List.mem_cons_self)) pf)

private def viWeakLSuffix {i : Nat} {L : List (Nat × NumTerm)} (Γ₁ : List SOFormula) :
    ∀ (Γ₂ : List SOFormula) {Δ : List SOFormula},
      ViProof i L Γ₁ Δ → ViProof i L (Γ₁ ++ Γ₂) Δ
  | [], _, pf => by simpa only [List.append_nil] using pf
  | a :: Γ₂, _, pf => viPullHeadL Γ₁ a (.weakL a (viWeakLSuffix Γ₁ Γ₂ pf))

private def viWeakRSuffix {i : Nat} {L : List (Nat × NumTerm)} (Δ₁ : List SOFormula) :
    ∀ (Δ₂ : List SOFormula) {Γ : List SOFormula},
      ViProof i L Γ Δ₁ → ViProof i L Γ (Δ₁ ++ Δ₂)
  | [], _, pf => by simpa only [List.append_nil] using pf
  | a :: Δ₂, _, pf => viPullHeadR Δ₁ a (.weakR a (viWeakRSuffix Δ₁ Δ₂ pf))

/-- Full structural weakening/contraction/permutation on the antecedent (`Γ₁ ⊆ Γ₂`). -/
def viStructL {i : Nat} {L : List (Nat × NumTerm)} {Γ₁ Γ₂ Δ : List SOFormula}
    (hL : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (pf : ViProof i L Γ₁ Δ) : ViProof i L Γ₂ Δ :=
  viDropLPrefix Γ₁ Γ₂ Δ hL (viWeakLSuffix Γ₁ Γ₂ pf)

/-- Full structural weakening/contraction/permutation on the succedent (`Δ₁ ⊆ Δ₂`). -/
def viStructR {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ₁ Δ₂ : List SOFormula}
    (hR : ∀ δ ∈ Δ₁, δ ∈ Δ₂) (pf : ViProof i L Γ Δ₁) : ViProof i L Γ Δ₂ :=
  viDropRPrefix Δ₁ Γ Δ₂ hR (viWeakRSuffix Δ₁ Δ₂ pf)

/-- Full structural rule on both sides (`Γ₁ ⊆ Γ₂`, `Δ₁ ⊆ Δ₂`) in `ViProof`. -/
def viStruct {i : Nat} {L : List (Nat × NumTerm)} {Γ₁ Γ₂ Δ₁ Δ₂ : List SOFormula}
    (hL : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (hR : ∀ δ ∈ Δ₁, δ ∈ Δ₂) (pf : ViProof i L Γ₁ Δ₁) :
    ViProof i L Γ₂ Δ₂ :=
  viStructR hR (viStructL hL pf)

/-- Single-premise cut helper pulling `φ` to the front of `Δ` / `Γ` via `ViProof.cut`. -/
def viCut1 {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (hcut : IsSigmaOrPiB (max 1 i) φ = true)
    (h1 : ViProof i L Γ [φ]) (h2 : ViProof i L (φ :: Γ) Δ) :
    ViProof i L Γ Δ :=
  .cut φ hcut (viStructR (fun δ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) h1) h2

/-- Derive `⊥` on the left (`ViProof.ofV0Ext`) inside any `ViProof i` sequent. -/
def viBotL {i : Nat} {L : List (Nat × NumTerm)} (Γ Δ : List SOFormula) :
    ViProof i L (.s0 (.const false) :: Γ) Δ :=
  viStruct (fun γ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
    (fun _ h => absurd h List.not_mem_nil)
    (.ofV0Ext (L := L) (Γ := [.const false]) (Δ := []) .constFalseL)

/-- Classical excluded middle for bounded string existential `⊢ ∃W ≤ t, ψ, ∀W ≤ t, ¬ ψ` in
`ViProof i` (`Z'` fresh for `t` and `ψ`). -/
def viExStrEM {i : Nat} (W Z' : Nat) (t : NumTerm) (ψ : SOFormula)
    (hZt : t.hasStrVar Z' = false)
    (hZψ : Z' = W ∨ ψ.hasStrVar Z' = false) :
    ViProof i [] [] [.exStr W t ψ, .allStr W t (.neg ψ)] := by
  have hL : (Z', t) ∈ ([(Z', t)] : List (Nat × NumTerm)) := List.mem_cons_self
  have hZb : Z' = W ∨ ψ.hasBoundStrVar Z' = false :=
    hZψ.elim Or.inl fun h => Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ h)
  have hZn : Z' = W ∨ (SOFormula.neg ψ).hasStrVar Z' = false := hZψ
  have h1 : ViProof i [(Z', t)] [] [.neg (ψ.renameStr W Z'), ψ.renameStr W Z'] :=
    .negR (ψ.renameStr W Z') (.ax _)
  have h2 : ViProof i [(Z', t)] [] [ψ.renameStr W Z', .neg (ψ.renameStr W Z')] :=
    viSwapR h1
  have h3 : ViProof i [(Z', t)] [] [.exStr W t ψ, .neg (ψ.renameStr W Z')] :=
    .exStrRename W Z' t ψ hL hZb h2
  have h4 : ViProof i [(Z', t)] [] [.neg (ψ.renameStr W Z'), .exStr W t ψ] :=
    viSwapR h3
  have h5 : ViProof i [] [] [.allStr W t (.neg ψ), .exStr W t ψ] :=
    .allStrR W Z' t (.neg ψ)
      (fun p hp => by cases hp) hZt (fun _ h => by cases h)
      (fun δ hδ => by
        rw [List.mem_singleton.mp hδ]
        dsimp only [SOFormula.hasFreeStrVar]
        by_cases hZW : W = Z'
        · simp [hZW, hZt]
        · have hne : Z' ≠ W := Ne.symm hZW
          have hfa := hZψ.resolve_left hne
          simp [hZW, hZt, SOFormula.hasFreeStrVar_false_of_hasStrVar_false ψ hfa])
      hZn h4
  exact viSwapR h5

/-- Convenience tactic closing `List SOFormula` inclusion goals `(∀ φ ∈ Γ₁, φ ∈ Γ₂)` in `ViProof`. -/
macro "viMem" : tactic => `(tactic| (
  intro _ h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false, false_or] at h ⊢
  repeat (any_goals refine Or.elim h (fun h => ?_) (fun h => ?_))
  all_goals (try subst h)
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1))

/-- Lift any `V0ExtProof Γ Δ` into `ViProof i L Γ' Δ'` matching `.s0` occurrences. -/
def viV0Ext {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form}
    {Γ' Δ' : List SOFormula} (pf : V0ExtProof Γ Δ)
    (hL : ∀ γ ∈ Γ, .s0 γ ∈ Γ') (hR : ∀ δ ∈ Δ, .s0 δ ∈ Δ') :
    ViProof i L Γ' Δ' :=
  viStruct
    (fun γ' hγ' => by
      rcases List.mem_map.mp hγ' with ⟨γ, hγ, rfl⟩
      exact hL γ hγ)
    (fun δ' hδ' => by
      rcases List.mem_map.mp hδ' with ⟨δ, hδ, rfl⟩
      exact hR δ hδ)
    (.ofV0Ext (L := L) pf)

/-- Derived `ViProof` biconditional introduction (`φ :: Γ ⊢ ψ :: Δ` and `ψ :: Γ ⊢ φ :: Δ`). -/
def viIffR {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (φ ψ : SOFormula)
    (h1 : ViProof i L (φ :: Γ) (ψ :: Δ)) (h2 : ViProof i L (ψ :: Γ) (φ :: Δ)) :
    ViProof i L Γ (φ.iff ψ :: Δ) :=
  .andR (.imp φ ψ) (.imp ψ φ) (.impR φ ψ h1) (.impR ψ φ h2)

/-- Left elimination of `φ ↔ ψ`: from `φ` and `φ ↔ ψ`, conclude `ψ`. -/
def viIffL₁ {i : Nat} {L : List (Nat × NumTerm)} (φ ψ : SOFormula) :
    ViProof i L [φ.iff ψ, φ] [ψ] :=
  .andL (.imp φ ψ) (.imp ψ φ)
    (viStructL (by viMem)
      (.impL φ ψ (viStructR (by viMem) (.ax φ)) (viSwapL (.weakL φ (.ax ψ)))))

/-- Right elimination of `φ ↔ ψ`: from `ψ` and `φ ↔ ψ`, conclude `φ`. -/
def viIffL₂ {i : Nat} {L : List (Nat × NumTerm)} (φ ψ : SOFormula) :
    ViProof i L [φ.iff ψ, ψ] [φ] :=
  .andL (.imp φ ψ) (.imp ψ φ)
    (viStructL (by viMem)
      (.impL ψ φ (viStructR (by viMem) (.ax ψ)) (viSwapL (.weakL ψ (.ax φ)))))

/-- Cut equivalence `[φ] ⇒ [ψ]` on the succedent via `IsSigmaOrPiB (max 1 i) φ`. -/
def viRewriteR {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (φ ψ : SOFormula)
    (hcut : IsSigmaOrPiB (max 1 i) φ = true)
    (heq : ViProof i L (φ :: Γ) [ψ])
    (hmain : ViProof i L Γ (φ :: Δ)) :
    ViProof i L Γ (ψ :: Δ) :=
  .cut φ hcut (viStructR (by viMem) hmain) (viStructR (by viMem) heq)

/-- Cut equivalence `[ψ] ⇒ [φ]` on the antecedent via `IsSigmaOrPiB (max 1 i) φ`. -/
def viRewriteL {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (φ ψ : SOFormula)
    (hcut : IsSigmaOrPiB (max 1 i) φ = true)
    (heq : ViProof i L (ψ :: Γ) [φ])
    (hmain : ViProof i L (φ :: Γ) Δ) :
    ViProof i L (ψ :: Γ) Δ :=
  .cut φ hcut (viStructR (by viMem) heq) (viStructL (by viMem) hmain)

/-! ### Section 1B: `V0ExtProof` & `ViProof` Alpha-Congruence and String-Definition Extensionality -/

private theorem sameArithShapeEnv_symm' {A : List SigmaB0Form} :
    ∀ {φ₁ φ₂ : SigmaB0Form} {s₁ s₂ : Nat → NumTerm},
      SameArithShapeEnv A s₁ s₂ φ₁ φ₂ → SameArithShapeEnv A s₂ s₁ φ₂ φ₁ := by
  intro φ₁
  induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact fun ρ L hA => (h ρ L hA).symm
  | mem _ _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨h.1.symm, fun ρ L hA => (h.2 ρ L hA).symm⟩
  | const _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact h.symm
  | neg _ ih =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨fun ρ L hA => (h.1 ρ L hA).symm, fun t => ih (h.2 t)⟩

private theorem evalLen_congr_maxVar' (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x ≤ t.maxVar, ρ₁ x = ρ₂ x) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var x, h => h x (Nat.le_refl x)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [evalLen_congr_maxVar' ρ₁ ρ₂ L t₁ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        evalLen_congr_maxVar' ρ₁ ρ₂ L t₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [evalLen_congr_maxVar' ρ₁ ρ₂ L t₁ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        evalLen_congr_maxVar' ρ₁ ρ₂ L t₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]

private theorem sameArithShapeEnv_congr' {A : List SigmaB0Form} :
    ∀ {φ₁ φ₂ : SigmaB0Form} {s₁ s₁' s₂ s₂' : Nat → NumTerm},
      (∀ x ≤ φ₁.maxVar, ∀ ρ L, satArithList A ρ L → (s₁ x).evalLen ρ L = (s₁' x).evalLen ρ L) →
      (∀ x ≤ φ₂.maxVar, ∀ ρ L, satArithList A ρ L → (s₂ x).evalLen ρ L = (s₂' x).evalLen ρ L) →
      SameArithShapeEnv A s₁ s₂ φ₁ φ₂ → SameArithShapeEnv A s₁' s₂' φ₁ φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h; cases φ₂ <;> try exact False.elim h
      rename_i a₂ b₂
      intro ρ L hA
      have ha1 := evalLen_congr_maxVar' _ _ L a₁ fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_left _ _)) ρ L hA
      have hb1 := evalLen_congr_maxVar' _ _ L b₁ fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_right _ _)) ρ L hA
      have ha2 := evalLen_congr_maxVar' _ _ L a₂ fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_left _ _)) ρ L hA
      have hb2 := evalLen_congr_maxVar' _ _ L b₂ fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_right _ _)) ρ L hA
      dsimp only [evalSub] at ha1 hb1 ha2 hb2 ⊢
      rw [← ha1, ← hb1, ← ha2, ← hb2]; exact h ρ L hA
  | mem t₁ X₁ =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h; cases φ₂ <;> try exact False.elim h
      refine ⟨h.1, fun ρ L hA => ?_⟩
      dsimp only [evalSub]
      rw [← evalLen_congr_maxVar' _ _ L t₁ (fun x hx => h1 x hx ρ L hA),
        ← evalLen_congr_maxVar' _ _ L _ (fun x hx => h2 x hx ρ L hA)]
      exact h.2 ρ L hA
  | const _ =>
      intro φ₂ _ _ _ _ _ _ h
      cases φ₂ <;> try exact False.elim h
      exact h
  | neg _ ih =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h; cases φ₂ <;> try exact False.elim h
      exact ih h1 h2 h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h; cases φ₂ <;> try exact False.elim h
      exact ⟨ih1 (fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_left _ _)))
          (fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_left _ _))) h.1,
        ih2 (fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_right _ _)))
          (fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_right _ _))) h.2⟩
  | bAll x₁ b₁ φ₁ ih | bEx x₁ b₁ φ₁ ih =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h; cases φ₂ <;> try exact False.elim h
      rename_i x₂ b₂ φ₂
      refine ⟨fun ρ L hA => ?_, fun t => ih ?_ ?_ (h.2 t)⟩
      · dsimp only [evalSub]
        rw [← evalLen_congr_maxVar' _ _ L b₁ (fun x hx =>
              h1 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) ρ L hA),
          ← evalLen_congr_maxVar' _ _ L b₂ (fun x hx =>
              h2 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) ρ L hA)]
        exact h.1 ρ L hA
      · intro x hx ρ L hA
        by_cases hxx : x = x₁
        · subst hxx; simp
        · rw [updateEnv_ne _ _ hxx, updateEnv_ne _ _ hxx]
          exact h1 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) ρ L hA
      · intro x hx ρ L hA
        by_cases hxx : x = x₂
        · subst hxx; simp
        · rw [updateEnv_ne _ _ hxx, updateEnv_ne _ _ hxx]
          exact h2 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) ρ L hA

private theorem sameArithShapeEnv_freshen_left' {A : List SigmaB0Form} :
    ∀ (φ₁ φ₂ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ x ≤ φ₁.maxVar, ren x < next) →
      SameArithShapeEnv A (fun x => s₁ (ren x)) s₂ φ₁ φ₂ →
      SameArithShapeEnv A s₁ s₂ (φ₁.freshen ren next).1 φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ ren _ s₁ s₂ _ h; cases φ₂ <;> try exact False.elim h
      intro ρ L hA; dsimp only [SigmaB0Form.freshen, evalSub]
      rw [NumTerm.evalLen_mapVar ren _ _ L a₁ (fun _ _ => rfl),
        NumTerm.evalLen_mapVar ren _ _ L b₁ (fun _ _ => rfl)]
      exact h ρ L hA
  | mem t₁ X₁ =>
      intro φ₂ ren _ s₁ s₂ _ h; cases φ₂ <;> try exact False.elim h
      refine ⟨h.1, fun ρ L hA => ?_⟩
      dsimp only [SigmaB0Form.freshen, evalSub]
      rw [NumTerm.evalLen_mapVar ren _ _ L t₁ (fun _ _ => rfl)]; exact h.2 ρ L hA
  | const _ =>
      intro φ₂ _ _ _ _ _ h
      cases φ₂ <;> try exact False.elim h
      exact h
  | neg _ ih =>
      intro φ₂ ren next s₁ s₂ hlt h; cases φ₂ <;> try exact False.elim h
      exact ih _ ren next s₁ s₂ hlt h
  | and φ₁ ψ₁ ih1 ih2 | or φ₁ ψ₁ ih1 ih2 =>
      intro φ₂ ren next s₁ s₂ hlt h; cases φ₂ <;> try exact False.elim h
      exact ⟨ih1 _ ren next s₁ s₂ (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _))) h.1,
        ih2 _ ren (φ₁.freshen ren next).2 s₁ s₂
          (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _)))
            (φ₁.freshen_le_snd ren next)) h.2⟩
  | bAll x₁ b₁ φ₁ ih | bEx x₁ b₁ φ₁ ih =>
      intro φ₂ ren next s₁ s₂ hlt h; cases φ₂ <;> try exact False.elim h
      rename_i x₂ b₂ φ₂
      refine ⟨fun ρ L hA => ?_, fun t => ih φ₂ (updateEnv ren x₁ next) (next + 1)
        (updateEnv s₁ next t) (updateEnv s₂ x₂ t) ?_ (sameArithShapeEnv_congr' ?_ (fun _ _ _ _ _ => rfl) (h.2 t))⟩
      · dsimp only [evalSub]; rw [NumTerm.evalLen_mapVar ren _ _ L b₁ (fun _ _ => rfl)]; exact h.1 ρ L hA
      · intro y hy
        by_cases hyx : y = x₁
        · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · rw [updateEnv_ne _ _ hyx]
          exact Nat.lt_succ_of_lt (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro y hy ρ L _
        by_cases hyx : y = x₁
        · subst hyx; simp
        · have hne : ren y ≠ next := Nat.ne_of_lt (hlt y
            (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp [updateEnv, hyx, hne]

/-- Syntactic `V0ExtProof` equivalence between `φ` and `(φ.freshen id next).1` when
`φ.maxVar < next`. -/
def v0Ext_freshen_iff (φ : SigmaB0Form) (next : Nat) (h : φ.maxVar < next) :
    V0ExtProof [(φ.freshen id next).1] [φ] × V0ExtProof [φ] [(φ.freshen id next).1] :=
  v0ShapeEq (φ.freshen id next).1 φ
    (sameArithShapeEnv_freshen_left' φ φ id next NumTerm.var NumTerm.var
      (fun _ hx => Nat.lt_of_le_of_lt hx h)
      (sameArithShapeEnv_self [] φ NumTerm.var NumTerm.var fun _ _ _ _ _ => rfl))

private theorem numTerm_substNum_unused (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, t.maxVar < x → t.substNum x s = t
  | .var y, h => by
      dsimp only [NumTerm.maxVar] at h
      have hy : y ≠ x := Nat.ne_of_lt h
      simp [NumTerm.substNum, hy]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s a (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        numTerm_substNum_unused x s b (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]
  | .mul a b, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s a (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        numTerm_substNum_unused x s b (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]

private theorem sameArithShapeEnv_substNum_freshen_comm (b : Nat) (t₁ t₂ : NumTerm) :
    ∀ (φ : SigmaB0Form) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat) (s₁ s₂ : Nat → NumTerm),
      b < n₁ → b < n₂ → t₁.maxVar < n₁ → t₂.maxVar < n₂ →
      (∀ y ≤ φ.maxVar, ren₁ y < n₁ ∧ ren₂ y < n₂ ∧
        (ren₁ y = b ↔ ren₂ y = b) ∧
        (ren₁ y ≠ b → ∀ ρ L, (s₁ (ren₁ y)).evalLen ρ L = (s₂ (ren₂ y)).evalLen ρ L)) →
      (∀ ρ L, t₁.evalLen (fun y => (s₁ y).evalLen ρ L) L =
        t₂.evalLen (fun y => (s₂ y).evalLen ρ L) L) →
      SameArithShapeEnv [] s₁ s₂
        ((φ.freshen ren₁ n₁).1.substNumRaw b t₁)
        ((φ.freshen ren₂ n₂).1.substNumRaw b t₂) := by
  intro φ
  induction φ with
  | eq a c | le a c | lt a c =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ _ _ _ _ hmap ht ρ L _
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar c.maxVar →
          ((u.mapVar ren₁).substNum b t₁).evalLen (fun y => (s₁ y).evalLen ρ L) L =
          ((u.mapVar ren₂).substNum b t₂).evalLen (fun y => (s₂ y).evalLen ρ L) L := by
        intro u hu
        rw [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum,
          NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
        refine evalLen_congr_maxVar' _ _ L u fun y hy => ?_
        have hm := hmap y (Nat.le_trans hy hu)
        by_cases hyb : ren₁ y = b
        · have hyb2 : ren₂ y = b := hm.2.2.1.mp hyb
          simp only [hyb, hyb2, updateEnv_same]
          exact ht ρ L
        · have hyb2 : ren₂ y ≠ b := fun h => hyb (hm.2.2.1.mpr h)
          simp only [hyb, hyb2, updateEnv_ne, ne_eq, not_false_eq_true]
          exact hm.2.2.2 hyb ρ L
      rw [hl a (Nat.le_max_left _ _), hl c (Nat.le_max_right _ _)]
  | mem u X =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ _ _ _ _ hmap ht
      refine ⟨rfl, fun ρ L _ => ?_⟩
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, evalSub]
      rw [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum,
        NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
        NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
      refine evalLen_congr_maxVar' _ _ L u fun y hy => ?_
      have hm := hmap y hy
      by_cases hyb : ren₁ y = b
      · have hyb2 : ren₂ y = b := hm.2.2.1.mp hyb
        simp only [hyb, hyb2, updateEnv_same]; exact ht ρ L
      · have hyb2 : ren₂ y ≠ b := fun h => hyb (hm.2.2.1.mpr h)
        simp only [hyb, hyb2, updateEnv_ne, ne_eq, not_false_eq_true]
        exact hm.2.2.2 hyb ρ L
  | const _ => intros; rfl
  | neg _ ih =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ hbn1 hbn2 ht1 ht2 hmap ht
      exact ih ren₁ ren₂ n₁ n₂ s₁ s₂ hbn1 hbn2 ht1 ht2 hmap ht
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ hbn1 hbn2 ht1 ht2 hmap ht
      refine ⟨ih1 ren₁ ren₂ n₁ n₂ s₁ s₂ hbn1 hbn2 ht1 ht2
          (fun y hy => hmap y (Nat.le_trans hy (Nat.le_max_left _ _))) ht,
        ih2 ren₁ ren₂ (φ₁.freshen ren₁ n₁).2 (φ₁.freshen ren₂ n₂).2 s₁ s₂
          (Nat.lt_of_lt_of_le hbn1 (φ₁.freshen_le_snd ren₁ n₁))
          (Nat.lt_of_lt_of_le hbn2 (φ₁.freshen_le_snd ren₂ n₂))
          (Nat.lt_of_lt_of_le ht1 (φ₁.freshen_le_snd ren₁ n₁))
          (Nat.lt_of_lt_of_le ht2 (φ₁.freshen_le_snd ren₂ n₂))
          (fun y hy => by
            have hm := hmap y (Nat.le_trans hy (Nat.le_max_right _ _))
            exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren₁ n₁),
              Nat.lt_of_lt_of_le hm.2.1 (φ₁.freshen_le_snd ren₂ n₂), hm.2.2⟩) ht⟩
  | bAll y u body ih | bEx y u body ih =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ hbn1 hbn2 ht1 ht2 hmap ht
      have hbne1 : n₁ ≠ b := Nat.ne_of_gt hbn1
      have hbne2 : n₂ ≠ b := Nat.ne_of_gt hbn2
      simp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SameArithShapeEnv,
        hbne1, hbne2, ↓reduceIte]
      refine ⟨fun ρ L _ => ?_, fun arg => ?_⟩
      · dsimp only [evalSub]
        rw [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum,
          NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
        refine evalLen_congr_maxVar' _ _ L u fun z hz => ?_
        have hm := hmap z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
        by_cases hzb : ren₁ z = b
        · have hzb2 : ren₂ z = b := hm.2.2.1.mp hzb
          simp only [hzb, hzb2, updateEnv_same]; exact ht ρ L
        · have hzb2 : ren₂ z ≠ b := fun h => hzb (hm.2.2.1.mpr h)
          simp only [hzb, hzb2, updateEnv_ne, ne_eq, not_false_eq_true]
          exact hm.2.2.2 hzb ρ L
      · refine ih (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂) (n₁ + 1) (n₂ + 1)
          (updateEnv s₁ n₁ arg) (updateEnv s₂ n₂ arg)
          (Nat.lt_succ_of_lt hbn1) (Nat.lt_succ_of_lt hbn2)
          (Nat.lt_succ_of_lt ht1) (Nat.lt_succ_of_lt ht2) (fun z hz => ?_) (fun ρ L => ?_)
        · have hzφ : z ≤ max y (max u.maxVar body.maxVar) :=
            Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          by_cases hzy : z = y
          · subst hzy
            simp only [updateEnv_same]
            refine ⟨Nat.lt_succ_self n₁, Nat.lt_succ_self n₂, ⟨fun h => absurd h hbne1, fun h => absurd h hbne2⟩,
              fun _ ρ L => by simp only [updateEnv_same]⟩
          · have hm := hmap z hzφ
            have hne1 : ren₁ z ≠ n₁ := Nat.ne_of_lt hm.1
            have hne2 : ren₂ z ≠ n₂ := Nat.ne_of_lt hm.2.1
            simp only [updateEnv_ne _ _ hzy]
            refine ⟨Nat.lt_succ_of_lt hm.1, Nat.lt_succ_of_lt hm.2.1, hm.2.2.1, fun hnb ρ L => ?_⟩
            simp only [updateEnv_ne _ _ hne1, updateEnv_ne _ _ hne2]
            exact hm.2.2.2 hnb ρ L
        · have h1 := evalLen_congr_maxVar' (fun w => (updateEnv s₁ n₁ arg w).evalLen ρ L)
              (fun w => (s₁ w).evalLen ρ L) L t₁ fun w hw => by
            have hwn : w ≠ n₁ := Nat.ne_of_lt (Nat.lt_of_le_of_lt hw ht1)
            simp [updateEnv_ne _ _ hwn]
          have h2 := evalLen_congr_maxVar' (fun w => (updateEnv s₂ n₂ arg w).evalLen ρ L)
              (fun w => (s₂ w).evalLen ρ L) L t₂ fun w hw => by
            have hwn : w ≠ n₂ := Nat.ne_of_lt (Nat.lt_of_le_of_lt hw ht2)
            simp [updateEnv_ne _ _ hwn]
          rw [h1, h2, ht ρ L]

private theorem numTerm_substNum_of_forall_ne (b : Nat) (s : NumTerm) (ren : Nat → Nat) :
    ∀ t : NumTerm, (∀ v ≤ t.maxVar, ren v ≠ b) → (t.mapVar ren).substNum b s = t.mapVar ren
  | .var v, h => by
      dsimp only [NumTerm.mapVar, NumTerm.substNum]
      have hne : ren v ≠ b := h v (Nat.le_refl v)
      simp [hne]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a c, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.mapVar, NumTerm.substNum]
      rw [numTerm_substNum_of_forall_ne b s ren a (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTerm_substNum_of_forall_ne b s ren c (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .mul a c, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.mapVar, NumTerm.substNum]
      rw [numTerm_substNum_of_forall_ne b s ren a (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTerm_substNum_of_forall_ne b s ren c (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]

private theorem sigmaB0_freshen_substNumRaw_unused (b : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n : Nat),
      (∀ v ≤ φ.maxVar, ren v ≠ b) →
      (φ.freshen ren n).1.substNumRaw b s = (φ.freshen ren n).1
  | .eq a c, ren, _, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_of_forall_ne b s ren a (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTerm_substNum_of_forall_ne b s ren c (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .le a c, ren, _, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_of_forall_ne b s ren a (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTerm_substNum_of_forall_ne b s ren c (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .lt a c, ren, _, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_of_forall_ne b s ren a (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTerm_substNum_of_forall_ne b s ren c (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .mem u _, ren, _, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_of_forall_ne b s ren u h]
  | .const _, _, _, _ => rfl
  | .neg φ, ren, n, h =>
      congrArg SigmaB0Form.neg (sigmaB0_freshen_substNumRaw_unused b s φ ren n h)
  | .and φ₁ φ₂, ren, n, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [sigmaB0_freshen_substNumRaw_unused b s φ₁ ren n
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        sigmaB0_freshen_substNumRaw_unused b s φ₂ ren (φ₁.freshen ren n).2
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .or φ₁ φ₂, ren, n, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [sigmaB0_freshen_substNumRaw_unused b s φ₁ ren n
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        sigmaB0_freshen_substNumRaw_unused b s φ₂ ren (φ₁.freshen ren n).2
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .bAll y u body, ren, n, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_of_forall_ne b s ren u
        (fun v hv => h v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1
      by_cases hnb : n = b
      · simp [hnb]
      · simp only [hnb, ↓reduceIte]
        exact sigmaB0_freshen_substNumRaw_unused b s body (updateEnv ren y n) (n + 1) fun v hv => by
          by_cases hvy : v = y
          · subst hvy; simp [hnb]
          · simp [updateEnv_ne _ _ hvy]
            exact h v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx y u body, ren, n, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_of_forall_ne b s ren u
        (fun v hv => h v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1
      by_cases hnb : n = b
      · simp [hnb]
      · simp only [hnb, ↓reduceIte]
        exact sigmaB0_freshen_substNumRaw_unused b s body (updateEnv ren y n) (n + 1) fun v hv => by
          by_cases hvy : v = y
          · subst hvy; simp [hnb]
          · simp [updateEnv_ne _ _ hvy]
            exact h v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem sameArithShapeEnv_freshen2 :
    ∀ (φ : SigmaB0Form) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ v ≤ φ.maxVar, ren₁ v < n₁ ∧ ren₂ v < n₂ ∧
        ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ (φ.freshen ren₁ n₁).1 (φ.freshen ren₂ n₂).1
  | .eq a c, ren₁, ren₂, n₁, n₂, s₁, s₂, hmap => fun ρ L _ => by
      dsimp only [SigmaB0Form.freshen, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar c.maxVar →
          (u.mapVar ren₁).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          (u.mapVar ren₂).evalLen (fun v => (s₂ v).evalLen ρ L) L := fun u hu => by
        rw [NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
        exact evalLen_congr_maxVar' _ _ L u fun v hv =>
          (hmap v (Nat.le_trans hv hu)).2.2 ρ L
      rw [hl a (Nat.le_max_left _ _), hl c (Nat.le_max_right _ _)]
  | .le a c, ren₁, ren₂, n₁, n₂, s₁, s₂, hmap => fun ρ L _ => by
      dsimp only [SigmaB0Form.freshen, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar c.maxVar →
          (u.mapVar ren₁).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          (u.mapVar ren₂).evalLen (fun v => (s₂ v).evalLen ρ L) L := fun u hu => by
        rw [NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
        exact evalLen_congr_maxVar' _ _ L u fun v hv =>
          (hmap v (Nat.le_trans hv hu)).2.2 ρ L
      rw [hl a (Nat.le_max_left _ _), hl c (Nat.le_max_right _ _)]
  | .lt a c, ren₁, ren₂, n₁, n₂, s₁, s₂, hmap => fun ρ L _ => by
      dsimp only [SigmaB0Form.freshen, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar c.maxVar →
          (u.mapVar ren₁).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          (u.mapVar ren₂).evalLen (fun v => (s₂ v).evalLen ρ L) L := fun u hu => by
        rw [NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
        exact evalLen_congr_maxVar' _ _ L u fun v hv =>
          (hmap v (Nat.le_trans hv hu)).2.2 ρ L
      rw [hl a (Nat.le_max_left _ _), hl c (Nat.le_max_right _ _)]
  | .mem u _, ren₁, ren₂, _, _, s₁, s₂, hmap => ⟨rfl, fun ρ L _ => by
      dsimp only [SigmaB0Form.freshen, evalSub]
      rw [NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
        NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
      exact evalLen_congr_maxVar' _ _ L u fun v hv => (hmap v hv).2.2 ρ L⟩
  | .const _, _, _, _, _, _, _, _ => rfl
  | .neg φ, ren₁, ren₂, n₁, n₂, s₁, s₂, hmap =>
      sameArithShapeEnv_freshen2 φ ren₁ ren₂ n₁ n₂ s₁ s₂ hmap
  | .and φ₁ φ₂, ren₁, ren₂, n₁, n₂, s₁, s₂, hmap =>
      ⟨sameArithShapeEnv_freshen2 φ₁ ren₁ ren₂ n₁ n₂ s₁ s₂
          (fun v hv => hmap v (Nat.le_trans hv (Nat.le_max_left _ _))),
       sameArithShapeEnv_freshen2 φ₂ ren₁ ren₂ (φ₁.freshen ren₁ n₁).2 (φ₁.freshen ren₂ n₂).2 s₁ s₂
          fun v hv => by
            have hm := hmap v (Nat.le_trans hv (Nat.le_max_right _ _))
            exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren₁ n₁),
              Nat.lt_of_lt_of_le hm.2.1 (φ₁.freshen_le_snd ren₂ n₂), hm.2.2⟩⟩
  | .or φ₁ φ₂, ren₁, ren₂, n₁, n₂, s₁, s₂, hmap =>
      ⟨sameArithShapeEnv_freshen2 φ₁ ren₁ ren₂ n₁ n₂ s₁ s₂
          (fun v hv => hmap v (Nat.le_trans hv (Nat.le_max_left _ _))),
       sameArithShapeEnv_freshen2 φ₂ ren₁ ren₂ (φ₁.freshen ren₁ n₁).2 (φ₁.freshen ren₂ n₂).2 s₁ s₂
          fun v hv => by
            have hm := hmap v (Nat.le_trans hv (Nat.le_max_right _ _))
            exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren₁ n₁),
              Nat.lt_of_lt_of_le hm.2.1 (φ₁.freshen_le_snd ren₂ n₂), hm.2.2⟩⟩
  | .bAll y u body, ren₁, ren₂, n₁, n₂, s₁, s₂, hmap =>
      ⟨fun ρ L _ => by
        dsimp only [SigmaB0Form.freshen, evalSub]
        rw [NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
        exact evalLen_congr_maxVar' _ _ L u fun v hv =>
          (hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2.2 ρ L,
       fun arg => sameArithShapeEnv_freshen2 body (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂)
          (n₁ + 1) (n₂ + 1) (updateEnv s₁ n₁ arg) (updateEnv s₂ n₂ arg) fun v hv => by
            have hvφ : v ≤ max y (max u.maxVar body.maxVar) :=
              Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            by_cases hvy : v = y
            · subst hvy; simp only [updateEnv_same]
              exact ⟨Nat.lt_succ_self n₁, Nat.lt_succ_self n₂, fun _ _ => by simp only [updateEnv_same]⟩
            · have hm := hmap v hvφ
              have hn1 : ren₁ v ≠ n₁ := Nat.ne_of_lt hm.1
              have hn2 : ren₂ v ≠ n₂ := Nat.ne_of_lt hm.2.1
              simp only [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hn1, updateEnv_ne _ _ hn2]
              exact ⟨Nat.lt_succ_of_lt hm.1, Nat.lt_succ_of_lt hm.2.1, hm.2.2⟩⟩
  | .bEx y u body, ren₁, ren₂, n₁, n₂, s₁, s₂, hmap =>
      ⟨fun ρ L _ => by
        dsimp only [SigmaB0Form.freshen, evalSub]
        rw [NumTerm.evalLen_mapVar ren₁ _ _ L u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ L u (fun _ _ => rfl)]
        exact evalLen_congr_maxVar' _ _ L u fun v hv =>
          (hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2.2 ρ L,
       fun arg => sameArithShapeEnv_freshen2 body (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂)
          (n₁ + 1) (n₂ + 1) (updateEnv s₁ n₁ arg) (updateEnv s₂ n₂ arg) fun v hv => by
            have hvφ : v ≤ max y (max u.maxVar body.maxVar) :=
              Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            by_cases hvy : v = y
            · subst hvy; simp only [updateEnv_same]
              exact ⟨Nat.lt_succ_self n₁, Nat.lt_succ_self n₂, fun _ _ => by simp only [updateEnv_same]⟩
            · have hm := hmap v hvφ
              have hn1 : ren₁ v ≠ n₁ := Nat.ne_of_lt hm.1
              have hn2 : ren₂ v ≠ n₂ := Nat.ne_of_lt hm.2.1
              simp only [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hn1, updateEnv_ne _ _ hn2]
              exact ⟨Nat.lt_succ_of_lt hm.1, Nat.lt_succ_of_lt hm.2.1, hm.2.2⟩⟩

private theorem sameArithShapeEnv_bitForm_subst (F : SigmaB0StrDef) (t₁ t₂ : NumTerm)
    (s₁ s₂ : Nat → NumTerm)
    (hsF : ∀ v ≤ F.bitForm.maxVar, ∀ ρ L, (s₁ v).evalLen ρ L = ρ v ∧ (s₂ v).evalLen ρ L = ρ v)
    (ht : ∀ ρ L, t₁.evalLen (fun v => (s₁ v).evalLen ρ L) L =
      t₂.evalLen (fun v => (s₂ v).evalLen ρ L) L) :
    SameArithShapeEnv [] s₁ s₂ (F.bitForm.substNum F.bitVar t₁) (F.bitForm.substNum F.bitVar t₂) := by
  dsimp only [SigmaB0Form.substNum]
  by_cases hFb : F.bitVar ≤ F.bitForm.maxVar
  · refine sameArithShapeEnv_substNum_freshen_comm F.bitVar t₁ t₂ F.bitForm id id _ _ s₁ s₂
      (by omega) (by omega) (by omega) (by omega) ?_ ht
    intro v hv
    have hs := hsF v hv
    exact ⟨by dsimp [id]; omega, by dsimp [id]; omega, Iff.rfl, fun _ ρ L => by
      dsimp [id]; rw [(hs ρ L).1, (hs ρ L).2]⟩
  · have hlt : F.bitForm.maxVar < F.bitVar := Nat.lt_of_not_le hFb
    rw [sigmaB0_freshen_substNumRaw_unused F.bitVar t₁ F.bitForm id _ (fun v hv => by dsimp [id]; omega),
      sigmaB0_freshen_substNumRaw_unused F.bitVar t₂ F.bitForm id _ (fun v hv => by dsimp [id]; omega)]
    refine sameArithShapeEnv_freshen2 F.bitForm id id _ _ s₁ s₂ fun v hv => ?_
    have hs := hsF v hv
    exact ⟨by dsimp [id]; omega, by dsimp [id]; omega, fun ρ L => by
      dsimp [id]; rw [(hs ρ L).1, (hs ρ L).2]⟩

private theorem evalLen_substStrLen_eq_renameStr (Y Z : Nat) (lenT : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, L Z = lenT.evalLen ρ L →
      (t.substStrLen Y lenT).evalLen ρ L = (numTermRenameStr Y Z t).evalLen ρ L
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len U, h => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      by_cases hUY : U = Y
      · subst hUY; simp only [↓reduceIte, NumTerm.evalLen, h]
      · simp only [hUY, ↓reduceIte, NumTerm.evalLen]
  | .add a b, h => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr, NumTerm.evalLen]
      rw [evalLen_substStrLen_eq_renameStr Y Z lenT ρ L a h,
        evalLen_substStrLen_eq_renameStr Y Z lenT ρ L b h]
  | .mul a b, h => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr, NumTerm.evalLen]
      rw [evalLen_substStrLen_eq_renameStr Y Z lenT ρ L a h,
        evalLen_substStrLen_eq_renameStr Y Z lenT ρ L b h]

private theorem numTermRenameStr_mapVar (Y Z : Nat) (ren : Nat → Nat) :
    ∀ t : NumTerm, numTermRenameStr Y Z (t.mapVar ren) = (numTermRenameStr Y Z t).mapVar ren
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => by
      dsimp only [NumTerm.mapVar, numTermRenameStr]
      rw [numTermRenameStr_mapVar Y Z ren a, numTermRenameStr_mapVar Y Z ren b]
  | .mul a b => by
      dsimp only [NumTerm.mapVar, numTermRenameStr]
      rw [numTermRenameStr_mapVar Y Z ren a, numTermRenameStr_mapVar Y Z ren b]

private theorem sigmaB0RenameStr_freshen (Y Z : Nat) (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat),
      sigmaB0RenameStr Y Z (φ.freshen ren next).1 = ((sigmaB0RenameStr Y Z φ).freshen ren next).1
  | .eq a b, _ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]
      rw [numTermRenameStr_mapVar, numTermRenameStr_mapVar]
  | .le a b, _ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]
      rw [numTermRenameStr_mapVar, numTermRenameStr_mapVar]
  | .lt a b, _ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]
      rw [numTermRenameStr_mapVar, numTermRenameStr_mapVar]
  | .mem t _, _ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]
      rw [numTermRenameStr_mapVar]
  | .const _, _ => rfl
  | .neg φ, next => congrArg SigmaB0Form.neg (sigmaB0RenameStr_freshen Y Z ren φ next)
  | .and φ ψ, next => by
      have hf : ((sigmaB0RenameStr Y Z φ).freshen ren next).2 = (φ.freshen ren next).2 := by
        clear * -
        induction φ generalizing ren next with
        | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => rfl
        | neg φ ih => exact ih ren next
        | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
            dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
            rw [ih1 ren next, ih2 ren _]
        | bAll x _ φ ih | bEx x _ φ ih =>
            dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
            exact ih (updateEnv ren x next) (next + 1)
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [sigmaB0RenameStr_freshen Y Z ren φ next, hf, sigmaB0RenameStr_freshen Y Z ren ψ _]
  | .or φ ψ, next => by
      have hf : ((sigmaB0RenameStr Y Z φ).freshen ren next).2 = (φ.freshen ren next).2 := by
        clear * -
        induction φ generalizing ren next with
        | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => rfl
        | neg φ ih => exact ih ren next
        | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
            dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
            rw [ih1 ren next, ih2 ren _]
        | bAll x _ φ ih | bEx x _ φ ih =>
            dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
            exact ih (updateEnv ren x next) (next + 1)
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [sigmaB0RenameStr_freshen Y Z ren φ next, hf, sigmaB0RenameStr_freshen Y Z ren ψ _]
  | .bAll x b φ, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [numTermRenameStr_mapVar, sigmaB0RenameStr_freshen Y Z (updateEnv ren x next) φ (next + 1)]
  | .bEx x b φ, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [numTermRenameStr_mapVar, sigmaB0RenameStr_freshen Y Z (updateEnv ren x next) φ (next + 1)]

private theorem sigmaB0RenameStr_maxVar (Y Z : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr Y Z φ).maxVar = φ.maxVar := by
  intro φ
  induction φ with
  | eq a b | le a b | lt a b =>
      have hm : ∀ t : NumTerm, (numTermRenameStr Y Z t).maxVar = t.maxVar := fun t => by
        induction t with
        | var _ | zero | one | len _ => rfl
        | add t₁ t₂ i1 i2 | mul t₁ t₂ i1 i2 =>
            dsimp only [numTermRenameStr, NumTerm.maxVar]; rw [i1, i2]
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [hm a, hm b]
  | mem t _ =>
      have hm : ∀ u : NumTerm, (numTermRenameStr Y Z u).maxVar = u.maxVar := fun u => by
        induction u with
        | var _ | zero | one | len _ => rfl
        | add t₁ t₂ i1 i2 | mul t₁ t₂ i1 i2 =>
            dsimp only [numTermRenameStr, NumTerm.maxVar]; rw [i1, i2]
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [hm t]
  | const _ => rfl
  | neg _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [ih1, ih2]
  | bAll _ b _ ih | bEx _ b _ ih =>
      have hm : ∀ u : NumTerm, (numTermRenameStr Y Z u).maxVar = u.maxVar := fun u => by
        induction u with
        | var _ | zero | one | len _ => rfl
        | add t₁ t₂ i1 i2 | mul t₁ t₂ i1 i2 =>
            dsimp only [numTermRenameStr, NumTerm.maxVar]; rw [i1, i2]
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [hm b, ih]

private theorem sigmaB0_qdepth_renameStr (Y Z : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr Y Z φ).qdepth = φ.qdepth
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => sigmaB0_qdepth_renameStr Y Z φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.qdepth]
      rw [sigmaB0_qdepth_renameStr Y Z φ, sigmaB0_qdepth_renameStr Y Z ψ]
  | .bAll _ _ φ | .bEx _ _ φ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.qdepth]
      rw [sigmaB0_qdepth_renameStr Y Z φ]

private theorem sameArithShapeEnv_substStrRaw_freshen2 (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ : SigmaB0Form) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat) (s₁ s₂ : Nat → NumTerm),
      F.maxVar < n₁ → F.maxVar < n₂ →
      (∀ v ≤ F.maxVar, ∀ ρ L, (s₁ v).evalLen ρ L = ρ v ∧ (s₂ v).evalLen ρ L = ρ v) →
      (∀ v ≤ φ.maxVar, ren₁ v < n₁ ∧ ren₂ v < n₂ ∧
        ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂
        ((φ.freshen ren₁ n₁).1.substStrRaw Y F)
        ((φ.freshen ren₂ n₂).1.substStrRaw Y F) := by
  intro φ
  induction φ with
  | eq a b | le a b | lt a b =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ _ _ hsF hmap ρ L _
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar b.maxVar →
          ((u.mapVar ren₁).substStrLen Y F.lenTerm).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          ((u.mapVar ren₂).substStrLen Y F.lenTerm).evalLen (fun v => (s₂ v).evalLen ρ L) L := by
        intro u hu
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ _ u (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        exact evalLen_congr_maxVar' _ _ _ u fun v hv =>
          (hmap v (Nat.le_trans hv hu)).2.2 ρ L
      rw [hl a (Nat.le_max_left _ _), hl b (Nat.le_max_right _ _)]
  | mem u X =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ _ _ hsF hmap
      have huEq : ∀ ρ L,
          ((u.mapVar ren₁).substStrLen Y F.lenTerm).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          ((u.mapVar ren₂).substStrLen Y F.lenTerm).evalLen (fun v => (s₂ v).evalLen ρ L) L := by
        intro ρ L
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ _ u (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        exact evalLen_congr_maxVar' _ _ _ u fun v hv => (hmap v hv).2.2 ρ L
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw]
      split_ifs with hXY
      · simp only [SameArithShapeEnv]
        refine ⟨fun ρ L _ => ?_, ?_⟩
        · dsimp only [evalSub]
          have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
              F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
            trans F.lenTerm.evalLen ρ L
            · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
                (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
            · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
                (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
          rw [huEq ρ L, hfl]
        · have hFbf : F.bitForm.maxVar ≤ F.maxVar := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
          exact sameArithShapeEnv_bitForm_subst F
            ((u.mapVar ren₁).substStrLen Y F.lenTerm) ((u.mapVar ren₂).substStrLen Y F.lenTerm)
            s₁ s₂ (fun v hv => hsF v (Nat.le_trans hv hFbf)) huEq
      · exact ⟨rfl, fun ρ L _ => huEq ρ L⟩
  | const _ => intros; rfl
  | neg _ ih =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ hn1 hn2 hsF hmap
      exact ih ren₁ ren₂ n₁ n₂ s₁ s₂ hn1 hn2 hsF hmap
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ hn1 hn2 hsF hmap
      refine ⟨ih1 ren₁ ren₂ n₁ n₂ s₁ s₂ hn1 hn2 hsF
          (fun v hv => hmap v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ih2 ren₁ ren₂ (φ₁.freshen ren₁ n₁).2 (φ₁.freshen ren₂ n₂).2 s₁ s₂
          (Nat.lt_of_lt_of_le hn1 (φ₁.freshen_le_snd ren₁ n₁))
          (Nat.lt_of_lt_of_le hn2 (φ₁.freshen_le_snd ren₂ n₂)) hsF fun v hv => ?_⟩
      have hm := hmap v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren₁ n₁),
        Nat.lt_of_lt_of_le hm.2.1 (φ₁.freshen_le_snd ren₂ n₂), hm.2.2⟩
  | bAll y b body ih | bEx y b body ih =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ hn1 hn2 hsF hmap
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, SameArithShapeEnv]
      refine ⟨fun ρ L _ => ?_, fun arg => ?_⟩
      · dsimp only [evalSub]
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ b (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ _ b (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        exact evalLen_congr_maxVar' _ _ _ b fun v hv =>
          (hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2.2 ρ L
      · refine ih (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂) (n₁ + 1) (n₂ + 1)
          (updateEnv s₁ n₁ arg) (updateEnv s₂ n₂ arg)
          (Nat.lt_succ_of_lt hn1) (Nat.lt_succ_of_lt hn2) (fun v hv ρ L => ?_) (fun v hv => ?_)
        · have hvn1 : v ≠ n₁ := Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hn1)
          have hvn2 : v ≠ n₂ := Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hn2)
          simp only [updateEnv_ne _ _ hvn1, updateEnv_ne _ _ hvn2]
          exact hsF v hv ρ L
        · have hvφ : v ≤ max y (max b.maxVar body.maxVar) :=
            Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          by_cases hvy : v = y
          · subst hvy; simp only [updateEnv_same]
            exact ⟨Nat.lt_succ_self n₁, Nat.lt_succ_self n₂, fun ρ L => by simp only [updateEnv_same]⟩
          · have hm := hmap v hvφ
            have hrn1 : ren₁ v ≠ n₁ := Nat.ne_of_lt hm.1
            have hrn2 : ren₂ v ≠ n₂ := Nat.ne_of_lt hm.2.1
            simp only [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hrn1, updateEnv_ne _ _ hrn2]
            exact ⟨Nat.lt_succ_of_lt hm.1, Nat.lt_succ_of_lt hm.2.1, hm.2.2⟩

private theorem sameArithShapeEnv_substStrRaw_freshen (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n : Nat) (s₁ s₂ : Nat → NumTerm),
      φ.boundVarsGe (F.maxVar + 1) → F.maxVar < n →
      (∀ v ≤ F.maxVar, ∀ ρ L, (s₁ v).evalLen ρ L = ρ v ∧ (s₂ v).evalLen ρ L = ρ v) →
      (∀ v ≤ φ.maxVar, ren v < n ∧ ∀ ρ L, (s₁ v).evalLen ρ L = (s₂ (ren v)).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ (φ.substStrRaw Y F) ((φ.freshen ren n).1.substStrRaw Y F) := by
  intro φ
  induction φ with
  | eq a b | le a b | lt a b =>
      intro ren n s₁ s₂ _ _ hsF hmap ρ L _
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar b.maxVar →
          (u.substStrLen Y F.lenTerm).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          ((u.mapVar ren).substStrLen Y F.lenTerm).evalLen (fun v => (s₂ v).evalLen ρ L) L := by
        intro u hu
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren _ _ _ u (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        exact evalLen_congr_maxVar' _ _ _ u fun v hv =>
          (hmap v (Nat.le_trans hv hu)).2 ρ L
      rw [hl a (Nat.le_max_left _ _), hl b (Nat.le_max_right _ _)]
  | mem u X =>
      intro ren n s₁ s₂ _ _ hsF hmap
      have huEq : ∀ ρ L,
          (u.substStrLen Y F.lenTerm).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          ((u.mapVar ren).substStrLen Y F.lenTerm).evalLen (fun v => (s₂ v).evalLen ρ L) L := by
        intro ρ L
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren _ _ _ u (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        exact evalLen_congr_maxVar' _ _ _ u fun v hv => (hmap v hv).2 ρ L
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw]
      split_ifs with hXY
      · simp only [SameArithShapeEnv]
        refine ⟨fun ρ L _ => ?_, ?_⟩
        · dsimp only [evalSub]
          have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
              F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
            trans F.lenTerm.evalLen ρ L
            · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
                (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
            · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
                (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
          rw [huEq ρ L, hfl]
        · have hFbf : F.bitForm.maxVar ≤ F.maxVar := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
          exact sameArithShapeEnv_bitForm_subst F
            (u.substStrLen Y F.lenTerm) ((u.mapVar ren).substStrLen Y F.lenTerm)
            s₁ s₂ (fun v hv => hsF v (Nat.le_trans hv hFbf)) huEq
      · exact ⟨rfl, fun ρ L _ => huEq ρ L⟩
  | const _ => intros; rfl
  | neg _ ih =>
      intro ren n s₁ s₂ hbv hn hsF hmap
      exact ih ren n s₁ s₂ hbv hn hsF hmap
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro ren n s₁ s₂ hbv hn hsF hmap
      refine ⟨ih1 ren n s₁ s₂ hbv.1 hn hsF
          (fun v hv => hmap v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ih2 ren (φ₁.freshen ren n).2 s₁ s₂ hbv.2
          (Nat.lt_of_lt_of_le hn (φ₁.freshen_le_snd ren n)) hsF fun v hv => ?_⟩
      have hm := hmap v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren n), hm.2⟩
  | bAll y b body ih | bEx y b body ih =>
      intro ren n s₁ s₂ hbv hn hsF hmap
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, SameArithShapeEnv]
      refine ⟨fun ρ L _ => ?_, fun arg => ?_⟩
      · dsimp only [evalSub]
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren _ _ _ b (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        exact evalLen_congr_maxVar' _ _ _ b fun v hv =>
          (hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2 ρ L
      · refine ih (updateEnv ren y n) (n + 1) (updateEnv s₁ y arg) (updateEnv s₂ n arg)
          hbv.2 (Nat.lt_succ_of_lt hn) (fun v hv ρ L => ?_) (fun v hv => ?_)
        · have hvy : v ≠ y := Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hbv.1)
          have hvn : v ≠ n := Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hn)
          simp only [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hvn]
          exact hsF v hv ρ L
        · have hvφ : v ≤ max y (max b.maxVar body.maxVar) :=
            Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          by_cases hvy : v = y
          · subst hvy; simp only [updateEnv_same]
            exact ⟨Nat.lt_succ_self n, fun ρ L => by simp only [updateEnv_same]⟩
          · have hm := hmap v hvφ
            have hrn : ren v ≠ n := Nat.ne_of_lt hm.1
            simp only [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hrn]
            exact ⟨Nat.lt_succ_of_lt hm.1, hm.2⟩

private theorem sameArithShapeEnv_substStrRaw_substNumRaw (Y : Nat) (F : SigmaB0StrDef)
    (x z : Nat) (_hx : F.maxVar < x) (_hz : F.maxVar < z) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n : Nat) (s₁ s₂ : Nat → NumTerm),
      φ.boundVarsGe (F.maxVar + 1) → F.maxVar < n → x < n → z < n →
      (∀ v ≤ F.maxVar, ∀ ρ L, (s₁ v).evalLen ρ L = ρ v ∧ (s₂ v).evalLen ρ L = ρ v) →
      (∀ v ≤ φ.maxVar, ren v < n ∧
        ∀ ρ L, (s₁ v).evalLen ρ L =
          (if ren v = x then (s₂ z).evalLen ρ L else (s₂ (ren v)).evalLen ρ L)) →
      SameArithShapeEnv [] s₁ s₂ (φ.substStrRaw Y F)
        (((φ.freshen ren n).1.substNumRaw x (.var z)).substStrRaw Y F) := by
  intro φ
  induction φ with
  | eq a b | le a b | lt a b =>
      intro ren n s₁ s₂ _ _ _ _ hsF hmap ρ L _
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar b.maxVar →
          (u.substStrLen Y F.lenTerm).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          (((u.mapVar ren).substNum x (.var z)).substStrLen Y F.lenTerm).evalLen
            (fun v => (s₂ v).evalLen ρ L) L := by
        intro u hu
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren _ _ _ u (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        refine evalLen_congr_maxVar' _ _ _ u fun v hv => ?_
        rw [(hmap v (Nat.le_trans hv hu)).2 ρ L]
        by_cases hrx : ren v = x
        · simp [hrx, NumTerm.evalLen]
        · simp [hrx]
      rw [hl a (Nat.le_max_left _ _), hl b (Nat.le_max_right _ _)]
  | mem u X =>
      intro ren n s₁ s₂ _ _ _ _ hsF hmap
      have huEq : ∀ ρ L,
          (u.substStrLen Y F.lenTerm).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          (((u.mapVar ren).substNum x (.var z)).substStrLen Y F.lenTerm).evalLen
            (fun v => (s₂ v).evalLen ρ L) L := by
        intro ρ L
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren _ _ _ u (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        refine evalLen_congr_maxVar' _ _ _ u fun v hv => ?_
        rw [(hmap v hv).2 ρ L]
        by_cases hrx : ren v = x
        · simp [hrx, NumTerm.evalLen]
        · simp [hrx]
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw]
      split_ifs with hXY
      · simp only [SameArithShapeEnv]
        refine ⟨fun ρ L _ => ?_, ?_⟩
        · dsimp only [evalSub]
          have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
              F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
            trans F.lenTerm.evalLen ρ L
            · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
                (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
            · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
                (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
          rw [huEq ρ L, hfl]
        · have hFbf : F.bitForm.maxVar ≤ F.maxVar := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
          exact sameArithShapeEnv_bitForm_subst F
            (u.substStrLen Y F.lenTerm) (((u.mapVar ren).substNum x (.var z)).substStrLen Y F.lenTerm)
            s₁ s₂ (fun v hv => hsF v (Nat.le_trans hv hFbf)) huEq
      · exact ⟨rfl, fun ρ L _ => huEq ρ L⟩
  | const _ => intros; rfl
  | neg _ ih =>
      intro ren n s₁ s₂ hbv hn hxn hzn hsF hmap
      exact ih ren n s₁ s₂ hbv hn hxn hzn hsF hmap
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro ren n s₁ s₂ hbv hn hxn hzn hsF hmap
      refine ⟨ih1 ren n s₁ s₂ hbv.1 hn hxn hzn hsF
          (fun v hv => hmap v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ih2 ren (φ₁.freshen ren n).2 s₁ s₂ hbv.2
          (Nat.lt_of_lt_of_le hn (φ₁.freshen_le_snd ren n))
          (Nat.lt_of_lt_of_le hxn (φ₁.freshen_le_snd ren n))
          (Nat.lt_of_lt_of_le hzn (φ₁.freshen_le_snd ren n)) hsF fun v hv => ?_⟩
      have hm := hmap v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren n), hm.2⟩
  | bAll y b body ih | bEx y b body ih =>
      intro ren n s₁ s₂ hbv hn hxn hzn hsF hmap
      have hnx : n ≠ x := Nat.ne_of_gt hxn
      simp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw,
        hnx, ↓reduceIte, SameArithShapeEnv]
      refine ⟨fun ρ L _ => ?_, fun arg => ?_⟩
      · dsimp only [evalSub]
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren _ _ _ b (fun _ _ => rfl)]
        have hfl : F.lenTerm.evalLen (fun v => (s₁ v).evalLen ρ L) L =
            F.lenTerm.evalLen (fun v => (s₂ v).evalLen ρ L) L := by
          trans F.lenTerm.evalLen ρ L
          · exact evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).1
          · exact (evalLen_congr_maxVar' _ _ L F.lenTerm fun v hv =>
              (hsF v (Nat.le_trans hv (Nat.le_max_left _ _)) ρ L).2).symm
        rw [hfl]
        refine evalLen_congr_maxVar' _ _ _ b fun v hv => ?_
        rw [(hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2 ρ L]
        by_cases hrx : ren v = x
        · simp [hrx, NumTerm.evalLen]
        · simp [hrx]
      · refine ih (updateEnv ren y n) (n + 1) (updateEnv s₁ y arg) (updateEnv s₂ n arg)
          hbv.2 (Nat.lt_succ_of_lt hn) (Nat.lt_succ_of_lt hxn) (Nat.lt_succ_of_lt hzn)
          (fun v hv ρ L => ?_) (fun v hv => ?_)
        · have hvy : v ≠ y := Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hbv.1)
          have hvn : v ≠ n := Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hn)
          simp only [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hvn]
          exact hsF v hv ρ L
        · have hvφ : v ≤ max y (max b.maxVar body.maxVar) :=
            Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          by_cases hvy : v = y
          · subst hvy; simp only [updateEnv_same, hnx, ↓reduceIte]
            exact ⟨Nat.lt_succ_self n, fun ρ L => by simp only [updateEnv_same]⟩
          · have hm := hmap v hvφ
            have hrn : ren v ≠ n := Nat.ne_of_lt hm.1
            have hzn' : z ≠ n := Nat.ne_of_lt hzn
            simp only [updateEnv_ne _ _ hvy]
            refine ⟨Nat.lt_succ_of_lt hm.1, fun ρ L => ?_⟩
            rw [hm.2 ρ L]
            by_cases hrx : ren v = x
            · simp [hrx, updateEnv_ne _ _ hzn']
            · simp [hrx, updateEnv_ne _ _ hrn]

private def s0_substStrRaw_substNum_iff (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form)
    (hbv : φ.boundVarsGe (F.maxVar + 1)) (x z : Nat) (hx : F.maxVar < x) (hz : F.maxVar < z)
    (hxz : x < z) :
    V0ExtProof [(φ.substStrRaw Y F).substNum x (.var z)] [(φ.substNum x (.var z)).substStr Y F] ×
    V0ExtProof [(φ.substNum x (.var z)).substStr Y F] [(φ.substStrRaw Y F).substNum x (.var z)] := by
  let M := max φ.maxVar (NumTerm.var z).maxVar + 1
  let ψM := (φ.freshen id M).1.substNumRaw x (.var z)
  have hMlt : F.maxVar < M := by dsimp only [M, NumTerm.maxVar]; omega
  have hMx : x < M := by dsimp only [M, NumTerm.maxVar]; omega
  have hMz : z < M := by dsimp only [M, NumTerm.maxVar]; omega
  have hψM_bv : ψM.boundVarsGe (F.maxVar + 1) := by
    have hM_bv : (φ.freshen id M).1.boundVarsGe (F.maxVar + 1) :=
      boundVarsGe_mono (Nat.succ_le_of_lt hMlt) _ (SigmaB0Form.freshen_boundVarsGe id φ M)
    have hsub : ∀ a : SigmaB0Form, a.boundVarsGe (F.maxVar + 1) →
        (a.substNumRaw x (.var z)).boundVarsGe (F.maxVar + 1) := by
      intro a; induction a with
      | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => intros; trivial
      | neg _ ih => intro h; exact ih h
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
      | bAll y _ _ ih | bEx y _ _ ih =>
          intro h; refine ⟨h.1, ?_⟩; split_ifs; exact h.2; exact ih h.2
    exact hsub _ hM_bv
  have hStep1 :
      V0ExtProof [(φ.substStrRaw Y F).substNum x (.var z)] [ψM.substStrRaw Y F] ×
      V0ExtProof [ψM.substStrRaw Y F] [(φ.substStrRaw Y F).substNum x (.var z)] := by
    refine v0SubstShape x (.var z) (φ.substStrRaw Y F) (ψM.substStrRaw Y F) ?_
    exact sameArithShapeEnv_substStrRaw_substNumRaw Y F x z hx hz φ id M
      (updateEnv NumTerm.var x (.var z)) NumTerm.var hbv hMlt hMx hMz
      (fun v hv ρ L => by
        have hvx : v ≠ x := Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hx)
        simp [updateEnv_ne _ _ hvx, NumTerm.evalLen])
      (fun v hv => ⟨by dsimp only [id, M, NumTerm.maxVar]; omega, fun ρ L => by
        dsimp only [id]
        by_cases hvx : v = x <;> simp [hvx, updateEnv, NumTerm.evalLen]⟩)
  have hStep2 :
      V0ExtProof [ψM.substStrRaw Y F] [(φ.substNum x (.var z)).substStr Y F] ×
      V0ExtProof [(φ.substNum x (.var z)).substStr Y F] [ψM.substStrRaw Y F] := by
    refine v0ShapeEq (ψM.substStrRaw Y F) ((φ.substNum x (.var z)).substStr Y F) ?_
    change SameArithShapeEnv [] NumTerm.var NumTerm.var (ψM.substStrRaw Y F)
      ((ψM.freshen id _).1.substStrRaw Y F)
    exact sameArithShapeEnv_substStrRaw_freshen Y F ψM id _ NumTerm.var NumTerm.var
      hψM_bv (by omega) (fun v _ ρ L => ⟨rfl, rfl⟩)
      (fun v hv => ⟨by
          have hvle : v ≤ ψM.maxVar := hv
          dsimp only [id]
          exact Nat.lt_succ_of_le (Nat.le_trans hvle (Nat.le_max_left _ _)),
        fun _ _ => rfl⟩)
  exact ⟨v0Cut1 (ψM.substStrRaw Y F) hStep1.1 (v0W hStep2.1 (by v0mem) (by v0mem)),
    v0Cut1 (ψM.substStrRaw Y F) hStep2.2 (v0W hStep1.2 (by v0mem) (by v0mem))⟩

private def sigmaB0ListMaxVar : List SigmaB0Form → Nat
  | [] => 0
  | γ :: Γ => max γ.maxVar (sigmaB0ListMaxVar Γ)

private theorem mem_maxVar_le_sigmaB0ListMaxVar :
    ∀ {Γ : List SigmaB0Form} {γ : SigmaB0Form}, γ ∈ Γ → γ.maxVar ≤ sigmaB0ListMaxVar Γ
  | [], _, h => by cases h
  | _ :: _, _, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (mem_maxVar_le_sigmaB0ListMaxVar hr) (Nat.le_max_right _ _)

private def numTerm_substStrLen_eq (Y : Nat) (F G : SigmaB0StrDef) {Γ₀ : List SigmaB0Form}
    (hLen : V0ExtProof Γ₀ [.eq F.lenTerm G.lenTerm]) :
    ∀ t : NumTerm, V0ExtProof Γ₀ [.eq (t.substStrLen Y F.lenTerm) (t.substStrLen Y G.lenTerm)]
  | .var x => v0W (v0ArithTrue (.eq (.var x) (.var x)) rfl fun ρ L =>
      by simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem)
  | .zero => v0W (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => rfl) (by v0mem) (by v0mem)
  | .one => v0W (v0ArithTrue (.eq .one .one) rfl fun _ _ => rfl) (by v0mem) (by v0mem)
  | .len Z => by
      dsimp only [NumTerm.substStrLen]
      by_cases hZY : Z = Y
      · subst hZY; simpa only [↓reduceIte] using hLen
      · simp only [hZY, ↓reduceIte]
        exact v0W (v0ArithTrue (.eq (.len Z) (.len Z)) rfl fun ρ L =>
          by simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem)
  | .add a b =>
      let aF := a.substStrLen Y F.lenTerm
      let aG := a.substStrLen Y G.lenTerm
      let bF := b.substStrLen Y F.lenTerm
      let bG := b.substStrLen Y G.lenTerm
      let hrule : V0ExtProof [.eq aF aG, .eq bF bG] [.eq (.add aF bF) (.add aG bG)] :=
        .basicArith
          (fun ψ hψ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
            rcases hψ with rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have h1 := of_decide_eq_true (h _ List.mem_cons_self)
            have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            exact ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen, h1, h2]⟩)
      v0Cut1 (.eq aF aG) (numTerm_substStrLen_eq Y F G hLen a)
        (v0Cut1 (.eq bF bG) (v0WeakL _ (numTerm_substStrLen_eq Y F G hLen b))
          (v0W hrule (by v0mem) (by v0mem)))
  | .mul a b =>
      let aF := a.substStrLen Y F.lenTerm
      let aG := a.substStrLen Y G.lenTerm
      let bF := b.substStrLen Y F.lenTerm
      let bG := b.substStrLen Y G.lenTerm
      let hrule : V0ExtProof [.eq aF aG, .eq bF bG] [.eq (.mul aF bF) (.mul aG bG)] :=
        .basicArith
          (fun ψ hψ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
            rcases hψ with rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have h1 := of_decide_eq_true (h _ List.mem_cons_self)
            have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            exact ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen, h1, h2]⟩)
      v0Cut1 (.eq aF aG) (numTerm_substStrLen_eq Y F G hLen a)
        (v0Cut1 (.eq bF bG) (v0WeakL _ (numTerm_substStrLen_eq Y F G hLen b))
          (v0W hrule (by v0mem) (by v0mem)))

private def v0Ext_substStrRaw_extCong (Y : Nat) (F G : SigmaB0StrDef) :
    ∀ (d : Nat) (Γ₀ : List SigmaB0Form)
      (_hLen : V0ExtProof Γ₀ [.eq F.lenTerm G.lenTerm])
      (_hBit : ∀ s : NumTerm,
        V0ExtProof (.lt s F.lenTerm :: Γ₀)
          [(F.bitForm.substNum F.bitVar s).iff (G.bitForm.substNum G.bitVar s)])
      (ψ : SigmaB0Form), ψ.qdepth ≤ d →
      ψ.boundVarsGe (max F.maxVar G.maxVar + 1) →
      V0ExtProof Γ₀ [(ψ.substStrRaw Y F).iff (ψ.substStrRaw Y G)]
  | d, Γ₀, hLen, hBit, .eq a b, _, _ =>
      let aF := a.substStrLen Y F.lenTerm
      let aG := a.substStrLen Y G.lenTerm
      let bF := b.substStrLen Y F.lenTerm
      let bG := b.substStrLen Y G.lenTerm
      let h1 : V0ExtProof [.eq aF aG, .eq bF bG, .eq aF bF] [.eq aG bG] :=
        .basicArith
          (fun ψ hψ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
            rcases hψ with rfl | rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have ha := of_decide_eq_true (h _ List.mem_cons_self)
            have hb := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hq := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by rw [← ha, ← hb, hq])⟩)
      let h2 : V0ExtProof [.eq aF aG, .eq bF bG, .eq aG bG] [.eq aF bF] :=
        .basicArith
          (fun ψ hψ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
            rcases hψ with rfl | rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have ha := of_decide_eq_true (h _ List.mem_cons_self)
            have hb := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hq := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by rw [ha, hb, hq])⟩)
      v0Cut1 (.eq aF aG) (numTerm_substStrLen_eq Y F G hLen a)
        (v0Cut1 (.eq bF bG) (v0WeakL _ (numTerm_substStrLen_eq Y F G hLen b))
          (v0IffR _ _ (v0W h1 (by v0mem) (by v0mem)) (v0W h2 (by v0mem) (by v0mem))))
  | d, Γ₀, hLen, hBit, .le a b, _, _ =>
      let aF := a.substStrLen Y F.lenTerm
      let aG := a.substStrLen Y G.lenTerm
      let bF := b.substStrLen Y F.lenTerm
      let bG := b.substStrLen Y G.lenTerm
      let h1 : V0ExtProof [.eq aF aG, .eq bF bG, .le aF bF] [.le aG bG] :=
        .basicArith
          (fun ψ hψ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
            rcases hψ with rfl | rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have ha := of_decide_eq_true (h _ List.mem_cons_self)
            have hb := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hq := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
      let h2 : V0ExtProof [.eq aF aG, .eq bF bG, .le aG bG] [.le aF bF] :=
        .basicArith
          (fun ψ hψ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
            rcases hψ with rfl | rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have ha := of_decide_eq_true (h _ List.mem_cons_self)
            have hb := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hq := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
      v0Cut1 (.eq aF aG) (numTerm_substStrLen_eq Y F G hLen a)
        (v0Cut1 (.eq bF bG) (v0WeakL _ (numTerm_substStrLen_eq Y F G hLen b))
          (v0IffR _ _ (v0W h1 (by v0mem) (by v0mem)) (v0W h2 (by v0mem) (by v0mem))))
  | d, Γ₀, hLen, hBit, .lt a b, _, _ =>
      let aF := a.substStrLen Y F.lenTerm
      let aG := a.substStrLen Y G.lenTerm
      let bF := b.substStrLen Y F.lenTerm
      let bG := b.substStrLen Y G.lenTerm
      let h1 : V0ExtProof [.eq aF aG, .eq bF bG, .lt aF bF] [.lt aG bG] :=
        .basicArith
          (fun ψ hψ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
            rcases hψ with rfl | rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have ha := of_decide_eq_true (h _ List.mem_cons_self)
            have hb := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hq := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
      let h2 : V0ExtProof [.eq aF aG, .eq bF bG, .lt aG bG] [.lt aF bF] :=
        .basicArith
          (fun ψ hψ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
            rcases hψ with rfl | rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have ha := of_decide_eq_true (h _ List.mem_cons_self)
            have hb := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hq := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
      v0Cut1 (.eq aF aG) (numTerm_substStrLen_eq Y F G hLen a)
        (v0Cut1 (.eq bF bG) (v0WeakL _ (numTerm_substStrLen_eq Y F G hLen b))
          (v0IffR _ _ (v0W h1 (by v0mem) (by v0mem)) (v0W h2 (by v0mem) (by v0mem))))
  | d, Γ₀, hLen, hBit, .mem t Z, _, _ => by
      dsimp only [SigmaB0Form.substStrRaw]
      split_ifs with hZY
      · let tF := t.substStrLen Y F.lenTerm
        let tG := t.substStrLen Y G.lenTerm
        have htEq : V0ExtProof Γ₀ [.eq tF tG] := numTerm_substStrLen_eq Y F G hLen t
        have hlt1 : V0ExtProof [.eq tF tG, .eq F.lenTerm G.lenTerm, .lt tF F.lenTerm] [.lt tG G.lenTerm] :=
          .basicArith
            (fun ψ hψ => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
              rcases hψ with rfl | rfl | rfl | rfl <;> rfl)
            (fun ρ L h => by
              have h1 := of_decide_eq_true (h _ List.mem_cons_self)
              have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hl := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
        have hlt2 : V0ExtProof [.eq tF tG, .eq F.lenTerm G.lenTerm, .lt tG G.lenTerm] [.lt tF F.lenTerm] :=
          .basicArith
            (fun ψ hψ => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
              rcases hψ with rfl | rfl | rfl | rfl <;> rfl)
            (fun ρ L h => by
              have h1 := of_decide_eq_true (h _ List.mem_cons_self)
              have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hl := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
        have hltIff : V0ExtProof Γ₀ [(SigmaB0Form.lt tF F.lenTerm).iff (.lt tG G.lenTerm)] :=
          v0Cut1 (.eq tF tG) htEq (v0Cut1 (.eq F.lenTerm G.lenTerm) (v0WeakL _ hLen)
            (v0IffR _ _ (v0W hlt1 (by v0mem) (by v0mem)) (v0W hlt2 (by v0mem) (by v0mem))))
        have hFbit := hBit tF
        have hGeq : V0ExtProof (.eq tF tG :: Γ₀)
            [(G.bitForm.substNum G.bitVar tF).iff (G.bitForm.substNum G.bitVar tG)] :=
          v0IffR _ _ (v0W (v0SubstEq G.bitVar tF tG G.bitForm) (by v0mem) (by v0mem))
            (v0Cut1 (.eq tG tF) (v0W (.ofV0 (.basicEqSymm tF tG)) (by v0mem) (by v0mem))
              (v0W (v0SubstEq G.bitVar tG tF G.bitForm) (by v0mem) (by v0mem)))
        have hIffBody : V0ExtProof (.lt tF F.lenTerm :: Γ₀)
            [(F.bitForm.substNum F.bitVar tF).iff (G.bitForm.substNum G.bitVar tG)] :=
          v0Cut1 (.eq tF tG) (v0WeakL _ htEq)
            (v0Cut1 ((F.bitForm.substNum F.bitVar tF).iff (G.bitForm.substNum G.bitVar tF))
              (v0WeakL (.eq tF tG) hFbit)
              (v0Cut1 ((G.bitForm.substNum G.bitVar tF).iff (G.bitForm.substNum G.bitVar tG))
                (v0W hGeq (by v0mem) (by v0mem))
                (v0W (v0IffTrans (F.bitForm.substNum F.bitVar tF)
                  (G.bitForm.substNum G.bitVar tF) (G.bitForm.substNum G.bitVar tG))
                  (by v0mem) (by v0mem))))
        have hFwdAnd1 : V0ExtProof (.and (.lt tF F.lenTerm) (F.bitForm.substNum F.bitVar tF) ::
            (SigmaB0Form.lt tF F.lenTerm).iff (.lt tG G.lenTerm) :: Γ₀) [.lt tG G.lenTerm] :=
          .andL₁ _ _ (v0W (buildV0ExtTT (v0EnvOf [.lt tF F.lenTerm, .lt tG G.lenTerm]) 2
            [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0mem) (by v0mem))
        have hFwdAnd2 : V0ExtProof (.and (.lt tF F.lenTerm) (F.bitForm.substNum F.bitVar tF) ::
            (SigmaB0Form.lt tF F.lenTerm).iff (.lt tG G.lenTerm) :: Γ₀) [G.bitForm.substNum G.bitVar tG] :=
          v0Cut1 (.lt tF F.lenTerm)
            (.andL₁ _ _ (v0W (.ax (.lt tF F.lenTerm)) (by v0mem) (by v0mem)))
            (v0SwapL _ _ (.andL₂ _ _
              (v0Cut1 ((F.bitForm.substNum F.bitVar tF).iff (G.bitForm.substNum G.bitVar tG))
                (v0W hIffBody (by v0mem) (by v0mem))
                (v0W (buildV0ExtTT
                    (v0EnvOf [F.bitForm.substNum F.bitVar tF, G.bitForm.substNum G.bitVar tG]) 2
                  [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0mem) (by v0mem)))))
        have hBwdAnd1 : V0ExtProof (.and (.lt tG G.lenTerm) (G.bitForm.substNum G.bitVar tG) ::
            (SigmaB0Form.lt tF F.lenTerm).iff (.lt tG G.lenTerm) :: Γ₀) [.lt tF F.lenTerm] :=
          .andL₁ _ _ (v0W (buildV0ExtTT (v0EnvOf [.lt tF F.lenTerm, .lt tG G.lenTerm]) 2
            [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0mem) (by v0mem))
        have hBwdAnd2 : V0ExtProof (.and (.lt tG G.lenTerm) (G.bitForm.substNum G.bitVar tG) ::
            (SigmaB0Form.lt tF F.lenTerm).iff (.lt tG G.lenTerm) :: Γ₀) [F.bitForm.substNum F.bitVar tF] :=
          v0Cut1 (.lt tF F.lenTerm) hBwdAnd1
            (v0SwapL _ _ (.andL₂ _ _
              (v0Cut1 ((F.bitForm.substNum F.bitVar tF).iff (G.bitForm.substNum G.bitVar tG))
                (v0W hIffBody (by v0mem) (by v0mem))
                (v0W (buildV0ExtTT
                    (v0EnvOf [F.bitForm.substNum F.bitVar tF, G.bitForm.substNum G.bitVar tG]) 2
                  [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0mem) (by v0mem)))))
        exact v0Cut1 ((SigmaB0Form.lt tF F.lenTerm).iff (.lt tG G.lenTerm)) hltIff
          (v0IffR _ _ (.andR _ _ hFwdAnd1 hFwdAnd2) (.andR _ _ hBwdAnd1 hBwdAnd2))
      · exact v0Cut1 _ (numTerm_substStrLen_eq Y F G hLen t)
          (v0W (v0MemIffEq _ _ Z) (by v0mem) (by v0mem))
  | d, Γ₀, _, _, .const b, _, _ =>
      v0IffR (.const b) (.const b)
        (v0W (.ax (.const b)) (by v0mem) (by v0mem))
        (v0W (.ax (.const b)) (by v0mem) (by v0mem))
  | d, Γ₀, hLen, hBit, .neg φ, hd, hbv =>
      v0Cut1 _ (v0Ext_substStrRaw_extCong Y F G d Γ₀ hLen hBit φ hd hbv)
        (v0W (buildV0ExtTT (v0EnvOf [φ.substStrRaw Y F, φ.substStrRaw Y G]) 2
          [.iff (.atom 0) (.atom 1)] [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl)
          (by v0mem) (by v0mem))
  | d, Γ₀, hLen, hBit, .and φ₁ φ₂, hd, hbv => by
      dsimp only [SigmaB0Form.qdepth] at hd
      exact v0Cut1 _ (v0Ext_substStrRaw_extCong Y F G d Γ₀ hLen hBit φ₁ (by omega) hbv.1)
        (v0Cut1 _ (v0WeakL _ (v0Ext_substStrRaw_extCong Y F G d Γ₀ hLen hBit φ₂ (by omega) hbv.2))
          (v0W (buildV0ExtTT
              (v0EnvOf [φ₁.substStrRaw Y F, φ₁.substStrRaw Y G,
                φ₂.substStrRaw Y F, φ₂.substStrRaw Y G]) 4
              [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3)]
              [.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3))] rfl)
            (by v0mem) (by v0mem)))
  | d, Γ₀, hLen, hBit, .or φ₁ φ₂, hd, hbv => by
      dsimp only [SigmaB0Form.qdepth] at hd
      exact v0Cut1 _ (v0Ext_substStrRaw_extCong Y F G d Γ₀ hLen hBit φ₁ (by omega) hbv.1)
        (v0Cut1 _ (v0WeakL _ (v0Ext_substStrRaw_extCong Y F G d Γ₀ hLen hBit φ₂ (by omega) hbv.2))
          (v0W (buildV0ExtTT
              (v0EnvOf [φ₁.substStrRaw Y F, φ₁.substStrRaw Y G,
                φ₂.substStrRaw Y F, φ₂.substStrRaw Y G]) 4
              [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3)]
              [.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3))] rfl)
            (by v0mem) (by v0mem)))
  | 0, _, _, _, .bAll _ _ _, hd, _ => by dsimp only [SigmaB0Form.qdepth] at hd; omega
  | 0, _, _, _, .bEx _ _ _, hd, _ => by dsimp only [SigmaB0Form.qdepth] at hd; omega
  | d + 1, Γ₀, hLen, hBit, .bAll x b body, hd, hbv => by
      dsimp only [SigmaB0Form.qdepth] at hd
      have hbd : body.qdepth ≤ d := by omega
      have hFx : F.maxVar < x := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hbv.1
      have hGx : G.maxVar < x := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hbv.1
      let bF := b.substStrLen Y F.lenTerm
      let bG := b.substStrLen Y G.lenTerm
      let bodyF := body.substStrRaw Y F
      let bodyG := body.substStrRaw Y G
      let z := max (sigmaB0ListMaxVar Γ₀) (max x (max bF.maxVar (max bG.maxVar
        (max bodyF.maxVar (max bodyG.maxVar (max F.maxVar G.maxVar)))))) + 1
      have hxz : x < z := by dsimp only [z]; omega
      have hFz : F.maxVar < z := by dsimp only [z]; omega
      have hGz : G.maxVar < z := by dsimp only [z]; omega
      let bodyZ := body.substNum x (.var z)
      have hqdZ : bodyZ.qdepth ≤ d := by
        dsimp only [bodyZ]; rw [SigmaB0Form.qdepth_substNum]; exact hbd
      have hbvZ : bodyZ.boundVarsGe (max F.maxVar G.maxVar + 1) := by
        dsimp only [bodyZ, SigmaB0Form.substNum]
        have hM_bv : (body.freshen id (max body.maxVar (NumTerm.var z).maxVar + 1)).1.boundVarsGe
            (max F.maxVar G.maxVar + 1) :=
          boundVarsGe_mono (by dsimp [NumTerm.maxVar, z]; omega) _
            (SigmaB0Form.freshen_boundVarsGe id body _)
        have hsub : ∀ a : SigmaB0Form, a.boundVarsGe (max F.maxVar G.maxVar + 1) →
            (a.substNumRaw x (.var z)).boundVarsGe (max F.maxVar G.maxVar + 1) := by
          intro a; induction a with
          | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => intros; trivial
          | neg _ ih => intro h; exact ih h
          | and _ _ ih1 ih2 | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
          | bAll _ _ _ ih | bEx _ _ _ ih =>
              intro h; refine ⟨h.1, ?_⟩; split_ifs; exact h.2; exact ih h.2
        exact hsub _ hM_bv
      let Γ' := .lt (.var z) bF :: Γ₀
      have hLen' : V0ExtProof Γ' [.eq F.lenTerm G.lenTerm] := v0WeakL _ hLen
      have hBit' : ∀ s : NumTerm,
          V0ExtProof (.lt s F.lenTerm :: Γ')
            [(F.bitForm.substNum F.bitVar s).iff (G.bitForm.substNum G.bitVar s)] :=
        fun s => v0W (hBit s) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) (by v0mem)
      have hIH_freshen := v0Ext_substStrRaw_extCong Y F G d Γ' hLen' hBit' bodyZ hqdZ hbvZ
      -- Bridge `bodyZ.substStrRaw Y F` ↔ `bodyZ.substStr Y F` and `bodyF.substNum x (.var z)`!
      have hb_eq : V0ExtProof Γ₀ [.eq bF bG] := numTerm_substStrLen_eq Y F G hLen b
      have hCF := s0_substStrRaw_substNum_iff Y F body
        (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_left F.maxVar G.maxVar)) _ hbv.2)
        x z hFx hFz hxz
      have hCG := s0_substStrRaw_substNum_iff Y G body
        (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_right F.maxVar G.maxVar)) _ hbv.2)
        x z hGx hGz hxz
      -- Note: `s0_substStrRaw_substNum_iff` already targets `.substStr`, matching `bodyZ.substStr Y F`.
      -- Relate `bodyZ.substStr Y F` to `bodyZ.substStrRaw Y F` via `sameArithShapeEnv_substStrRaw_freshen`:
      have hUF : V0ExtProof [bodyZ.substStr Y F] [bodyZ.substStrRaw Y F] ×
          V0ExtProof [bodyZ.substStrRaw Y F] [bodyZ.substStr Y F] :=
        v0ShapeEq _ _ (sameArithShapeEnv_symm'
          (sameArithShapeEnv_substStrRaw_freshen Y F bodyZ id _ NumTerm.var NumTerm.var
            (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_left F.maxVar G.maxVar)) _ hbvZ) (by omega)
            (fun _ _ _ _ => ⟨rfl, rfl⟩)
            (fun v hv => ⟨by dsimp [id]; exact Nat.lt_succ_of_le (Nat.le_trans hv (Nat.le_max_left _ _)),
              fun _ _ => rfl⟩)))
      have hUG : V0ExtProof [bodyZ.substStr Y G] [bodyZ.substStrRaw Y G] ×
          V0ExtProof [bodyZ.substStrRaw Y G] [bodyZ.substStr Y G] :=
        v0ShapeEq _ _ (sameArithShapeEnv_symm'
          (sameArithShapeEnv_substStrRaw_freshen Y G bodyZ id _ NumTerm.var NumTerm.var
            (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_right F.maxVar G.maxVar)) _ hbvZ) (by omega)
            (fun _ _ _ _ => ⟨rfl, rfl⟩)
            (fun v hv => ⟨by dsimp [id]; exact Nat.lt_succ_of_le (Nat.le_trans hv (Nat.le_max_left _ _)),
              fun _ _ => rfl⟩)))
      have hChainFwd : V0ExtProof (bodyF.substNum x (.var z) :: Γ') [bodyG.substNum x (.var z)] :=
        v0Cut1 (bodyZ.substStr Y F) (v0W hCF.1 (by v0mem) (by v0mem))
          (v0Cut1 (bodyZ.substStrRaw Y F) (v0W hUF.1 (by v0mem) (by v0mem))
            (v0Cut1 (bodyZ.substStrRaw Y G)
              (v0Cut1 _ (v0W hIH_freshen (by v0mem) (by v0mem))
                (v0W (buildV0ExtTT (v0EnvOf [bodyZ.substStrRaw Y F, bodyZ.substStrRaw Y G]) 2
                  [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0mem) (by v0mem)))
              (v0Cut1 (bodyZ.substStr Y G) (v0W hUG.2 (by v0mem) (by v0mem))
                (v0W hCG.2 (by v0mem) (by v0mem)))))
      have hChainBwd : V0ExtProof (bodyG.substNum x (.var z) :: Γ') [bodyF.substNum x (.var z)] :=
        v0Cut1 (bodyZ.substStr Y G) (v0W hCG.1 (by v0mem) (by v0mem))
          (v0Cut1 (bodyZ.substStrRaw Y G) (v0W hUG.1 (by v0mem) (by v0mem))
            (v0Cut1 (bodyZ.substStrRaw Y F)
              (v0Cut1 _ (v0W hIH_freshen (by v0mem) (by v0mem))
                (v0W (buildV0ExtTT (v0EnvOf [bodyZ.substStrRaw Y F, bodyZ.substStrRaw Y G]) 2
                  [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0mem) (by v0mem)))
              (v0Cut1 (bodyZ.substStr Y F) (v0W hUF.2 (by v0mem) (by v0mem))
                (v0W hCF.2 (by v0mem) (by v0mem)))))
      have hLtFG : V0ExtProof [.eq bF bG, .lt (.var z) bF] [.lt (.var z) bG] :=
        .basicArith (fun ψ hψ => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
          rcases hψ with rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have h1 := of_decide_eq_true (h _ List.mem_cons_self)
            have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
      have hLtGF : V0ExtProof [.eq bF bG, .lt (.var z) bG] [.lt (.var z) bF] :=
        .basicArith (fun ψ hψ => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
          rcases hψ with rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have h1 := of_decide_eq_true (h _ List.mem_cons_self)
            have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
      have hChainFwd' : V0ExtProof (bodyF.substNum x (.var z) :: .lt (.var z) bF :: Γ₀)
          [bodyG.substNum x (.var z)] := hChainFwd
      have hChainBwd' : V0ExtProof (bodyG.substNum x (.var z) :: .lt (.var z) bF :: Γ₀)
          [bodyF.substNum x (.var z)] := hChainBwd
      have hAllFwd : V0ExtProof (.lt (.var z) bF :: .bAll x bF bodyF :: .lt (.var z) bF :: .lt (.var z) bG :: Γ₀)
          [bodyG.substNum x (.var z)] :=
        .bAllL (Γ := .lt (.var z) bF :: .lt (.var z) bG :: Γ₀) (Δ := [bodyG.substNum x (.var z)]) x bF (.var z) bodyF
          (v0W hChainFwd' (by v0mem) (by v0mem))
      have hFwd : V0ExtProof (.bAll x bF bodyF :: Γ₀) [.bAll x bG bodyG] :=
        .bAllR x z bG bodyG
          ⟨by dsimp only [z]; omega, by dsimp only [z]; omega,
           fun γ hγ => by
             rcases List.mem_cons.mp hγ with rfl | hr
             · dsimp only [SigmaB0Form.maxVar, z]; omega
             · have := mem_maxVar_le_sigmaB0ListMaxVar hr; dsimp only [z]; omega,
           fun _ h => by cases h⟩
          (v0Cut1 (.lt (.var z) bF)
            (v0Cut1 (.eq bF bG) (v0WeakL _ (v0WeakL _ hb_eq)) (v0W hLtGF (by v0mem) (by v0mem)))
            (v0W hAllFwd (by v0mem) (by v0mem)))
      have hAllBwd : V0ExtProof (.lt (.var z) bG :: .lt (.var z) bF :: .bAll x bG bodyG :: Γ₀)
          [bodyF.substNum x (.var z)] :=
        v0W (.bAllL (Γ := .lt (.var z) bF :: Γ₀) (Δ := [bodyF.substNum x (.var z)]) x bG (.var z) bodyG
            (v0W hChainBwd' (by v0mem) (by v0mem)))
          (by v0mem) (by v0mem)
      have hBwd : V0ExtProof (.bAll x bG bodyG :: Γ₀) [.bAll x bF bodyF] :=
        .bAllR x z bF bodyF
          ⟨by dsimp only [z]; omega, by dsimp only [z]; omega,
           fun γ hγ => by
             rcases List.mem_cons.mp hγ with rfl | hr
             · dsimp only [SigmaB0Form.maxVar, z]; omega
             · have := mem_maxVar_le_sigmaB0ListMaxVar hr; dsimp only [z]; omega,
           fun _ h => by cases h⟩
          (v0Cut1 (.lt (.var z) bG)
            (v0Cut1 (.eq bF bG) (v0WeakL _ (v0WeakL _ hb_eq)) (v0W hLtFG (by v0mem) (by v0mem)))
            (v0W hAllBwd (by v0mem) (by v0mem)))
      exact v0IffR _ _ hFwd hBwd
  | d + 1, Γ₀, hLen, hBit, .bEx x b body, hd, hbv => by
      dsimp only [SigmaB0Form.qdepth] at hd
      have hbd : body.qdepth ≤ d := by omega
      have hFx : F.maxVar < x := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hbv.1
      have hGx : G.maxVar < x := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hbv.1
      let bF := b.substStrLen Y F.lenTerm
      let bG := b.substStrLen Y G.lenTerm
      let bodyF := body.substStrRaw Y F
      let bodyG := body.substStrRaw Y G
      let z := max (sigmaB0ListMaxVar Γ₀) (max x (max bF.maxVar (max bG.maxVar
        (max bodyF.maxVar (max bodyG.maxVar (max F.maxVar G.maxVar)))))) + 1
      have hxz : x < z := by dsimp only [z]; omega
      have hFz : F.maxVar < z := by dsimp only [z]; omega
      have hGz : G.maxVar < z := by dsimp only [z]; omega
      let bodyZ := body.substNum x (.var z)
      have hqdZ : bodyZ.qdepth ≤ d := by
        dsimp only [bodyZ]; rw [SigmaB0Form.qdepth_substNum]; exact hbd
      have hbvZ : bodyZ.boundVarsGe (max F.maxVar G.maxVar + 1) := by
        dsimp only [bodyZ, SigmaB0Form.substNum]
        have hM_bv : (body.freshen id (max body.maxVar (NumTerm.var z).maxVar + 1)).1.boundVarsGe
            (max F.maxVar G.maxVar + 1) :=
          boundVarsGe_mono (by dsimp [NumTerm.maxVar, z]; omega) _
            (SigmaB0Form.freshen_boundVarsGe id body _)
        have hsub : ∀ a : SigmaB0Form, a.boundVarsGe (max F.maxVar G.maxVar + 1) →
            (a.substNumRaw x (.var z)).boundVarsGe (max F.maxVar G.maxVar + 1) := by
          intro a; induction a with
          | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => intros; trivial
          | neg _ ih => intro h; exact ih h
          | and _ _ ih1 ih2 | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
          | bAll _ _ _ ih | bEx _ _ _ ih =>
              intro h; refine ⟨h.1, ?_⟩; split_ifs; exact h.2; exact ih h.2
        exact hsub _ hM_bv
      let Γ' := .lt (.var z) bF :: Γ₀
      have hLen' : V0ExtProof Γ' [.eq F.lenTerm G.lenTerm] := v0WeakL _ hLen
      have hBit' : ∀ s : NumTerm,
          V0ExtProof (.lt s F.lenTerm :: Γ')
            [(F.bitForm.substNum F.bitVar s).iff (G.bitForm.substNum G.bitVar s)] :=
        fun s => v0W (hBit s) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) (by v0mem)
      have hIH_freshen := v0Ext_substStrRaw_extCong Y F G d Γ' hLen' hBit' bodyZ hqdZ hbvZ
      have hb_eq : V0ExtProof Γ₀ [.eq bF bG] := numTerm_substStrLen_eq Y F G hLen b
      have hCF := s0_substStrRaw_substNum_iff Y F body
        (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_left F.maxVar G.maxVar)) _ hbv.2)
        x z hFx hFz hxz
      have hCG := s0_substStrRaw_substNum_iff Y G body
        (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_right F.maxVar G.maxVar)) _ hbv.2)
        x z hGx hGz hxz
      have hUF : V0ExtProof [bodyZ.substStr Y F] [bodyZ.substStrRaw Y F] ×
          V0ExtProof [bodyZ.substStrRaw Y F] [bodyZ.substStr Y F] :=
        v0ShapeEq _ _ (sameArithShapeEnv_symm'
          (sameArithShapeEnv_substStrRaw_freshen Y F bodyZ id _ NumTerm.var NumTerm.var
            (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_left F.maxVar G.maxVar)) _ hbvZ) (by omega)
            (fun _ _ _ _ => ⟨rfl, rfl⟩)
            (fun v hv => ⟨by dsimp [id]; exact Nat.lt_succ_of_le (Nat.le_trans hv (Nat.le_max_left _ _)),
              fun _ _ => rfl⟩)))
      have hUG : V0ExtProof [bodyZ.substStr Y G] [bodyZ.substStrRaw Y G] ×
          V0ExtProof [bodyZ.substStrRaw Y G] [bodyZ.substStr Y G] :=
        v0ShapeEq _ _ (sameArithShapeEnv_symm'
          (sameArithShapeEnv_substStrRaw_freshen Y G bodyZ id _ NumTerm.var NumTerm.var
            (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_right F.maxVar G.maxVar)) _ hbvZ) (by omega)
            (fun _ _ _ _ => ⟨rfl, rfl⟩)
            (fun v hv => ⟨by dsimp [id]; exact Nat.lt_succ_of_le (Nat.le_trans hv (Nat.le_max_left _ _)),
              fun _ _ => rfl⟩)))
      have hChainFwd : V0ExtProof (bodyF.substNum x (.var z) :: Γ') [bodyG.substNum x (.var z)] :=
        v0Cut1 (bodyZ.substStr Y F) (v0W hCF.1 (by v0mem) (by v0mem))
          (v0Cut1 (bodyZ.substStrRaw Y F) (v0W hUF.1 (by v0mem) (by v0mem))
            (v0Cut1 (bodyZ.substStrRaw Y G)
              (v0Cut1 _ (v0W hIH_freshen (by v0mem) (by v0mem))
                (v0W (buildV0ExtTT (v0EnvOf [bodyZ.substStrRaw Y F, bodyZ.substStrRaw Y G]) 2
                  [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0mem) (by v0mem)))
              (v0Cut1 (bodyZ.substStr Y G) (v0W hUG.2 (by v0mem) (by v0mem))
                (v0W hCG.2 (by v0mem) (by v0mem)))))
      have hChainBwd : V0ExtProof (bodyG.substNum x (.var z) :: Γ') [bodyF.substNum x (.var z)] :=
        v0Cut1 (bodyZ.substStr Y G) (v0W hCG.1 (by v0mem) (by v0mem))
          (v0Cut1 (bodyZ.substStrRaw Y G) (v0W hUG.1 (by v0mem) (by v0mem))
            (v0Cut1 (bodyZ.substStrRaw Y F)
              (v0Cut1 _ (v0W hIH_freshen (by v0mem) (by v0mem))
                (v0W (buildV0ExtTT (v0EnvOf [bodyZ.substStrRaw Y F, bodyZ.substStrRaw Y G]) 2
                  [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0mem) (by v0mem)))
              (v0Cut1 (bodyZ.substStr Y F) (v0W hUF.2 (by v0mem) (by v0mem))
                (v0W hCF.2 (by v0mem) (by v0mem)))))
      have hLtFG : V0ExtProof [.eq bF bG, .lt (.var z) bF] [.lt (.var z) bG] :=
        .basicArith (fun ψ hψ => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
          rcases hψ with rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have h1 := of_decide_eq_true (h _ List.mem_cons_self)
            have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
      have hLtGF : V0ExtProof [.eq bF bG, .lt (.var z) bG] [.lt (.var z) bF] :=
        .basicArith (fun ψ hψ => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hψ
          rcases hψ with rfl | rfl | rfl <;> rfl)
          (fun ρ L h => by
            have h1 := of_decide_eq_true (h _ List.mem_cons_self)
            have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
            exact ⟨_, List.mem_cons_self, decide_eq_true (by omega)⟩)
      have hChainFwd' : V0ExtProof (bodyF.substNum x (.var z) :: .lt (.var z) bF :: Γ₀)
          [bodyG.substNum x (.var z)] := hChainFwd
      have hChainBwd' : V0ExtProof (bodyG.substNum x (.var z) :: .lt (.var z) bF :: Γ₀)
          [bodyF.substNum x (.var z)] := hChainBwd
      have hExFwd : V0ExtProof (.lt (.var z) bG :: .lt (.var z) bF :: bodyF.substNum x (.var z) :: Γ₀)
          [.bEx x bG bodyG] :=
        .bExR (Γ := .lt (.var z) bF :: bodyF.substNum x (.var z) :: Γ₀) (Δ := []) x bG (.var z) bodyG
          (v0SwapL _ _ hChainFwd')
      have hFwd : V0ExtProof (.bEx x bF bodyF :: Γ₀) [.bEx x bG bodyG] :=
        .bExL x z bF bodyF
          ⟨by dsimp only [z]; omega, by dsimp only [z]; omega,
           fun γ hγ => by
             have := mem_maxVar_le_sigmaB0ListMaxVar hγ; dsimp only [z]; omega,
           fun δ hδ => by
             rcases List.mem_singleton.mp hδ with rfl
             dsimp only [SigmaB0Form.maxVar, z]; omega⟩
          (v0Cut1 (.lt (.var z) bG)
            (v0Cut1 (.eq bF bG) (v0WeakL _ (v0WeakL _ hb_eq)) (v0W hLtFG (by v0mem) (by v0mem)))
            hExFwd)
      have hExBwd : V0ExtProof (.lt (.var z) bF :: .lt (.var z) bG :: bodyG.substNum x (.var z) :: Γ₀)
          [.bEx x bF bodyF] :=
        v0W (.bExR (Γ := .lt (.var z) bF :: .lt (.var z) bG :: bodyG.substNum x (.var z) :: Γ₀) (Δ := [])
            x bF (.var z) bodyF (v0W hChainBwd' (by v0mem) (by v0mem))) (by v0mem) (by v0mem)
      have hBwd : V0ExtProof (.bEx x bG bodyG :: Γ₀) [.bEx x bF bodyF] :=
        .bExL x z bG bodyG
          ⟨by dsimp only [z]; omega, by dsimp only [z]; omega,
           fun γ hγ => by
             have := mem_maxVar_le_sigmaB0ListMaxVar hγ; dsimp only [z]; omega,
           fun δ hδ => by
             rcases List.mem_singleton.mp hδ with rfl
             dsimp only [SigmaB0Form.maxVar, z]; omega⟩
          (v0Cut1 (.lt (.var z) bF)
            (v0Cut1 (.eq bF bG) (v0WeakL _ (v0WeakL _ hb_eq)) (v0W hLtGF (by v0mem) (by v0mem)))
            hExBwd)
      exact v0IffR _ _ hFwd hBwd

/-- **Syntactic `V0ExtProof` Extensionality Congruence for `SigmaB0Form.substStr`:**
if `F` and `G` provably agree in length and bitwise on `[0, |F|)` over `Γ₀`, then
`Γ₀ ⊢ φ[F/Y] ↔ φ[G/Y]`. -/
def v0Ext_substStr_extCong (Y : Nat) (F G : SigmaB0StrDef) (Γ₀ : List SigmaB0Form)
    (hLen : V0ExtProof Γ₀ [.eq F.lenTerm G.lenTerm])
    (hBit : ∀ s : NumTerm,
      V0ExtProof (.lt s F.lenTerm :: Γ₀)
        [(F.bitForm.substNum F.bitVar s).iff (G.bitForm.substNum G.bitVar s)])
    (φ : SigmaB0Form) :
    V0ExtProof Γ₀ [(φ.substStr Y F).iff (φ.substStr Y G)] := by
  let next := max φ.maxVar (max F.maxVar G.maxVar) + 1
  let ψ := (φ.freshen id next).1
  have hbv : ψ.boundVarsGe (max F.maxVar G.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ next)
  have hF : V0ExtProof [φ.substStr Y F] [ψ.substStrRaw Y F] ×
      V0ExtProof [ψ.substStrRaw Y F] [φ.substStr Y F] :=
    v0ShapeEq _ _
      (sameArithShapeEnv_substStrRaw_freshen2 Y F φ id id _ next NumTerm.var NumTerm.var
        (by omega) (by dsimp only [next]; omega)
        (fun _ _ _ _ => ⟨rfl, rfl⟩)
        (fun v hv => ⟨by dsimp only [id]; omega, by dsimp only [id, next]; omega, fun _ _ => rfl⟩))
  have hG : V0ExtProof [φ.substStr Y G] [ψ.substStrRaw Y G] ×
      V0ExtProof [ψ.substStrRaw Y G] [φ.substStr Y G] :=
    v0ShapeEq _ _
      (sameArithShapeEnv_substStrRaw_freshen2 Y G φ id id _ next NumTerm.var NumTerm.var
        (by omega) (by dsimp only [next]; omega)
        (fun _ _ _ _ => ⟨rfl, rfl⟩)
        (fun v hv => ⟨by dsimp only [id]; omega, by dsimp only [id, next]; omega, fun _ _ => rfl⟩))
  have hMid := v0Ext_substStrRaw_extCong Y F G ψ.qdepth Γ₀ hLen hBit ψ (Nat.le_refl _) hbv
  exact v0IffR _ _
    (v0Cut1 (ψ.substStrRaw Y F) (v0W hF.1 (by v0mem) (by v0mem))
      (v0Cut1 (ψ.substStrRaw Y G)
        (v0Cut1 _ (v0W hMid (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT (v0EnvOf [ψ.substStrRaw Y F, ψ.substStrRaw Y G]) 2
            [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0mem) (by v0mem)))
        (v0W hG.2 (by v0mem) (by v0mem))))
    (v0Cut1 (ψ.substStrRaw Y G) (v0W hG.1 (by v0mem) (by v0mem))
      (v0Cut1 (ψ.substStrRaw Y F)
        (v0Cut1 _ (v0W hMid (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT (v0EnvOf [ψ.substStrRaw Y F, ψ.substStrRaw Y G]) 2
            [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0mem) (by v0mem)))
        (v0W hF.2 (by v0mem) (by v0mem))))

end PNP.SecondOrderPHHierarchy
