/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.JancarSima21SimpleDPDACore
import PNP.JancarSima21RamseyPumpingBridge
import PNP.Ogden68OgdensLemmaCore
import PNP.GJLZ24HDPDAAndExpressivenessCore
import PNP.BinaryDCFLSeparationAndLLHierarchyTheorem

/-!
# Simple Deterministic Context-Free Languages Characterization (`MFCS '21`, Theorem 1–Prop 4)

Formalizes the complete Jančar–Šíma (MFCS 2021) taxonomy over `DCFL` and `DCFL_S`:

1. **Bidirectional `DCFL` Equivalence:** `gjlz24_isDCFL_iff_atlasDCFL` equating `GJLZ24.IsDCFL`
   with `BinaryDCFL.IsDeterministicContextFree`.
2. **`Proposition 4.2`:** Online `MultiPushPDA` simulation showing `DCFL_S ⊆ DCFL`, together with
   `L_R ∉ DCFL_S` via exact quadratic `(N + 1)(N + 2)/2` prefix-class counting (`HashPrefixClass`).
3. **`Proposition 4.4`:** Non-closure of `DCFL_S` under concatenation (`(L_#)^2 ∉ DCFL_S`), and
   non-closure of both `DCFL` and `DCFL_S` under intersection and union via
   `L_1 ∩ L_2 = { 0^n 1^n 0^n | n ≥ 1 } ∉ CFL` (via Ogden's lemma).
4. **Master Characterization & Atlas Bundles:** `DCFL_S ↔ (· ≤_tt^A L_#)`, `Corollary 3` for both
   `GJLZ24.IsDCFL` and `BinaryDCFL.IsDeterministicContextFree`, strict `REG ⊊ DCFL_S ⊊ DCFL`,
   concrete `3`-state/`4`-state witnesses, negative controls, and `JancarSima21ScopeRecord`.
-/

namespace PNP.JancarSima21

open PNP.GJLZ24
open PNP.Moore56SequentialMachineCore

/-!
## 1. `GJLZ24.IsDCFL ↔ BinaryDCFL.IsDeterministicContextFree` Equivalence Bridge
-/

section DCFLBridge

-- Compiles a totalized `JSDPDA` with bottom invariant into a `BinaryDCFL.PDA` over `α ⊕ Unit`
-- accepting `{ endMarkerEncode w | w ∈ M.lang }` by empty stack.
private noncomputable def jsdpdaToBinaryPDA {Q α Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : JSDPDA Q α Γ) : BinaryDCFL.PDA (α ⊕ Unit) ((Q × Bool) ⊕ Unit) Γ where
  start := Sum.inl (M.start, propBool (M.accept M.start))
  startStack := M.initSym
  step
    | Sum.inl (q, b), none, X =>
        match M.stepEps q X with
        | none => ∅
        | some q' => {(Sum.inl (q', b || propBool (M.accept q')), [])}
    | Sum.inl (q, _), some (Sum.inl a), X =>
        match M.stepEps q X with
        | some _ => ∅
        | none =>
            match M.stepRead q X a with
            | none => ∅
            | some (q', γ) => {(Sum.inl (q', propBool (M.accept q')), γ)}
    | Sum.inl (q, b), some (Sum.inr ()), X =>
        match M.stepEps q X, b with
        | none, true => {(Sum.inr (), [])}
        | _, _ => ∅
    | Sum.inr (), none, _ => {(Sum.inr (), [])}
    | Sum.inr (), some _, _ => ∅

private theorem jsdpdaToBinaryPDA_isDeterministic {Q α Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : JSDPDA Q α Γ) : (jsdpdaToBinaryPDA M).IsDeterministic := by
  refine ⟨?_, ?_, ?_⟩
  · intro st X
    rcases st with ⟨q, b⟩ | ⟨⟩
    · simp only [jsdpdaToBinaryPDA]; cases M.stepEps q X <;> simp
    · simp [jsdpdaToBinaryPDA]
  · intro st a X
    rcases st with ⟨q, b⟩ | ⟨⟩
    · rcases a with a | ⟨⟩
      · simp only [jsdpdaToBinaryPDA]; cases M.stepEps q X <;> [cases M.stepRead q X a <;> simp; simp]
      · simp only [jsdpdaToBinaryPDA]; cases M.stepEps q X <;> [cases b <;> simp; simp]
    · simp [jsdpdaToBinaryPDA]
  · intro st X hne a
    rcases st with ⟨q, b⟩ | ⟨⟩
    · simp only [jsdpdaToBinaryPDA] at hne ⊢
      cases he : M.stepEps q X with
      | none => simp [he] at hne
      | some q' => cases a <;> simp [he]
    · simp [jsdpdaToBinaryPDA]

private theorem jsdpdaToBinaryPDA_epsClose_derives {Q α Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : JSDPDA Q α Γ) (hbot : M.BotInvariant M.initSym) :
    ∀ (αs : List Γ) (q : Q) (b : Bool) (z : List (α ⊕ Unit)),
      (M.accept q → b = true) →
      BinaryDCFL.PDADerives (jsdpdaToBinaryPDA M)
        { state := Sum.inl (q, b), input := z, stack := αs ++ [M.initSym] }
        { state := Sum.inl ((M.epsClose q (αs ++ [M.initSym])).1,
            (b || propBool (M.canEpsAccept q (αs ++ [M.initSym])))),
          input := z, stack := (M.epsClose q (αs ++ [M.initSym])).2 } := by
  intro αs
  induction αs with
  | nil =>
      intro q b z hb
      have heps : M.epsClose q ([] ++ [M.initSym]) = (q, [M.initSym]) := by
        simp [JSDPDA.epsClose, hbot.1 q]
      have hcan : M.canEpsAccept q ([] ++ [M.initSym]) ↔ M.accept q := by
        simp [JSDPDA.canEpsAccept, hbot.1 q]
      have hb_eq : (b || propBool (M.canEpsAccept q ([] ++ [M.initSym]))) = b := by
        cases hb0 : b with
        | true => simp
        | false =>
            simp only [Bool.false_or]
            by_contra htrue
            have hne : propBool (M.canEpsAccept q ([] ++ [M.initSym])) = true := by
              cases hpb : propBool (M.canEpsAccept q ([] ++ [M.initSym])) <;> simp_all
            have ha := hcan.mp ((propBool_eq_true _).mp hne)
            have := hb ha; rw [hb0] at this; cases this
      rw [heps, hb_eq]
      exact Relation.ReflTransGen.refl
  | cons X αs ih =>
      intro q b z hb
      cases he : M.stepEps q X with
      | none =>
          have heps : M.epsClose q ((X :: αs) ++ [M.initSym]) = (q, (X :: αs) ++ [M.initSym]) := by
            simp [JSDPDA.epsClose, he]
          have hcan : M.canEpsAccept q ((X :: αs) ++ [M.initSym]) ↔ M.accept q := by
            simp [JSDPDA.canEpsAccept, he]
          have hb_eq : (b || propBool (M.canEpsAccept q ((X :: αs) ++ [M.initSym]))) = b := by
            cases hb0 : b with
            | true => simp
            | false =>
                simp only [Bool.false_or]
                by_contra htrue
                have hne : propBool (M.canEpsAccept q ((X :: αs) ++ [M.initSym])) = true := by
                  cases hpb : propBool (M.canEpsAccept q ((X :: αs) ++ [M.initSym])) <;> simp_all
                have := hb (hcan.mp ((propBool_eq_true _).mp hne)); rw [hb0] at this; cases this
          rw [heps, hb_eq]
      | some q' =>
          have hstep : BinaryDCFL.PDAStep (jsdpdaToBinaryPDA M)
              { state := Sum.inl (q, b), input := z, stack := X :: (αs ++ [M.initSym]) }
              { state := Sum.inl (q', b || propBool (M.accept q')), input := z,
                stack := [] ++ (αs ++ [M.initSym]) } :=
            BinaryDCFL.PDAStep.epsilon (by simp [jsdpdaToBinaryPDA, he])
          have heps : M.epsClose q ((X :: αs) ++ [M.initSym]) = M.epsClose q' (αs ++ [M.initSym]) := by
            simp [JSDPDA.epsClose, he]
          have ih' := ih q' (b || propBool (M.accept q')) z (fun ha' => by
            have hpb : propBool (M.accept q') = true := (propBool_eq_true _).mpr ha'
            simp [hpb])
          have hor : ((b || propBool (M.accept q')) || propBool (M.canEpsAccept q' (αs ++ [M.initSym]))) =
              (b || propBool (M.canEpsAccept q ((X :: αs) ++ [M.initSym]))) := by
            cases hb0 : b with
            | true => simp
            | false =>
                simp only [Bool.false_or]
                rw [Bool.eq_iff_iff, Bool.or_eq_true, propBool_eq_true, propBool_eq_true, propBool_eq_true]
                have hna : ¬ M.accept q := fun ha => by have := hb ha; rw [hb0] at this; cases this
                constructor
                · rintro (ha' | hcan')
                  · simp [JSDPDA.canEpsAccept, he, hna]; cases αs <;> simp [JSDPDA.canEpsAccept, ha']
                  · simp [JSDPDA.canEpsAccept, he, hcan']
                · intro hcan
                  simp [JSDPDA.canEpsAccept, he, hna] at hcan
                  exact Or.inr hcan
          rw [heps, ← hor]
          exact Relation.ReflTransGen.head hstep ih'

private theorem jsdpdaToBinaryPDA_drain {Q α Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : JSDPDA Q α Γ) (stk : List Γ) :
    BinaryDCFL.PDADerives (jsdpdaToBinaryPDA M)
      { state := Sum.inr (), input := [], stack := stk }
      { state := Sum.inr (), input := [], stack := [] } := by
  induction stk with
  | nil => exact Relation.ReflTransGen.refl
  | cons X tail ih =>
      have hstep : BinaryDCFL.PDAStep (jsdpdaToBinaryPDA M)
          { state := Sum.inr (), input := [], stack := X :: tail }
          { state := Sum.inr (), input := [], stack := [] ++ tail } :=
        BinaryDCFL.PDAStep.epsilon (by simp [jsdpdaToBinaryPDA])
      exact Relation.ReflTransGen.head hstep ih

private theorem jsdpdaToBinaryPDA_accepts_iff {Q α Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : JSDPDA Q α Γ) (hbot : M.BotInvariant M.initSym) :
    (jsdpdaToBinaryPDA M).accepts = (fun w => BinaryDCFL.endMarkerEncode w) '' M.lang := by
  have hfwd : ∀ (w : List α) (q : Q) (αs : List Γ) (b : Bool),
      (M.accept q → b = true) →
      (if w = [] then (b = true ∨ [] ∈ M.langFrom (q, αs ++ [M.initSym]))
       else w ∈ M.langFrom (q, αs ++ [M.initSym])) →
      ∃ qf, BinaryDCFL.PDADerives (jsdpdaToBinaryPDA M)
        { state := Sum.inl (q, b), input := BinaryDCFL.endMarkerEncode w, stack := αs ++ [M.initSym] }
        { state := qf, input := [], stack := [] } := by
    intro w
    induction w with
    | nil =>
        intro q αs b hb hmem
        simp only [ite_true] at hmem
        rcases M.epsClose_bot_preserved hbot (p := q) (α := αs) with ⟨r, α', heps⟩
        have hder := jsdpdaToBinaryPDA_epsClose_derives M hbot αs q b [Sum.inr ()] hb
        rw [heps] at hder
        have hb_end : (b || propBool (M.canEpsAccept q (αs ++ [M.initSym]))) = true := by
          rcases hmem with rfl | hnil
          · simp
          · rw [M.nil_mem_langFrom_iff] at hnil
            have hpb : propBool (M.canEpsAccept q (αs ++ [M.initSym])) = true := (propBool_eq_true _).mpr hnil
            simp [hpb]
        rw [hb_end] at hder
        cases α' with
        | nil =>
            have hstep : BinaryDCFL.PDAStep (jsdpdaToBinaryPDA M)
                { state := Sum.inl (r, true), input := [Sum.inr ()], stack := [M.initSym] }
                { state := Sum.inr (), input := [], stack := [] ++ [] } :=
              BinaryDCFL.PDAStep.consume (by simp [jsdpdaToBinaryPDA, hbot.1 r])
            exact ⟨Sum.inr (), Relation.ReflTransGen.trans hder (Relation.ReflTransGen.single hstep)⟩
        | cons X tail =>
            have hst : M.stepEps r X = none := by
              have hs := M.epsClose_isStable q (αs ++ [M.initSym])
              rw [heps] at hs
              exact hs
            have hstep : BinaryDCFL.PDAStep (jsdpdaToBinaryPDA M)
                { state := Sum.inl (r, true), input := [Sum.inr ()],
                  stack := X :: (tail ++ [M.initSym]) }
                { state := Sum.inr (), input := [], stack := [] ++ (tail ++ [M.initSym]) } :=
              BinaryDCFL.PDAStep.consume (by simp [jsdpdaToBinaryPDA, hst])
            exact ⟨Sum.inr (), Relation.ReflTransGen.trans hder
              (Relation.ReflTransGen.head hstep (jsdpdaToBinaryPDA_drain M _))⟩
    | cons a u ih =>
        intro q αs b hb hmem
        simp only [List.cons_ne_nil, ite_false] at hmem
        rcases hmem with ⟨c', hr, hc'_acc⟩
        rcases M.jsRun_cons_split hr with ⟨r, X, stk, q', γ, heps, hread, _⟩
        rcases M.epsClose_bot_preserved hbot (p := q) (α := αs) with ⟨r₀, α', heps₀⟩
        rw [heps₀] at heps
        have hder := jsdpdaToBinaryPDA_epsClose_derives M hbot αs q b
          (BinaryDCFL.endMarkerEncode (a :: u)) hb
        rw [heps₀] at hder
        cases α' with
        | nil =>
            simp only [List.nil_append, Prod.mk.injEq, List.cons.injEq] at heps
            rcases heps with ⟨rfl, rfl, rfl⟩
            rcases hbot.2 r₀ a q' γ hread with ⟨γ', rfl⟩
            have hstep : BinaryDCFL.PDAStep (jsdpdaToBinaryPDA M)
                { state := Sum.inl (r₀, b || propBool (M.canEpsAccept q (αs ++ [M.initSym]))),
                  input := Sum.inl a :: BinaryDCFL.endMarkerEncode u,
                  stack := M.initSym :: [] }
                { state := Sum.inl (q', propBool (M.accept q')),
                  input := BinaryDCFL.endMarkerEncode u,
                  stack := (γ' ++ [M.initSym]) ++ [] } :=
              BinaryDCFL.PDAStep.consume (by
                simp only [jsdpdaToBinaryPDA, hbot.1 r₀, hread, Finset.mem_singleton])
            have hu : u ∈ M.langFrom (q', γ' ++ [M.initSym]) := by
              simpa using (M.cons_mem_langFrom_of_eq heps₀ hread (w := u)).mp ⟨c', hr, hc'_acc⟩
            have ih' := ih q' γ' (propBool (M.accept q')) (fun ha' => (propBool_eq_true _).mpr ha')
              (by cases u <;> simp [hu])
            rcases ih' with ⟨qf, hder2⟩
            exact ⟨qf, Relation.ReflTransGen.trans hder
              (Relation.ReflTransGen.head hstep (by simpa using hder2))⟩
        | cons Y tail =>
            simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at heps
            rcases heps with ⟨rfl, rfl, rfl⟩
            have hst : M.stepEps r₀ Y = none := by
              have hs := M.epsClose_isStable q (αs ++ [M.initSym])
              rw [heps₀] at hs
              exact hs
            have hstep : BinaryDCFL.PDAStep (jsdpdaToBinaryPDA M)
                { state := Sum.inl (r₀, b || propBool (M.canEpsAccept q (αs ++ [M.initSym]))),
                  input := Sum.inl a :: BinaryDCFL.endMarkerEncode u,
                  stack := Y :: (tail ++ [M.initSym]) }
                { state := Sum.inl (q', propBool (M.accept q')),
                  input := BinaryDCFL.endMarkerEncode u,
                  stack := γ ++ (tail ++ [M.initSym]) } :=
              BinaryDCFL.PDAStep.consume (by
                simp only [jsdpdaToBinaryPDA, hst, hread, Finset.mem_singleton])
            have hu : u ∈ M.langFrom (q', (γ ++ tail) ++ [M.initSym]) := by
              have hcons := (M.cons_mem_langFrom_of_eq heps₀ hread (w := u)).mp ⟨c', hr, hc'_acc⟩
              simpa [List.append_assoc] using hcons
            have hu' : u ∈ M.langFrom (q', γ ++ (tail ++ [M.initSym])) := by
              simpa [List.append_assoc] using hu
            have ih' := ih q' (γ ++ tail) (propBool (M.accept q'))
              (fun ha' => (propBool_eq_true _).mpr ha') (by cases u <;> simp [hu'])
            rcases ih' with ⟨qf, hder2⟩
            exact ⟨qf, Relation.ReflTransGen.trans hder
              (Relation.ReflTransGen.head hstep (by simpa [List.append_assoc] using hder2))⟩
  have hbwd : ∀ c₁ c₂, BinaryDCFL.PDADerives (jsdpdaToBinaryPDA M) c₁ c₂ →
      c₂.input = [] → c₂.stack = [] →
      (c₁.state = Sum.inr () → c₁.input = []) ∧
      (∀ q b αs, c₁.state = Sum.inl (q, b) → c₁.stack = αs ++ [M.initSym] →
        ∃ w : List α, c₁.input = BinaryDCFL.endMarkerEncode w ∧
          (if w = [] then (b = true ∨ [] ∈ M.langFrom (q, αs ++ [M.initSym]))
           else w ∈ M.langFrom (q, αs ++ [M.initSym]))) := by
    intro c₁ c₂ hder hin hstk
    induction hder using Relation.ReflTransGen.head_induction_on with
    | refl =>
        refine ⟨fun _ => hin, fun q b αs _ hstack => ?_⟩
        rw [hstk] at hstack
        exact absurd hstack.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | @head a₁ a₂ hstep _ ih =>
        rcases ih with ⟨ihr, ihl⟩
        cases hstep with
        | @epsilon st st' inp X s pushed hmem =>
            rcases st with ⟨q, b⟩ | ⟨⟩
            · simp only [jsdpdaToBinaryPDA] at hmem
              cases he : M.stepEps q X with
              | none => simp [he] at hmem
              | some q' =>
                  simp only [he, Finset.mem_singleton, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩
                  refine ⟨by simp, fun q₀ b₀ α₀ hst₀ hstack₀ => ?_⟩
                  simp only [Sum.inl.injEq, Prod.mk.injEq] at hst₀
                  rcases hst₀ with ⟨rfl, rfl⟩
                  cases α₀ with
                  | nil =>
                      simp only [List.nil_append, List.cons.injEq] at hstack₀
                      rcases hstack₀ with ⟨rfl, _⟩
                      rw [hbot.1 q] at he; cases he
                  | cons Y α' =>
                      simp only [List.cons_append, List.cons.injEq] at hstack₀
                      rcases hstack₀ with ⟨rfl, rfl⟩
                      rcases ihl q' (b || propBool (M.accept q')) α' rfl rfl with ⟨w, rfl, hacc⟩
                      refine ⟨w, rfl, ?_⟩
                      cases w with
                      | nil =>
                          simp only [ite_true] at hacc ⊢
                          rcases hacc with hb' | hnil'
                          · rcases Bool.or_eq_true _ _ |>.mp hb' with rfl | ha'
                            · exact Or.inl rfl
                            · right; exact ⟨(q', α' ++ [M.initSym]), JSDPDA.JSRun.eps he (JSDPDA.JSRun.refl _),
                                (propBool_eq_true _).mp ha'⟩
                          · rcases hnil' with ⟨c', hr', ha'⟩
                            exact Or.inr ⟨c', JSDPDA.JSRun.eps he hr', ha'⟩
                      | cons c u =>
                          simp only [List.cons_ne_nil, ite_false] at hacc ⊢
                          rcases hacc with ⟨c', hr', ha'⟩
                          exact ⟨c', JSDPDA.JSRun.eps he hr', ha'⟩
            · simp only [jsdpdaToBinaryPDA, Finset.mem_singleton, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨fun _ => ihr rfl, fun q b αs hst => by cases hst⟩
        | @consume st st' ch inp X s pushed hmem =>
            rcases st with ⟨q, b⟩ | ⟨⟩
            · rcases ch with a | ⟨⟩
              · simp only [jsdpdaToBinaryPDA] at hmem
                cases he : M.stepEps q X with
                | some _ => simp [he] at hmem
                | none =>
                    cases hr : M.stepRead q X a with
                    | none => simp [he, hr] at hmem
                    | some p =>
                        rcases p with ⟨q', γ⟩
                        simp only [he, hr, Finset.mem_singleton, Prod.mk.injEq] at hmem
                        rcases hmem with ⟨rfl, rfl⟩
                        refine ⟨by simp, fun q₀ b₀ α₀ hst₀ hstack₀ => ?_⟩
                        simp only [Sum.inl.injEq, Prod.mk.injEq] at hst₀
                        rcases hst₀ with ⟨rfl, rfl⟩
                        cases α₀ with
                        | nil =>
                            simp only [List.nil_append, List.cons.injEq] at hstack₀
                            rcases hstack₀ with ⟨rfl, rfl⟩
                            rcases hbot.2 q a q' pushed hr with ⟨γ', rfl⟩
                            rcases ihl q' (propBool (M.accept q')) γ' rfl (by simp) with ⟨u, hinp, hacc⟩
                            dsimp only at hinp hacc
                            refine ⟨a :: u, by rw [hinp]; rfl, ?_⟩
                            simp only [List.cons_ne_nil, ite_false]
                            have hu : u ∈ M.langFrom (q', γ' ++ [M.initSym]) := by
                              cases u with
                              | nil =>
                                  simp only [ite_true] at hacc
                                  rcases hacc with hb' | hnil'
                                  · exact ⟨(q', γ' ++ [M.initSym]), JSDPDA.JSRun.refl _, (propBool_eq_true _).mp hb'⟩
                                  · exact hnil'
                              | cons c u' => simpa using hacc
                            rcases hu with ⟨c', hr', ha'⟩
                            exact ⟨c', JSDPDA.JSRun.read hr (by simpa using hr'), ha'⟩
                        | cons Y α' =>
                            simp only [List.cons_append, List.cons.injEq] at hstack₀
                            rcases hstack₀ with ⟨rfl, rfl⟩
                            rcases ihl q' (propBool (M.accept q')) (pushed ++ α') rfl
                              (by simp [List.append_assoc]) with ⟨u, hinp, hacc⟩
                            dsimp only at hinp hacc
                            refine ⟨a :: u, by rw [hinp]; rfl, ?_⟩
                            simp only [List.cons_ne_nil, ite_false]
                            have hu : u ∈ M.langFrom (q', pushed ++ (α' ++ [M.initSym])) := by
                              cases u with
                              | nil =>
                                  simp only [ite_true] at hacc
                                  rcases hacc with hb' | hnil'
                                  · exact ⟨(q', pushed ++ (α' ++ [M.initSym])), JSDPDA.JSRun.refl _,
                                      (propBool_eq_true _).mp hb'⟩
                                  · simpa [List.append_assoc] using hnil'
                              | cons c u' => simpa [List.append_assoc] using hacc
                            rcases hu with ⟨c', hr', ha'⟩
                            exact ⟨c', JSDPDA.JSRun.read hr hr', ha'⟩
              · simp only [jsdpdaToBinaryPDA] at hmem
                cases he : M.stepEps q X with
                | some _ => simp [he] at hmem
                | none =>
                    cases hb0 : b with
                    | false => simp [he, hb0] at hmem
                    | true =>
                        simp only [he, hb0, Finset.mem_singleton, Prod.mk.injEq] at hmem
                        rcases hmem with ⟨rfl, rfl⟩
                        refine ⟨by simp, fun q₀ b₀ α₀ hst₀ _ => ?_⟩
                        simp only [Sum.inl.injEq, Prod.mk.injEq] at hst₀
                        rcases hst₀ with ⟨rfl, rfl⟩
                        have hinp' : inp = [] := ihr rfl
                        exact ⟨[], by rw [hinp']; simp [BinaryDCFL.endMarkerEncode], Or.inl rfl⟩
            · simp [jsdpdaToBinaryPDA] at hmem
  ext z
  simp only [BinaryDCFL.PDA.accepts, JSDPDA.lang]
  constructor
  · rintro ⟨qf, hder⟩
    rcases (hbwd _ _ hder rfl rfl).2 M.start (propBool (M.accept M.start)) [] rfl rfl with ⟨w, rfl, hacc⟩
    refine ⟨w, ?_, rfl⟩
    cases w with
    | nil =>
        simp only [ite_true] at hacc
        rcases hacc with hb | hnil
        · exact ⟨(M.start, [M.initSym]), JSDPDA.JSRun.refl _, (propBool_eq_true _).mp hb⟩
        · exact hnil
    | cons a u => simpa using hacc
  · rintro ⟨w, hw, rfl⟩
    exact hfwd w M.start [] (propBool (M.accept M.start)) (fun ha => (propBool_eq_true _).mpr ha)
      (by cases w with | nil => exact Or.inr hw | cons a u => exact hw)

/-- Forward `DCFL` bridge: every `GJLZ24.IsDCFL L` is `BinaryDCFL.IsDeterministicContextFree L`. -/
theorem gjlz24_isDCFL_to_atlasDCFL {α : Type} [Fintype α] [DecidableEq α] (L : Language α)
    (hL : GJLZ24.IsDCFL L) : BinaryDCFL.IsDeterministicContextFree L := by
  rcases gjlz24_isDCFL_to_totalJSDPDA hL with ⟨Q, Γ, _, _, _, _, M, _, hbot, hacc⟩
  let _ := Classical.typeDecidableEq Q
  let _ := Classical.typeDecidableEq Γ
  refine ⟨(Q × Bool) ⊕ Unit, Γ, inferInstance, inferInstance,
    jsdpdaToBinaryPDA M, jsdpdaToBinaryPDA_isDeterministic M,
    ⟨Finset.univ, fun _ a _ ha => absurd (Finset.mem_univ a) ha⟩, ?_⟩
  rw [jsdpdaToBinaryPDA_accepts_iff M hbot, show M.lang = L from Set.ext hacc]

private noncomputable def stripEpsAcc {Q α Γ : Type} (M : JSDPDA Q (α ⊕ Unit) Γ)
    (X : Γ) (eA : Q → Bool) (q : Q) : Bool :=
  propBool (M.accept q) || match M.stepEps q X with | none => false | some q' => eA q'

private noncomputable def stripCanEpsWith {Q α Γ : Type} (M : JSDPDA Q (α ⊕ Unit) Γ) (eA : Q → Bool) :
    Q → List Γ → Bool
  | q, [] => eA q
  | q, Z :: rest =>
      propBool (M.accept q) || match M.stepEps q Z with
        | none => false
        | some q' => stripCanEpsWith M eA q' rest

private noncomputable def stripDollarAcc {Q α Γ : Type} (M : JSDPDA Q (α ⊕ Unit) Γ)
    (X : Γ) (eA dA : Q → Bool) (q : Q) : Bool :=
  match M.stepEps q X with
  | some q' => dA q'
  | none =>
      match M.stepRead q X (Sum.inr ()) with
      | none => false
      | some (q₁, γ) => stripCanEpsWith M eA q₁ γ

private noncomputable def stripPush {Q α Γ : Type} (M : JSDPDA Q (α ⊕ Unit) Γ) :
    List Γ → (Q → Bool) → (Q → Bool) →
      List (Γ × (Q → Bool) × (Q → Bool)) × (Q → Bool) × (Q → Bool)
  | [], eA, dA => ([], eA, dA)
  | Z :: rest, eA, dA =>
      let res := stripPush M rest eA dA
      ((Z, res.2.1, res.2.2) :: res.1, stripEpsAcc M Z res.2.1, stripDollarAcc M Z res.2.1 res.2.2)

private noncomputable def stripDollarJSDPDA {Q α Γ : Type} (M : JSDPDA Q (α ⊕ Unit) Γ) :
    JSDPDA (Q × Bool) α (Γ × (Q → Bool) × (Q → Bool)) where
  start := (M.start, stripDollarAcc M M.initSym (fun q => propBool (M.accept q)) (fun _ => false) M.start)
  initSym := (M.initSym, (fun q => propBool (M.accept q)), (fun _ => false))
  accept p := p.2 = true
  stepEps p S := (M.stepEps p.1 S.1).map (fun q' => (q', S.2.2 q'))
  stepRead p S a :=
    match M.stepRead p.1 S.1 (Sum.inl a) with
    | none => none
    | some (q', γ) =>
        let res := stripPush M γ S.2.1 S.2.2
        some ((q', res.2.2 q'), res.1)
  det_mutex p S a hs := by
    have hs' : (M.stepEps p.1 S.1).isSome := by
      cases h : M.stepEps p.1 S.1 with
      | none => simp [h] at hs
      | some _ => rfl
    simp [M.det_mutex p.1 S.1 (Sum.inl a) hs']

private def StripStackInv {Q α Γ : Type} (M : JSDPDA Q (α ⊕ Unit) Γ) :
    List (Γ × (Q → Bool) × (Q → Bool)) → Prop
  | [] => True
  | (_, eA, dA) :: S =>
      StripStackInv M S ∧
        (∀ q, eA q = propBool (M.canEpsAccept q (S.map Prod.fst))) ∧
        (∀ q, dA q = propBool ([Sum.inr ()] ∈ M.langFrom (q, S.map Prod.fst)))

private theorem stripEpsAcc_spec {Q α Γ : Type} {M : JSDPDA Q (α ⊕ Unit) Γ}
    {X : Γ} {stk : List Γ} {eA : Q → Bool}
    (heA : ∀ q, eA q = propBool (M.canEpsAccept q stk)) (q : Q) :
    stripEpsAcc M X eA q = propBool (M.canEpsAccept q (X :: stk)) := by
  rw [Bool.eq_iff_iff, propBool_eq_true]
  simp only [stripEpsAcc, Bool.or_eq_true, propBool_eq_true, JSDPDA.canEpsAccept]
  cases he : M.stepEps q X with
  | none => simp
  | some q' => simp [heA q', propBool_eq_true]

private theorem stripCanEpsWith_spec {Q α Γ : Type} {M : JSDPDA Q (α ⊕ Unit) Γ}
    {stk : List Γ} {eA : Q → Bool} (heA : ∀ q, eA q = propBool (M.canEpsAccept q stk))
    (γ : List Γ) (q : Q) :
    stripCanEpsWith M eA q γ = propBool (M.canEpsAccept q (γ ++ stk)) := by
  induction γ generalizing q with
  | nil => simp [stripCanEpsWith, heA q]
  | cons Z rest ih =>
      rw [Bool.eq_iff_iff, propBool_eq_true]
      simp only [stripCanEpsWith, Bool.or_eq_true, propBool_eq_true, List.cons_append, JSDPDA.canEpsAccept]
      cases he : M.stepEps q Z with
      | none => simp
      | some q' => simp [ih q', propBool_eq_true]

private theorem stripDollarAcc_spec {Q α Γ : Type} {M : JSDPDA Q (α ⊕ Unit) Γ}
    {X : Γ} {stk : List Γ} {eA dA : Q → Bool}
    (heA : ∀ q, eA q = propBool (M.canEpsAccept q stk))
    (hdA : ∀ q, dA q = propBool ([Sum.inr ()] ∈ M.langFrom (q, stk))) (q : Q) :
    stripDollarAcc M X eA dA q = propBool ([Sum.inr ()] ∈ M.langFrom (q, X :: stk)) := by
  rw [Bool.eq_iff_iff, propBool_eq_true]
  cases he : M.stepEps q X with
  | some q' =>
      simp only [stripDollarAcc, he]
      rw [hdA q', propBool_eq_true]
      have heps : M.epsClose q (X :: stk) = M.epsClose q' stk := by simp [JSDPDA.epsClose, he]
      rw [M.cons_mem_langFrom_iff (q, X :: stk), M.cons_mem_langFrom_iff (q', stk), heps]
  | none =>
      simp only [stripDollarAcc, he]
      have heps : M.epsClose q (X :: stk) = (q, X :: stk) := by simp [JSDPDA.epsClose, he]
      cases hr : M.stepRead q X (Sum.inr ()) with
      | none =>
          simp only [Bool.false_eq_true, false_iff]
          intro hmem
          rw [M.cons_mem_langFrom_iff (q, X :: stk), heps] at hmem
          rcases hmem with ⟨r, X', stk', q', γ', hcfg, hrd, _⟩
          cases hcfg
          rw [hr] at hrd; cases hrd
      | some p =>
          rcases p with ⟨q₁, γ⟩
          dsimp only
          rw [M.cons_mem_langFrom_of_eq heps hr (w := []), M.nil_mem_langFrom_iff,
            stripCanEpsWith_spec heA γ q₁, propBool_eq_true]

private theorem stripPush_spec {Q α Γ : Type} (M : JSDPDA Q (α ⊕ Unit) Γ)
    (γ : List Γ) {S : List (Γ × (Q → Bool) × (Q → Bool))}
    (hS : StripStackInv M S) {eA dA : Q → Bool}
    (heA : ∀ q, eA q = propBool (M.canEpsAccept q (S.map Prod.fst)))
    (hdA : ∀ q, dA q = propBool ([Sum.inr ()] ∈ M.langFrom (q, S.map Prod.fst))) :
    let res := stripPush M γ eA dA
    res.1.map Prod.fst = γ ∧ StripStackInv M (res.1 ++ S) ∧
      (∀ q, res.2.1 q = propBool (M.canEpsAccept q (γ ++ S.map Prod.fst))) ∧
      (∀ q, res.2.2 q = propBool ([Sum.inr ()] ∈ M.langFrom (q, γ ++ S.map Prod.fst))) := by
  induction γ with
  | nil => exact ⟨rfl, hS, heA, hdA⟩
  | cons Z rest ih =>
      rcases ih with ⟨hmap, hinv, he', hd'⟩
      dsimp only [stripPush]
      have hfst : ((Z, (stripPush M rest eA dA).2.1, (stripPush M rest eA dA).2.2) ::
          (stripPush M rest eA dA).1).map Prod.fst = Z :: rest := by simp [hmap]
      have hstk : ((stripPush M rest eA dA).1 ++ S).map Prod.fst = rest ++ S.map Prod.fst := by simp [hmap]
      have hinv' : StripStackInv M (((Z, (stripPush M rest eA dA).2.1,
          (stripPush M rest eA dA).2.2) :: (stripPush M rest eA dA).1) ++ S) :=
        ⟨hinv, fun q => hstk ▸ he' q, fun q => hstk ▸ hd' q⟩
      exact ⟨hfst, hinv', stripEpsAcc_spec he', stripDollarAcc_spec he' hd'⟩

private theorem stripDollarJSDPDA_sim {Q α Γ : Type} (M : JSDPDA Q (α ⊕ Unit) Γ) :
    ∀ (w : List α) (q : Q) (b : Bool) (S : List (Γ × (Q → Bool) × (Q → Bool))),
      StripStackInv M S →
      b = propBool ([Sum.inr ()] ∈ M.langFrom (q, S.map Prod.fst)) →
      (w ∈ (stripDollarJSDPDA M).langFrom ((q, b), S) ↔
        (w.map Sum.inl ++ [Sum.inr ()]) ∈ M.langFrom (q, S.map Prod.fst)) := by
  intro w
  induction w with
  | nil =>
      intro q b S hS hb
      simp only [List.map_nil, List.nil_append, JSDPDA.nil_mem_langFrom_iff]
      have hcan : ∀ S q b, StripStackInv M S →
          b = propBool ([Sum.inr ()] ∈ M.langFrom (q, S.map Prod.fst)) →
          ((stripDollarJSDPDA M).canEpsAccept (q, b) S ↔ b = true) := by
        intro S
        induction S with
        | nil => intro q b _ _; simp [JSDPDA.canEpsAccept, stripDollarJSDPDA]
        | cons hd tail ih_s =>
            rcases hd with ⟨X, eA, dA⟩
            intro q b ⟨hSt, _, hdA⟩ hb'
            cases he : M.stepEps q X with
            | none =>
                have hst_s : (stripDollarJSDPDA M).stepEps (q, b) (X, eA, dA) = none := by
                  simp [stripDollarJSDPDA, he]
                rw [JSDPDA.canEpsAccept, hst_s]
                simp [stripDollarJSDPDA]
            | some q' =>
                have hst_s : (stripDollarJSDPDA M).stepEps (q, b) (X, eA, dA) = some (q', dA q') := by
                  simp [stripDollarJSDPDA, he]
                rw [JSDPDA.canEpsAccept, hst_s]
                change (b = true ∨ (stripDollarJSDPDA M).canEpsAccept (q', dA q') tail) ↔ b = true
                have heps : M.epsClose q (X :: tail.map Prod.fst) = M.epsClose q' (tail.map Prod.fst) := by
                  simp [JSDPDA.epsClose, he]
                have hmeq : [Sum.inr ()] ∈ M.langFrom (q, X :: tail.map Prod.fst) ↔
                    [Sum.inr ()] ∈ M.langFrom (q', tail.map Prod.fst) := by
                  rw [M.cons_mem_langFrom_iff (q, X :: tail.map Prod.fst),
                    M.cons_mem_langFrom_iff (q', tail.map Prod.fst), heps]
                have hbe : b = dA q' := by
                  rw [hb', hdA q']; simp [hmeq]
                rw [ih_s q' (dA q') hSt (hdA q'), ← hbe]
                cases b <;> simp
      rw [hcan S q b hS hb, hb, propBool_eq_true]
  | cons a u ih =>
      intro q b S hS hb
      simp only [List.map_cons, List.cons_append]
      induction S generalizing q b with
      | nil =>
          simp only [List.map_nil]
          constructor
          · rintro ⟨c', hr, _⟩
            cases hr
          · intro hmem
            rw [M.cons_mem_langFrom_iff (q, [])] at hmem
            rcases hmem with ⟨r, X, αs, _, _, heps, _⟩
            simp [JSDPDA.epsClose] at heps
      | cons hd tail ih_s =>
          rcases hd with ⟨X, eA, dA⟩
          rcases hS with ⟨hSt, heA, hdA⟩
          cases he : M.stepEps q X with
          | some q' =>
              have heps_s : (stripDollarJSDPDA M).epsClose (q, b) ((X, eA, dA) :: tail) =
                  (stripDollarJSDPDA M).epsClose (q', dA q') tail := by
                simp [JSDPDA.epsClose, stripDollarJSDPDA, he]
              have hmeps_s : ∀ w', w' ≠ [] → (w' ∈ (stripDollarJSDPDA M).langFrom ((q, b), (X, eA, dA) :: tail) ↔
                  w' ∈ (stripDollarJSDPDA M).langFrom ((q', dA q'), tail)) := by
                intro w' hw'
                exact ((stripDollarJSDPDA M).stable_lang_diff_eps ((q, b), (X, eA, dA) :: tail) hw').trans
                  (by
                    rw [heps_s]
                    exact ((stripDollarJSDPDA M).stable_lang_diff_eps ((q', dA q'), tail) hw').symm)
              have heps_m : M.epsClose q (X :: tail.map Prod.fst) = M.epsClose q' (tail.map Prod.fst) := by
                simp [JSDPDA.epsClose, he]
              have hmeps_m : ∀ w', w' ≠ [] → (w' ∈ M.langFrom (q, X :: tail.map Prod.fst) ↔
                  w' ∈ M.langFrom (q', tail.map Prod.fst)) := by
                intro w' hw'
                exact (M.stable_lang_diff_eps (q, X :: tail.map Prod.fst) hw').trans
                  (by rw [heps_m]; exact (M.stable_lang_diff_eps (q', tail.map Prod.fst) hw').symm)
              simp only [List.map_cons]
              rw [hmeps_s (a :: u) (List.cons_ne_nil _ _), hmeps_m _ (List.cons_ne_nil _ _)]
              exact ih_s q' (dA q') hSt (hdA q')
          | none =>
              have heps_s : (stripDollarJSDPDA M).epsClose (q, b) ((X, eA, dA) :: tail) =
                  ((q, b), (X, eA, dA) :: tail) := by
                simp [JSDPDA.epsClose, stripDollarJSDPDA, he]
              have heps_m : M.epsClose q (X :: tail.map Prod.fst) = (q, X :: tail.map Prod.fst) := by
                simp [JSDPDA.epsClose, he]
              cases hr : M.stepRead q X (Sum.inl a) with
              | none =>
                  constructor
                  · rintro ⟨c', hr', _⟩
                    cases hr' with
                    | eps h' _ => simp [stripDollarJSDPDA, he] at h'
                    | read h' _ => simp [stripDollarJSDPDA, hr] at h'
                  · intro hmem
                    simp only [List.map_cons] at hmem
                    rw [M.cons_mem_langFrom_iff (q, X :: tail.map Prod.fst), heps_m] at hmem
                    rcases hmem with ⟨_, _, _, _, _, hcfg, hrd, _⟩
                    cases hcfg; rw [hr] at hrd; cases hrd
              | some p =>
                  rcases p with ⟨q', γ⟩
                  have hread_s : (stripDollarJSDPDA M).stepRead (q, b) (X, eA, dA) a =
                      some ((q', (stripPush M γ eA dA).2.2 q'), (stripPush M γ eA dA).1) := by
                    simp [stripDollarJSDPDA, hr]
                  simp only [List.map_cons]
                  rw [(stripDollarJSDPDA M).cons_mem_langFrom_of_eq heps_s hread_s (w := u),
                    M.cons_mem_langFrom_of_eq heps_m hr (w := List.map Sum.inl u ++ [Sum.inr ()])]
                  rcases stripPush_spec M γ hSt heA hdA with ⟨hmap, hinv', _, hd''⟩
                  have hres := ih q' ((stripPush M γ eA dA).2.2 q') ((stripPush M γ eA dA).1 ++ tail)
                    hinv' (by simp [hd'' q', hmap])
                  simpa [hmap, List.append_assoc] using hres

private noncomputable def binaryDCFLToMultiPush {α σ Γ : Type}
    (M : BinaryDCFL.PDA (α ⊕ Unit) σ Γ) (hdet : M.IsDeterministic) :
    MultiPushPDA (σ ⊕ Unit) (α ⊕ Unit) Γ where
  start := Sum.inl M.start
  initSym := M.startStack
  accept
    | Sum.inr () => True
    | Sum.inl _ => False
  stepEps
    | Sum.inl q, none => some (Sum.inr (), [])
    | Sum.inl q, some X =>
        letI := Classical.propDecidable
        if h : (M.step q none X).Nonempty then
          some (Sum.inl (Classical.choose h).1, (Classical.choose h).2)
        else none
    | Sum.inr (), _ => none
  stepRead
    | Sum.inl q, X, a =>
        letI := Classical.propDecidable
        if h : (M.step q (some a) X).Nonempty then
          some (Sum.inl (Classical.choose h).1, (Classical.choose h).2)
        else none
    | Sum.inr (), _, _ => none
  eps_bot_empty q q' γ h := by
    cases q with
    | inl _ => simp only at h; cases h; rfl
    | inr _ => simp at h
  det_mutex q X a hs := by
    cases q with
    | inr _ => simp at hs
    | inl q =>
        simp only at hs ⊢
        split_ifs at hs with hne
        · have h0 := hdet.2.2 q X hne a
          simp [h0]
        · simp at hs

private theorem binaryDCFLToMultiPush_accepts_iff {α σ Γ : Type}
    (M : BinaryDCFL.PDA (α ⊕ Unit) σ Γ) (hdet : M.IsDeterministic) (z : List (α ⊕ Unit)) :
    (∃ c_end, MPRun (binaryDCFLToMultiPush M hdet) (Sum.inl M.start, [M.startStack]) z c_end ∧
      (binaryDCFLToMultiPush M hdet).accept c_end.1) ↔ z ∈ M.accepts := by
  let P := binaryDCFLToMultiPush M hdet
  have hfwd : ∀ c₁ z' c₂, MPRun P c₁ z' c₂ → P.accept c₂.1 →
      (∀ q stk, c₁ = (Sum.inl q, stk) →
        ∃ qf, BinaryDCFL.PDADerives M { state := q, input := z', stack := stk }
          { state := qf, input := [], stack := [] }) ∧
      (∀ stk, c₁ = (Sum.inr (), stk) → z' = []) := by
    intro c₁ z' c₂ hrun hf
    induction hrun with
    | refl c =>
        refine ⟨fun q stk heq => by rw [heq] at hf; simp [P, binaryDCFLToMultiPush] at hf,
          fun _ _ => rfl⟩
    | @epsBot q q' w' c' h _ ih =>
        rcases ih hf with ⟨ihl, ihr⟩
        cases q with
        | inr _ => simp [P, binaryDCFLToMultiPush] at h
        | inl q₀ =>
            simp only [P, binaryDCFLToMultiPush, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            refine ⟨fun q₁ stk₁ heq => ?_, fun _ heq => by cases heq⟩
            cases heq
            have hz : w' = [] := ihr [] rfl
            subst hz
            exact ⟨q₀, Relation.ReflTransGen.refl⟩
    | @epsCons q q' X stk γ w' c' h _ ih =>
        rcases ih hf with ⟨ihl, _⟩
        cases q with
        | inr _ => simp [P, binaryDCFLToMultiPush] at h
        | inl q₀ =>
            simp only [P, binaryDCFLToMultiPush] at h
            split_ifs at h with hne
            cases h
            rcases Classical.choose_spec hne with hmem
            refine ⟨fun q₁ stk₁ heq => ?_, fun _ heq => by cases heq⟩
            cases heq
            rcases ihl _ _ rfl with ⟨qf, hder⟩
            exact ⟨qf, Relation.ReflTransGen.head (BinaryDCFL.PDAStep.epsilon hmem) hder⟩
    | @read q q' X a stk γ w' c' h _ ih =>
        rcases ih hf with ⟨ihl, _⟩
        cases q with
        | inr _ => simp [P, binaryDCFLToMultiPush] at h
        | inl q₀ =>
            simp only [P, binaryDCFLToMultiPush] at h
            split_ifs at h with hne
            cases h
            rcases Classical.choose_spec hne with hmem
            refine ⟨fun q₁ stk₁ heq => ?_, fun _ heq => by cases heq⟩
            cases heq
            rcases ihl _ _ rfl with ⟨qf, hder⟩
            exact ⟨qf, Relation.ReflTransGen.head (BinaryDCFL.PDAStep.consume hmem) hder⟩
  have hbwd : ∀ c₁ c₂, BinaryDCFL.PDADerives M c₁ c₂ → c₂.input = [] → c₂.stack = [] →
      ∃ c_end, MPRun P (Sum.inl c₁.state, c₁.stack) c₁.input c_end ∧ P.accept c_end.1 := by
    intro c₁ c₂ hder hin hstk
    induction hder using Relation.ReflTransGen.head_induction_on with
    | refl =>
        rw [hin, hstk]
        exact ⟨(Sum.inr (), []), MPRun.epsBot (by simp [P, binaryDCFLToMultiPush]) (MPRun.refl _),
          by simp [P, binaryDCFLToMultiPush]⟩
    | @head a₁ a₂ hstep _ ih =>
        rcases ih with ⟨c_end, hr, hf⟩
        cases hstep with
        | @epsilon q q' inp X s pushed hmem =>
            have hne : (M.step q none X).Nonempty := ⟨(q', pushed), hmem⟩
            have huniq := Finset.card_le_one.mp (hdet.1 q X) _ (Classical.choose_spec hne) _ hmem
            have h1 : (Classical.choose hne).1 = q' := congrArg Prod.fst huniq
            have h2 : (Classical.choose hne).2 = pushed := congrArg Prod.snd huniq
            have hstep' : P.stepEps (Sum.inl q) (some X) = some (Sum.inl q', pushed) := by
              simp [P, binaryDCFLToMultiPush, hne, h1, h2]
            exact ⟨c_end, MPRun.epsCons hstep' hr, hf⟩
        | @consume q q' ch inp X s pushed hmem =>
            have hne : (M.step q (some ch) X).Nonempty := ⟨(q', pushed), hmem⟩
            have huniq := Finset.card_le_one.mp (hdet.2.1 q ch X) _ (Classical.choose_spec hne) _ hmem
            have h1 : (Classical.choose hne).1 = q' := congrArg Prod.fst huniq
            have h2 : (Classical.choose hne).2 = pushed := congrArg Prod.snd huniq
            have hstep' : P.stepRead (Sum.inl q) X ch = some (Sum.inl q', pushed) := by
              simp [P, binaryDCFLToMultiPush, hne, h1, h2]
            exact ⟨c_end, MPRun.read hstep' hr, hf⟩
  constructor
  · rintro ⟨c_end, hr, hf⟩
    exact (hfwd _ _ _ hr hf).1 M.start [M.startStack] rfl
  · rintro ⟨qf, hder⟩
    exact hbwd _ _ hder rfl rfl

private theorem endMarkerEncode_injective {α : Type} :
    Function.Injective (BinaryDCFL.endMarkerEncode : List α → List (α ⊕ Unit)) := by
  intro u v h
  simp only [BinaryDCFL.endMarkerEncode] at h
  have hlen : u.length = v.length := by
    have := congrArg List.length h
    simp at this
    exact this
  have hmap := (List.append_inj h (by simp [hlen])).1
  exact List.map_injective_iff.mpr Sum.inl_injective hmap

/-- Reverse `DCFL` bridge: every `BinaryDCFL.IsDeterministicContextFree L` is `GJLZ24.IsDCFL L`. -/
theorem atlasDCFL_to_gjlz24_isDCFL {α : Type} [Fintype α] [DecidableEq α] (L : Language α)
    (hL : BinaryDCFL.IsDeterministicContextFree L) : GJLZ24.IsDCFL L := by
  rcases hL with ⟨σ, Γ, hFσ, hFG, M_B, hdet, _, hacc⟩
  have h1 : GJLZ24.IsDCFL (fun z : List (α ⊕ Unit) => z ∈ M_B.accepts) := by
    let P := binaryDCFLToMultiPush M_B hdet
    rcases P.toGJLZ24IsDCFL with ⟨Q₁, Γ₁, hFQ₁, hFG₁, hDQ₁, hDG₁, P₁, hdet₁, hacc₁⟩
    refine ⟨Q₁, Γ₁, hFQ₁, hFG₁, hDQ₁, hDG₁, P₁, hdet₁, fun z => ?_⟩
    exact (hacc₁ z).trans (binaryDCFLToMultiPush_accepts_iff M_B hdet z)
  rcases gjlz24_isDCFL_to_totalJSDPDA h1 with ⟨Q₂, Γ₂, hFQ₂, hFG₂, hDQ₂, hDG₂, M₂, _, _, hacc₂⟩
  let M_strip := stripDollarJSDPDA M₂
  have hstrip_acc : ∀ w : List α, w ∈ M_strip.lang ↔ L w := by
    intro w
    change w ∈ M_strip.langFrom (M_strip.start, [M_strip.initSym]) ↔ L w
    have hinv : StripStackInv M₂ [M_strip.initSym] := by
      refine ⟨trivial, fun _ => rfl, fun q => ?_⟩
      by_contra hne
      have htrue : propBool ([Sum.inr ()] ∈ M₂.langFrom (q, [])) = true := by
        cases hpb : propBool ([Sum.inr ()] ∈ M₂.langFrom (q, [])) with
        | false => exact absurd hpb.symm hne
        | true => rfl
      rcases (propBool_eq_true _).mp htrue with ⟨c', hr', _⟩
      cases hr'
    have hb₀ : (stripDollarJSDPDA M₂).start.2 =
        propBool ([Sum.inr ()] ∈ M₂.langFrom (M₂.start, [M₂.initSym])) := by
      have hspec := stripDollarAcc_spec (M := M₂) (X := M₂.initSym) (stk := [])
        (eA := fun q => propBool (M₂.accept q)) (fun _ => rfl) (fun q => by
          by_contra hne
          have htrue : propBool ([Sum.inr ()] ∈ M₂.langFrom (q, [])) = true := by
            cases hpb : propBool ([Sum.inr ()] ∈ M₂.langFrom (q, [])) with
            | false => exact absurd hpb.symm hne
            | true => rfl
          rcases (propBool_eq_true _).mp htrue with ⟨c', hr', _⟩
          cases hr') M₂.start
      simpa [stripDollarJSDPDA] using hspec
    have hsim := stripDollarJSDPDA_sim M₂ w M₂.start (stripDollarJSDPDA M₂).start.2
      [(stripDollarJSDPDA M₂).initSym] hinv hb₀
    simp only [List.map_singleton] at hsim
    change w ∈ (stripDollarJSDPDA M₂).langFrom ((M₂.start, (stripDollarJSDPDA M₂).start.2),
      [(stripDollarJSDPDA M₂).initSym]) ↔ L w
    rw [hsim]
    change (BinaryDCFL.endMarkerEncode w) ∈ M₂.lang ↔ L w
    rw [hacc₂, hacc]
    constructor
    · rintro ⟨u, hu, heq⟩
      rw [endMarkerEncode_injective heq] at hu
      exact hu
    · intro hw
      exact ⟨w, hw, rfl⟩
  let _ := Classical.typeDecidableEq (Q₂ → Bool)
  rcases M_strip.toGJLZ24IsDCFL with ⟨Q₃, Γ₃, hFQ₃, hFG₃, hDQ₃, hDG₃, P₃, hdet₃, hacc₃⟩
  exact ⟨Q₃, Γ₃, hFQ₃, hFG₃, hDQ₃, hDG₃, P₃, hdet₃, fun w => (hacc₃ w).trans (hstrip_acc w)⟩

/-- Bidirectional `DCFL` equivalence on finite alphabets:
`GJLZ24.IsDCFL L ↔ BinaryDCFL.IsDeterministicContextFree L`. -/
theorem gjlz24_isDCFL_iff_atlasDCFL {α : Type} [Fintype α] [DecidableEq α] (L : Language α) :
    GJLZ24.IsDCFL L ↔ BinaryDCFL.IsDeterministicContextFree L :=
  ⟨gjlz24_isDCFL_to_atlasDCFL L, atlasDCFL_to_gjlz24_isDCFL L⟩

end DCFLBridge

/-!
## 2. Deterministic Pushdown Complement Closure and `Proposition 4.2` (`DCFL_S ⊊ DCFL`)
-/

section Prop42Section

private theorem mpRun_det_unique {Q α Γ : Type} (P : MultiPushPDA Q α Γ)
    (hnoBot : ∀ q, P.stepEps q none = none) {c₀ c₁ c₂ : Q × List Γ}
    (hstop₁ : P.stepEps c₁.1 c₁.2.head? = none) (hstop₂ : P.stepEps c₂.1 c₂.2.head? = none)
    {w : List α} (h₁ : MPRun P c₀ w c₁) (h₂ : MPRun P c₀ w c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | refl c =>
      cases h₂ with
      | refl => rfl
      | epsBot h _ => simp only [List.head?_nil] at hstop₁; rw [hstop₁] at h; cases h
      | epsCons h _ => simp only [List.head?_cons] at hstop₁; rw [hstop₁] at h; cases h
  | epsBot h _ _ => rw [hnoBot] at h; cases h
  | epsCons h _ ih =>
      cases h₂ with
      | refl => simp only [List.head?_cons] at hstop₂; rw [hstop₂] at h; cases h
      | epsCons h' hrest₂ => rw [h] at h'; cases h'; exact ih hstop₁ hstop₂ hrest₂
      | read h' _ => rw [P.det_mutex _ _ _ (by simp [h])] at h'; cases h'
  | read h _ ih =>
      cases h₂ with
      | epsCons h' _ => rw [P.det_mutex _ _ _ (by simp [h'])] at h; cases h
      | read h' hrest₂ => rw [h] at h'; cases h'; exact ih hstop₁ hstop₂ hrest₂

private noncomputable def compJSDPDAPDA {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    MultiPushPDA (Q × Bool × Bool) α Γ where
  start := (M.start, propBool (M.accept M.start), false)
  initSym := M.initSym
  accept := fun p => p.2.2 = true ∧ p.2.1 = false
  stepEps := fun p top => match p.2.2, top with
    | true, _ => none
    | false, none => none
    | false, some X => match M.stepEps p.1 X with
        | some q' => some ((q', p.2.1 || propBool (M.accept q'), false), [])
        | none => some ((p.1, p.2.1, true), [X])
  stepRead := fun p X a => match p.2.2 with
    | false => none
    | true => match M.stepRead p.1 X a with
        | none => none
        | some (q', γ) => some ((q', propBool (M.accept q'), false), γ)
  eps_bot_empty := fun p _ _ h => by
    rcases p with ⟨q, b, st⟩; cases st <;> simp at h
  det_mutex := fun p X a h => by
    rcases p with ⟨q, b, st⟩; cases st <;> simp at h ⊢

private theorem compJSDPDAPDA_eps {Q α Γ : Type} (M : JSDPDA Q α Γ)
    (hbot : M.BotInvariant M.initSym) (q : Q) (b : Bool) (α_stk : List Γ)
    (hb : M.accept q → b = true) :
    ∃ (q_e : Q) (b_e : Bool) (stk_e : List Γ),
      MPRun (compJSDPDAPDA M) ((q, b, false), α_stk ++ [M.initSym]) [] ((q_e, b_e, true), stk_e) ∧
      (q_e, stk_e) = M.epsClose q (α_stk ++ [M.initSym]) ∧
      (b_e = true ↔ b = true ∨ M.canEpsAccept q (α_stk ++ [M.initSym])) := by
  induction α_stk generalizing q b with
  | nil =>
      refine ⟨q, b, [M.initSym], ?_, ?_, ?_⟩
      · exact MPRun.epsCons (γ := [M.initSym]) (by simp [compJSDPDAPDA, hbot.1 q]) (MPRun.refl _)
      · simp [JSDPDA.epsClose, hbot.1 q]
      · simp only [List.nil_append, JSDPDA.canEpsAccept, hbot.1 q, or_false]
        exact ⟨Or.inl, fun h => h.elim id hb⟩
  | cons X rest ih =>
      cases hs : M.stepEps q X with
      | none =>
          refine ⟨q, b, X :: (rest ++ [M.initSym]), ?_, ?_, ?_⟩
          · exact MPRun.epsCons (γ := [X])
              (by simp [compJSDPDAPDA, hs]) (MPRun.refl _)
          · simp [JSDPDA.epsClose, hs]
          · simp only [List.cons_append, JSDPDA.canEpsAccept, hs, or_false]
            exact ⟨Or.inl, fun h => h.elim id hb⟩
      | some q' =>
          have hb' : M.accept q' → (b || propBool (M.accept q')) = true := fun ha => by
            simp [(propBool_eq_true _).mpr ha]
          rcases ih q' (b || propBool (M.accept q')) hb' with ⟨q_e, b_e, stk_e, hrun, heps, hacc⟩
          refine ⟨q_e, b_e, stk_e,
            MPRun.epsCons (γ := []) (by simp [compJSDPDAPDA, hs]) hrun,
            by simpa [JSDPDA.epsClose, hs] using heps, ?_⟩
          simp only [List.cons_append, JSDPDA.canEpsAccept, hs, Bool.or_eq_true,
            propBool_eq_true] at hacc ⊢
          rw [hacc]
          constructor
          · rintro ((hb0 | ha') | hcan)
            · exact Or.inl hb0
            · exact Or.inr (Or.inr (M.canEpsAccept_of_jsRun_nil
                (JSDPDA.JSRun.refl (q', rest ++ [M.initSym])) ha'))
            · exact Or.inr (Or.inr hcan)
          · rintro (hb0 | ha | hcan)
            · exact Or.inl (Or.inl hb0)
            · exact Or.inl (Or.inl (hb ha))
            · exact Or.inr hcan

private theorem compJSDPDAPDA_run_iff {Q α Γ : Type} (M : JSDPDA Q α Γ)
    (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym) :
    ∀ (w : List α) (q : Q) (γ : List Γ),
      ∃ (q_e : Q) (b_e : Bool) (stk_e : List Γ),
        MPRun (compJSDPDAPDA M) ((q, propBool (M.accept q), false), γ ++ [M.initSym]) w
          ((q_e, b_e, true), stk_e) ∧
        (b_e = true ↔ w ∈ M.langFrom (q, γ ++ [M.initSym])) := by
  intro w
  induction w with
  | nil =>
      intro q γ
      rcases compJSDPDAPDA_eps M hbot q (propBool (M.accept q)) γ
          (fun h => (propBool_eq_true _).mpr h) with ⟨q_e, b_e, stk_e, hrun, _, hacc⟩
      refine ⟨q_e, b_e, stk_e, hrun, ?_⟩
      rw [hacc, M.nil_mem_langFrom_iff]
      exact ⟨fun h => h.elim
        (fun ha => M.canEpsAccept_of_jsRun_nil (JSDPDA.JSRun.refl (q, γ ++ [M.initSym]))
          ((propBool_eq_true _).mp ha)) id,
        Or.inr⟩
  | cons a w ih =>
      intro q γ
      rcases compJSDPDAPDA_eps M hbot q (propBool (M.accept q)) γ
          (fun h => (propBool_eq_true _).mpr h) with ⟨q_e, b_e, stk_e, hrun_eps, heps, _⟩
      rcases M.epsClose_bot_preserved hbot (p := q) (α := γ) with ⟨r_e, α_e, hαe⟩
      have hpr : (q_e, stk_e) = (r_e, α_e ++ [M.initSym]) := heps.trans hαe
      have hqe_eq : q_e = r_e := congrArg Prod.fst hpr
      have hstk_eq : stk_e = α_e ++ [M.initSym] := congrArg Prod.snd hpr
      subst hqe_eq
      cases hα : α_e with
      | nil =>
          rw [hα, List.nil_append] at hstk_eq
          have hst_qe : M.IsStable (q_e, [M.initSym]) := hbot.1 q_e
          have hread_ex : (M.stepRead q_e M.initSym a).isSome = true := by
            rcases htot q_e M.initSym a with h1 | h2
            · rw [hbot.1 q_e] at h1; cases h1
            · exact h2
          rcases Option.isSome_iff_exists.mp hread_ex with ⟨⟨q', δ'⟩, hread⟩
          rcases hbot.2 q_e a q' δ' hread with ⟨γ', hδ'⟩
          rcases ih q' γ' with ⟨q_f, b_f, stk_f, hrun_w, hacc_w⟩
          have heps_eq : M.epsClose q (γ ++ [M.initSym]) = (q_e, M.initSym :: []) := by
            simpa [hα] using hαe
          have hstep_read : (compJSDPDAPDA M).stepRead (q_e, b_e, true) M.initSym a =
              some ((q', propBool (M.accept q'), false), δ') := by
            simp [compJSDPDAPDA, hread]
          have hrun_full : MPRun (compJSDPDAPDA M)
              ((q, propBool (M.accept q), false), γ ++ [M.initSym]) (a :: w)
              ((q_f, b_f, true), stk_f) :=
            hrun_eps.trans (by rw [hstk_eq]; exact MPRun.read hstep_read (by simpa [hδ'] using hrun_w))
          refine ⟨q_f, b_f, stk_f, hrun_full, ?_⟩
          rw [hacc_w, M.cons_mem_langFrom_of_eq heps_eq hread, List.append_nil, hδ']
      | cons X β =>
          rw [hα, List.cons_append] at hstk_eq
          have heps_st := M.epsClose_isStable q (γ ++ [M.initSym])
          rw [hαe, hα, List.cons_append] at heps_st
          have hread_ex : (M.stepRead q_e X a).isSome = true := by
            rcases htot q_e X a with h1 | h2
            · change M.stepEps q_e X = none at heps_st; rw [heps_st] at h1; cases h1
            · exact h2
          rcases Option.isSome_iff_exists.mp hread_ex with ⟨⟨q', δ'⟩, hread⟩
          rcases ih q' (δ' ++ β) with ⟨q_f, b_f, stk_f, hrun_w, hacc_w⟩
          have heps_eq : M.epsClose q (γ ++ [M.initSym]) = (q_e, X :: (β ++ [M.initSym])) := by
            simpa [hα] using hαe
          have hstep_read : (compJSDPDAPDA M).stepRead (q_e, b_e, true) X a =
              some ((q', propBool (M.accept q'), false), δ') := by
            simp [compJSDPDAPDA, hread]
          have hrun_full : MPRun (compJSDPDAPDA M)
              ((q, propBool (M.accept q), false), γ ++ [M.initSym]) (a :: w)
              ((q_f, b_f, true), stk_f) :=
            hrun_eps.trans (by
              rw [hstk_eq]; exact MPRun.read hstep_read (by simpa [List.append_assoc] using hrun_w))
          refine ⟨q_f, b_f, stk_f, hrun_full, ?_⟩
          rw [hacc_w, M.cons_mem_langFrom_of_eq heps_eq hread, List.append_assoc]

/-- `GJLZ24.IsDCFL` is closed under language complement (via totalized `JSDPDA` epsilon-tracking). -/
theorem gjlz24_isDCFL_compl {α : Type} [Fintype α] [DecidableEq α] {L : Language α}
    (hL : GJLZ24.IsDCFL L) : GJLZ24.IsDCFL Lᶜ := by
  rcases gjlz24_isDCFL_to_totalJSDPDA hL with ⟨Q, Γ, hQ, hΓ, hQd, hGd, M, htot, hbot, hML⟩
  let P := compJSDPDAPDA M
  rcases P.toGJLZ24IsDCFL with ⟨Q', Γ', hQ', hΓ', hQd', hGd', P_g, hdet, hP_g⟩
  refine ⟨Q', Γ', hQ', hΓ', hQd', hGd', P_g, hdet, fun w => ?_⟩
  rw [hP_g w]
  change (∃ c_end, MPRun P (P.start, [P.initSym]) w c_end ∧ P.accept c_end.1) ↔ w ∈ Lᶜ
  rcases compJSDPDAPDA_run_iff M htot hbot w M.start [] with ⟨q_e, b_e, stk_e, hrun, hiff⟩
  have hlang : w ∈ L ↔ b_e = true :=
    (hML w).symm.trans (by simpa [JSDPDA.lang] using hiff.symm)
  constructor
  · rintro ⟨c_end, hrun_c, hacc_c⟩
    have hstop_c : P.stepEps c_end.1 c_end.2.head? = none := by
      rcases c_end with ⟨⟨q_c, b_c, st_c⟩, stk_c⟩
      have hst_eq : st_c = true := hacc_c.1
      cases stk_c.head? <;> simp [P, compJSDPDAPDA, hst_eq]
    have hstop_e : P.stepEps (q_e, b_e, true) stk_e.head? = none := by
      cases stk_e.head? <;> simp [P, compJSDPDAPDA]
    have heq := mpRun_det_unique P (fun p => by
      rcases p with ⟨q, b, st⟩; cases st <;> simp [P, compJSDPDAPDA])
      hstop_c hstop_e hrun_c (by simpa [P, compJSDPDAPDA] using hrun)
    rw [heq] at hacc_c
    have hbf : b_e = false := hacc_c.2
    change ¬ (w ∈ L)
    rw [hlang, hbf]; simp
  · intro hw
    refine ⟨((q_e, b_e, true), stk_e), by simpa [P, compJSDPDAPDA] using hrun, ⟨rfl, ?_⟩⟩
    change ¬ (w ∈ L) at hw
    rw [hlang] at hw; cases b_e <;> simp_all

/-! ### `Proposition 4.2`: `DCFL_S ⊆ DCFL` and `L_R ∉ DCFL_S` -/

private abbrev HashSimTrack (K : ℕ) := Option (Bool × Fin (K + 1) × Bool)

private def IsHashPrefix (y : BinWord) : Prop :=
  (∃ m : ℕ, y = List.replicate m 0) ∨
  (∃ m ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ m ∧ y = List.replicate m 0 ++ List.replicate ℓ 1)

private def HashTrackInv (K : ℕ) (tr : HashSimTrack K) (y : BinWord)
    (stk : List (Option Unit)) : Prop :=
  ∃ s : ℕ, stk = List.replicate s (some ()) ++ [none] ∧
    match tr with
    | none => ¬ IsHashPrefix y
    | some (false, buf, nonemp) =>
        ∃ m : ℕ, y = List.replicate m 0 ∧ buf.1 + s = m ∧
          (nonemp = false → s = 0) ∧ (nonemp = true → buf.1 = K ∧ 1 ≤ s)
    | some (true, buf, nonemp) =>
        ∃ m ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ m ∧ y = List.replicate m 0 ++ List.replicate ℓ 1 ∧
          buf.1 + s = m - ℓ ∧
          (nonemp = false → s = 0) ∧ (nonemp = true → buf.1 = K ∧ 1 ≤ s)

private def hashStepBit (K : ℕ) (tr : HashSimTrack K) (X : Option Unit) (b : Fin 2) :
    HashSimTrack K × List (Option Unit) × Bool :=
  match tr with
  | none => (none, [X], false)
  | some (false, buf, _) =>
      if b = 0 then
        if h : buf.1 < K then (some (false, ⟨buf.1 + 1, by omega⟩, false), [X], false)
        else (some (false, buf, true), [some (), X], false)
      else
        match X with
        | some () => (some (true, buf, true), [], true)
        | none =>
            if h : 0 < buf.1 then (some (true, ⟨buf.1 - 1, by omega⟩, false), [none], false)
            else (none, [none], false)
  | some (true, buf, _) =>
      if b = 0 then (none, [X], false)
      else
        match X with
        | some () => (some (true, buf, true), [], true)
        | none =>
            if h : 0 < buf.1 then (some (true, ⟨buf.1 - 1, by omega⟩, false), [none], false)
            else (none, [none], false)

private def hashPeekTrack (K : ℕ) (tr : HashSimTrack K) (nonemp : Bool) : HashSimTrack K :=
  match tr with
  | none => none
  | some (inOne, buf, _) => some (inOne, buf, nonemp)

private noncomputable def hashExtAccept (K : ℕ) (probe : BinWord) : HashSimTrack K → Bool
  | none => false
  | some (false, _, true) => false
  | some (false, buf, false) => propBool (L_hash (List.replicate buf.1 0 ++ probe))
  | some (true, _, true) => false
  | some (true, buf, false) => propBool (probe = List.replicate buf.1 1)

private theorem isHashPrefix_not_cons_zero {m ℓ : ℕ} (h1 : 1 ≤ ℓ) (_ : ℓ ≤ m) :
    ¬ IsHashPrefix (List.replicate m 0 ++ List.replicate ℓ 1 ++ [0]) := by
  rintro (⟨k, hk⟩ | ⟨m', ℓ', _, _, hk⟩)
  · have hmem : (0 : Fin 2) ∈ List.replicate k (0 : Fin 2) := by
      rw [← hk]; simp
    have hmem1 : (1 : Fin 2) ∈ List.replicate m (0 : Fin 2) ++ List.replicate ℓ 1 ++ [0] := by
      simp [show ℓ ≠ 0 by omega]
    rw [hk] at hmem1
    rcases List.mem_replicate.mp hmem1 with ⟨_, h10⟩
    cases h10
  · have hm_eq := congrArg (List.count (0 : Fin 2)) hk
    have h1_eq := congrArg (List.count (1 : Fin 2)) hk
    simp only [List.count_append, List.count_replicate, List.count_singleton] at hm_eq h1_eq
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hne' : (0 : Fin 2) ≠ 1 := by decide
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne, hne'] at hm_eq h1_eq
    have hm' : m' = m + 1 := by omega
    have hℓ' : ℓ' = ℓ := by omega
    subst m'; subst ℓ'
    have hget := congrArg (fun l : BinWord => l[m + ℓ]?) hk
    have hl1 : (List.replicate m (0 : Fin 2) ++ List.replicate ℓ 1 ++ [0])[m + ℓ]? = some 0 := by
      rw [List.append_assoc, List.getElem?_append_right (by simp)]
      simp
    have hr1 : (List.replicate (m + 1) (0 : Fin 2) ++ List.replicate ℓ 1)[m + ℓ]? = some 1 := by
      rw [List.getElem?_append_right (by simp; omega)]
      rw [List.getElem?_replicate]
      simp [show m + ℓ - (m + 1) < ℓ by omega]
    rw [hl1, hr1] at hget; cases hget

private theorem isHashPrefix_not_zero_one_overflow {m : ℕ} :
    ¬ IsHashPrefix (List.replicate m 0 ++ List.replicate (m + 1) 1) := by
  rintro (⟨k, hk⟩ | ⟨m', ℓ', _, hℓm, hk⟩)
  · have hmem : (1 : Fin 2) ∈ List.replicate k (0 : Fin 2) := by
      rw [← hk]; simp
    rcases List.mem_replicate.mp hmem with ⟨_, h⟩; cases h
  · have hm_eq := congrArg (List.count (0 : Fin 2)) hk
    have h1_eq := congrArg (List.count (1 : Fin 2)) hk
    simp only [List.count_append, List.count_replicate, beq_iff_eq] at hm_eq h1_eq
    simp at hm_eq h1_eq
    omega

private theorem isHashPrefix_append_closed {y tail : BinWord} (h : ¬ IsHashPrefix y) :
    ¬ IsHashPrefix (y ++ tail) := by
  induction tail using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton u b ih =>
      intro hpre; apply ih
      rw [← List.append_assoc] at hpre
      rcases hpre with ⟨k, hk⟩ | ⟨m, ℓ, h1, hℓm, hk⟩
      · have hlen := congrArg List.length hk
        simp only [List.length_replicate] at hlen
        rw [List.length_append, List.length_singleton] at hlen
        left; refine ⟨k - 1, ?_⟩
        rw [show k = (k - 1) + 1 by omega, List.replicate_succ'] at hk
        exact (List.append_inj hk (by simp only [List.length_replicate]; omega)).1
      · by_cases hℓ1 : ℓ = 1
        · subst hℓ1
          have hlen := congrArg List.length hk
          simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
          rw [show List.replicate m (0 : Fin 2) ++ List.replicate 1 1 =
            List.replicate m 0 ++ [1] from rfl] at hk
          left; exact ⟨m, (List.append_inj hk
            (by simp only [List.length_append, List.length_replicate]; omega)).1⟩
        · have hlen := congrArg List.length hk
          simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
          have hrep : List.replicate ℓ (1 : Fin 2) = List.replicate (ℓ - 1) 1 ++ [1] := by
            have hsub : ℓ - 1 + 1 = ℓ := by omega
            conv_lhs => rw [← hsub, List.replicate_succ']
          rw [hrep, ← List.append_assoc] at hk
          right; exact ⟨m, ℓ - 1, by omega, by omega,
            (List.append_inj hk (by simp only [List.length_append, List.length_replicate]; omega)).1⟩

private theorem hashStepBit_inv (K : ℕ) {tr : HashSimTrack K} {y : BinWord}
    {s : ℕ} {X : Option Unit} {rest : List (Option Unit)} (b : Fin 2)
    (hstk : X :: rest = List.replicate s (some ()) ++ [none])
    (hinv : HashTrackInv K tr y (X :: rest)) :
    let res := hashStepBit K tr X b
    ∃ s' : ℕ, res.2.1 ++ rest = List.replicate s' (some ()) ++ [none] ∧
      (res.2.2 = false → HashTrackInv K res.1 (y ++ [b]) (res.2.1 ++ rest)) ∧
      (res.2.2 = true →
        ∃ m ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ m ∧ y ++ [b] = List.replicate m 0 ++ List.replicate ℓ 1 ∧
          K + s' = m - ℓ ∧ res.1 = some (true, ⟨K, Nat.lt_succ_self K⟩, true)) := by
  rcases hinv with ⟨s₀, hs₀, htr⟩
  have hs_eq : s₀ = s := by
    have := congrArg List.length (hs₀.symm.trans hstk)
    simp only [List.length_append, List.length_replicate, List.length_singleton] at this
    omega
  subst s₀
  dsimp only
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  rcases tr with _ | ⟨inOne, buf, nonemp⟩
  · refine ⟨s, hstk, fun _ => ⟨s, hstk, isHashPrefix_append_closed htr⟩, fun h => Bool.noConfusion h⟩
  · cases inOne
    · rcases htr with ⟨m, hy, hsum, hf, ht⟩
      by_cases hb0 : b = 0
      · subst hb0
        by_cases hlt : buf.1 < K
        · have hs0 : s = 0 := hf (by
            by_cases hne : nonemp = false
            · exact hne
            · have := ht (Bool.eq_true_of_not_eq_false hne); omega)
          have hstk' : X :: rest = List.replicate 0 (some ()) ++ [none] := by simpa [hs0] using hstk
          unfold hashStepBit; simp only [hlt, ↓reduceIte, ↓reduceDIte]
          refine ⟨0, hstk', fun _ => ⟨0, hstk', m + 1, ?_⟩, fun h => Bool.noConfusion h⟩
          exact ⟨by rw [hy, List.replicate_succ'], by dsimp; omega,
            fun _ => rfl, fun h => Bool.noConfusion h⟩
        · have hbuf_eq : buf.1 = K := by omega
          have hstk' : (some () :: X :: rest) = List.replicate (s + 1) (some ()) ++ [none] := by
            rw [hstk, List.replicate_succ, List.cons_append]
          unfold hashStepBit; simp only [hlt, ↓reduceIte, ↓reduceDIte]
          refine ⟨s + 1, hstk', fun _ => ⟨s + 1, hstk', m + 1, ?_⟩, fun h => Bool.noConfusion h⟩
          exact ⟨by rw [hy, List.replicate_succ'], by omega,
            fun h => Bool.noConfusion h, fun _ => ⟨hbuf_eq, by omega⟩⟩
      · have hb1 : b = 1 := by omega
        subst hb1
        cases X with
        | some u =>
            cases u
            have hs_pos : 1 ≤ s := by
              cases s with | zero => simp at hstk | succ _ => omega
            have hnonemp : nonemp = true := by
              by_contra hne; have := hf (Bool.eq_false_of_not_eq_true hne); omega
            have hbufK : buf.1 = K := (ht hnonemp).1
            have hrest_eq : rest = List.replicate (s - 1) (some ()) ++ [none] := by
              rw [show s = (s - 1) + 1 by omega, List.replicate_succ, List.cons_append,
                List.cons.injEq] at hstk
              exact hstk.2
            unfold hashStepBit; simp only [h10, ↓reduceIte]
            refine ⟨s - 1, hrest_eq, fun h => Bool.noConfusion h, fun _ => ?_⟩
            exact ⟨m, 1, le_rfl, by omega, by rw [hy]; rfl, by omega,
              congrArg (fun x => some (true, x, true)) (Fin.ext hbufK)⟩
        | none =>
            have hs0 : s = 0 := by
              cases s with
              | zero => rfl
              | succ s' =>
                  rw [List.replicate_succ, List.cons_append, List.cons.injEq] at hstk
                  cases hstk.1
            have hstk0 : none :: rest = [none] := by rw [hs0] at hstk; exact hstk
            have hrest0 : rest = [] := by cases hstk0; rfl
            unfold hashStepBit; simp only [h10, ↓reduceIte]
            by_cases hpos : 0 < buf.1
            · simp only [hpos, ↓reduceDIte]
              refine ⟨0, by simp [hrest0], fun _ => ⟨0, by simp [hrest0], m, 1, le_rfl, by omega,
                by rw [hy]; rfl, by dsimp; omega,
                fun _ => rfl, fun h => Bool.noConfusion h⟩, fun h => Bool.noConfusion h⟩
            · have hm0 : m = 0 := by omega
              subst hm0
              simp only [hpos, ↓reduceDIte]
              refine ⟨0, by simp [hrest0], fun _ => ⟨0, by simp [hrest0], ?_⟩,
                fun h => Bool.noConfusion h⟩
              rw [hy]; simp only [List.replicate_zero, List.nil_append]
              rintro (⟨k, hk⟩ | ⟨m', ℓ', h1, hℓm, hk⟩)
              · cases k with | zero => simp at hk | succ k' => simp [List.replicate_succ] at hk
              · have hlen := congrArg List.length hk
                simp only [List.length_singleton, List.length_append, List.length_replicate] at hlen
                omega
    · rcases htr with ⟨m, ℓ, h1, hℓm, hy, hsum, hf, ht⟩
      by_cases hb0 : b = 0
      · subst hb0
        unfold hashStepBit; simp only [↓reduceIte]
        refine ⟨s, hstk, fun _ => ⟨s, hstk, ?_⟩, fun h => Bool.noConfusion h⟩
        rw [hy]; exact isHashPrefix_not_cons_zero h1 hℓm
      · have hb1 : b = 1 := by omega
        subst hb1
        cases X with
        | some u =>
            cases u
            have hs_pos : 1 ≤ s := by
              cases s with | zero => simp at hstk | succ _ => omega
            have hnonemp : nonemp = true := by
              by_contra hne; have := hf (Bool.eq_false_of_not_eq_true hne); omega
            have hbufK : buf.1 = K := (ht hnonemp).1
            have hrest_eq : rest = List.replicate (s - 1) (some ()) ++ [none] := by
              rw [show s = (s - 1) + 1 by omega, List.replicate_succ, List.cons_append,
                List.cons.injEq] at hstk
              exact hstk.2
            unfold hashStepBit; simp only [h10, ↓reduceIte]
            refine ⟨s - 1, hrest_eq, fun h => Bool.noConfusion h, fun _ => ?_⟩
            refine ⟨m, ℓ + 1, by omega, by omega,
              by rw [hy, List.append_assoc, ← List.replicate_succ'], by omega,
              congrArg (fun x => some (true, x, true)) (Fin.ext hbufK)⟩
        | none =>
            have hs0 : s = 0 := by
              cases s with
              | zero => rfl
              | succ s' =>
                  rw [List.replicate_succ, List.cons_append, List.cons.injEq] at hstk
                  cases hstk.1
            have hstk0 : none :: rest = [none] := by rw [hs0] at hstk; exact hstk
            have hrest0 : rest = [] := by cases hstk0; rfl
            unfold hashStepBit; simp only [h10, ↓reduceIte]
            by_cases hpos : 0 < buf.1
            · simp only [hpos, ↓reduceDIte]
              refine ⟨0, by simp [hrest0], fun _ => ⟨0, by simp [hrest0], m, ℓ + 1, by omega,
                by omega, by rw [hy, List.append_assoc, ← List.replicate_succ'],
                by dsimp; omega,
                fun _ => rfl, fun h => Bool.noConfusion h⟩, fun h => Bool.noConfusion h⟩
            · have hmℓ : m = ℓ := by omega
              subst hmℓ
              simp only [hpos, ↓reduceDIte]
              refine ⟨0, by simp [hrest0], fun _ => ⟨0, by simp [hrest0], ?_⟩,
                fun h => Bool.noConfusion h⟩
              rw [hy, List.append_assoc, ← List.replicate_succ']
              exact isHashPrefix_not_zero_one_overflow

private theorem hashExtAccept_eq_propBool {K : ℕ} {tr : HashSimTrack K} {y : BinWord}
    {stk : List (Option Unit)} (hinv : HashTrackInv K tr y stk)
    {probe : BinWord} (hp : probe.length ≤ K) :
    hashExtAccept K probe tr = propBool (L_hash (y ++ probe)) := by
  rw [Bool.eq_iff_iff, propBool_eq_true]
  rcases hinv with ⟨s, _, htr⟩
  rcases tr with _ | ⟨inOne, buf, nonemp⟩
  · simp only [hashExtAccept, Bool.false_eq_true, false_iff]
    intro hmem
    apply isHashPrefix_append_closed htr (tail := probe)
    rcases hmem with ⟨n, hn, heq⟩
    right; exact ⟨n, n, hn, le_rfl, heq⟩
  · cases inOne
    · rcases htr with ⟨m, hy, hsum, hf, ht⟩
      cases nonemp
      · have hs0 : s = 0 := hf rfl
        have hbufm : buf.1 = m := by omega
        simp only [hashExtAccept, propBool_eq_true, hy, hbufm]
      · have hbufK := (ht rfl).1
        have hs1 := (ht rfl).2
        simp only [hashExtAccept, Bool.false_eq_true, false_iff]
        rintro ⟨n, hn, heq⟩
        have h0_le : List.count (0 : Fin 2) (y ++ probe) ≤ List.count (1 : Fin 2) (y ++ probe) := by
          rw [heq]; simp [List.count_append, List.count_replicate]
        have h0_ge : m ≤ List.count (0 : Fin 2) (y ++ probe) := by
          rw [hy, List.count_append, List.count_replicate]; simp
        have h1_le : List.count (1 : Fin 2) (y ++ probe) ≤ probe.length := by
          rw [hy, List.count_append, List.count_replicate]
          simp; exact List.count_le_length
        omega
    · rcases htr with ⟨m, ℓ, h1, hℓm, hy, hsum, hf, ht⟩
      cases nonemp
      · have hs0 : s = 0 := hf rfl
        have hbufm : buf.1 = m - ℓ := by omega
        simp only [hashExtAccept, propBool_eq_true, hbufm]
        constructor
        · intro hpr
          refine ⟨m, by omega, ?_⟩
          rw [hy, hpr, List.append_assoc, ← List.replicate_add, show ℓ + (m - ℓ) = m by omega]
        · rintro ⟨n, hn, heq⟩
          rw [hy, List.append_assoc] at heq
          have hm_ge_n : n ≤ m := by
            by_contra hlt
            have hget := congrArg (fun l : BinWord => l[m]?) heq
            have hl : (List.replicate m (0 : Fin 2) ++ (List.replicate ℓ 1 ++ probe))[m]? = some 1 := by
              rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
              simp [show 0 < ℓ by omega]
            have hr : (List.replicate n (0 : Fin 2) ++ List.replicate n 1)[m]? = some 0 := by
              rw [List.getElem?_append_left (by simp; omega)]
              simp [show m < n by omega]
            rw [hl, hr] at hget; cases hget
          have hcount0 := congrArg (List.count (0 : Fin 2)) heq
          have hcount1 := congrArg (List.count (1 : Fin 2)) heq
          simp only [List.count_append, List.count_replicate, beq_iff_eq] at hcount0 hcount1
          simp at hcount0 hcount1
          have hlen_p : probe.length = m - ℓ := by
            have hl := congrArg List.length heq
            simp only [List.length_append, List.length_replicate] at hl; omega
          have hc1_p : probe.count 1 = probe.length := by omega
          exact List.eq_replicate_iff.mpr ⟨hlen_p, fun b hb => by
            by_contra hne
            have hb0 : b = 0 := by omega
            subst hb0
            have hc0 : 1 ≤ probe.count 0 := List.count_pos_iff.mpr hb
            have hsum_all : ∀ w : BinWord, w.count 0 + w.count 1 ≤ w.length := fun w => by
              induction w with
              | nil => simp
              | cons c cs ih =>
                  rcases show c = 0 ∨ c = 1 by omega with rfl | rfl <;> simp <;> omega
            have hsum_le := hsum_all probe
            omega⟩
      · have hbufK := (ht rfl).1
        have hs1 := (ht rfl).2
        simp only [hashExtAccept, Bool.false_eq_true, false_iff]
        rintro ⟨n, hn, heq⟩
        rw [hy, List.append_assoc] at heq
        have hm_ge_n : n ≤ m := by
          by_contra hlt
          have hget := congrArg (fun l : BinWord => l[m]?) heq
          have hl : (List.replicate m (0 : Fin 2) ++ (List.replicate ℓ 1 ++ probe))[m]? = some 1 := by
            rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
            simp [show 0 < ℓ by omega]
          have hr : (List.replicate n (0 : Fin 2) ++ List.replicate n 1)[m]? = some 0 := by
            rw [List.getElem?_append_left (by simp; omega)]
            simp [show m < n by omega]
          rw [hl, hr] at hget; cases hget
        have hcount0 := congrArg (List.count (0 : Fin 2)) heq
        have hcount1 := congrArg (List.count (1 : Fin 2)) heq
        simp only [List.count_append, List.count_replicate, beq_iff_eq] at hcount0 hcount1
        simp at hcount0 hcount1
        have h1_p : probe.count 1 ≤ probe.length := List.count_le_length
        omega

private noncomputable def hashSimPDA {S α : Type} {k : ℕ}
    (R : TotalMealyTTReducer S α (Fin 2) k) (K M_out : ℕ)
    (_hK : ∀ q i, (R.queries q i).length ≤ K)
    (hM : ∀ q a, (R.mach.out q a).length ≤ M_out) :
    MultiPushPDA (S × HashSimTrack K × Option (S × α × Fin (M_out + 1) × Bool)) α (Option Unit) where
  start := (R.start, some (false, 0, false), none)
  initSym := none
  accept := fun ⟨q, tr, pend⟩ =>
    pend = none ∧ R.truthTable q (fun i => hashExtAccept K (R.queries q i) tr) = true
  stepEps := fun ⟨q, tr, pend⟩ top => match pend, top with
    | none, _ => none
    | some _, none => none
    | some (q_p, a_p, idx, true), some X =>
        let nonemp := match X with | none => false | some () => true
        some ((q, hashPeekTrack K tr nonemp, some (q_p, a_p, idx, false)), [X])
    | some (q_p, a_p, idx, false), some X =>
        let out := R.mach.out q_p a_p
        if h : idx.1 < out.length then
          have hlen : out.length ≤ M_out := hM q_p a_p
          let res := hashStepBit K tr X (out[idx.1])
          some ((q, res.1, some (q_p, a_p, ⟨idx.1 + 1, by omega⟩, res.2.2)), res.2.1)
        else
          some ((q, tr, none), [X])
  stepRead := fun ⟨q, tr, pend⟩ X a => match pend with
    | some _ => none
    | none => some ((R.mach.step q a, tr, some (q, a, 0, false)), [X])
  eps_bot_empty := fun ⟨_, _, pend⟩ _ _ h => by
    cases pend <;> simp at h
  det_mutex := fun ⟨_, _, pend⟩ _ _ h => by
    cases pend <;> simp at h ⊢

private theorem hashSimPDA_flush {S α : Type} {k : ℕ}
    (R : TotalMealyTTReducer S α (Fin 2) k) (K M_out : ℕ)
    (hK : ∀ q i, (R.queries q i).length ≤ K)
    (hM : ∀ q a, (R.mach.out q a).length ≤ M_out)
    (q q_p : S) (a_p : α) :
    ∀ (n idx : ℕ) (hle : idx ≤ (R.mach.out q_p a_p).length)
      (hn : n = (R.mach.out q_p a_p).length - idx)
      (tr : HashSimTrack K) (y : BinWord) (s : ℕ),
      HashTrackInv K tr y (List.replicate s (some ()) ++ [none]) →
      ∃ (tr' : HashSimTrack K) (s' : ℕ),
        MPRun (hashSimPDA R K M_out hK hM)
          ((q, tr, some (q_p, a_p, ⟨idx, by have := hM q_p a_p; omega⟩, false)),
            List.replicate s (some ()) ++ [none])
          [] ((q, tr', none), List.replicate s' (some ()) ++ [none]) ∧
        HashTrackInv K tr' (y ++ (R.mach.out q_p a_p).drop idx)
          (List.replicate s' (some ()) ++ [none]) := by
  intro n
  induction n with
  | zero =>
      intro idx hle hn tr y s hinv
      have hidx_eq : idx = (R.mach.out q_p a_p).length := by omega
      have hdrop : (R.mach.out q_p a_p).drop idx = [] := by simp [hidx_eq]
      rw [hdrop, List.append_nil]
      refine ⟨tr, s, ?_, hinv⟩
      cases s with
      | zero =>
          exact MPRun.epsCons (γ := [none])
            (by simp [hashSimPDA, hidx_eq])
            (MPRun.refl ((q, tr, none), [none]))
      | succ s₀ =>
          exact MPRun.epsCons (γ := [some ()])
            (by simp [hashSimPDA, hidx_eq])
            (MPRun.refl ((q, tr, none), some () :: List.replicate s₀ (some ()) ++ [none]))
  | succ n ih =>
      intro idx hle hn tr y s hinv
      have hlt : idx < (R.mach.out q_p a_p).length := by omega
      have hlen := hM q_p a_p
      have hdrop : (R.mach.out q_p a_p).drop idx =
          (R.mach.out q_p a_p)[idx] :: (R.mach.out q_p a_p).drop (idx + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, show y ++ (R.mach.out q_p a_p)[idx] :: (R.mach.out q_p a_p).drop (idx + 1) =
        (y ++ [(R.mach.out q_p a_p)[idx]]) ++ (R.mach.out q_p a_p).drop (idx + 1) from by simp]
      cases hstk_hd : (List.replicate s (some ()) ++ [none] : List (Option Unit)) with
      | nil => exact absurd (congrArg List.length hstk_hd) (by simp)
      | cons X rest =>
          have hbit := hashStepBit_inv K ((R.mach.out q_p a_p)[idx]) hstk_hd.symm
            (by rw [← hstk_hd]; exact hinv)
          rcases hbit with ⟨s₁, hstk₁, hf₁, ht₁⟩
          have hstep1 : (hashSimPDA R K M_out hK hM).stepEps
              (q, tr, some (q_p, a_p, ⟨idx, by omega⟩, false)) (some X) =
              some ((q, (hashStepBit K tr X ((R.mach.out q_p a_p)[idx])).1,
                some (q_p, a_p, ⟨idx + 1, by omega⟩,
                  (hashStepBit K tr X ((R.mach.out q_p a_p)[idx])).2.2)),
                (hashStepBit K tr X ((R.mach.out q_p a_p)[idx])).2.1) := by
            simp [hashSimPDA, hlt]
          by_cases hnp : (hashStepBit K tr X ((R.mach.out q_p a_p)[idx])).2.2 = false
          · rcases ih (idx + 1) (by omega) (by omega)
                (hashStepBit K tr X ((R.mach.out q_p a_p)[idx])).1
                (y ++ [(R.mach.out q_p a_p)[idx]]) s₁ (by rw [← hstk₁]; exact hf₁ hnp) with
              ⟨tr', s', hrun_rest, hinv'⟩
            refine ⟨tr', s', MPRun.epsCons hstep1 ?_, hinv'⟩
            simpa [hnp, hstk₁] using hrun_rest
          · have hnp_t : (hashStepBit K tr X ((R.mach.out q_p a_p)[idx])).2.2 = true :=
              Bool.eq_true_of_not_eq_false hnp
            rcases ht₁ hnp_t with ⟨m, ℓ, h1, hℓm, hyb, hsum, htr_eq⟩
            by_cases hs1 : s₁ = 0
            · have hinv_peek : HashTrackInv K
                  (hashPeekTrack K (hashStepBit K tr X ((R.mach.out q_p a_p)[idx])).1 false)
                  (y ++ [(R.mach.out q_p a_p)[idx]]) (List.replicate 0 (some ()) ++ [none]) := by
                refine ⟨0, rfl, ?_⟩
                rw [htr_eq]
                exact ⟨m, ℓ, h1, hℓm, hyb, by dsimp; omega,
                  fun _ => rfl, fun h => Bool.noConfusion h⟩
              rcases ih (idx + 1) (by omega) (by omega) _ (y ++ [(R.mach.out q_p a_p)[idx]])
                  0 hinv_peek with ⟨tr', s', hrun_rest, hinv'⟩
              refine ⟨tr', s', MPRun.epsCons hstep1 ?_, hinv'⟩
              rw [hnp_t, hstk₁, hs1]
              exact MPRun.epsCons (γ := [none]) (by simp [hashSimPDA]) hrun_rest
            · rcases Nat.exists_eq_succ_of_ne_zero hs1 with ⟨s₂, hs1_eq⟩
              have hinv_peek : HashTrackInv K
                  (hashPeekTrack K (hashStepBit K tr X ((R.mach.out q_p a_p)[idx])).1 true)
                  (y ++ [(R.mach.out q_p a_p)[idx]])
                  (List.replicate (s₂ + 1) (some ()) ++ [none]) := by
                refine ⟨s₂ + 1, rfl, ?_⟩
                rw [htr_eq]
                exact ⟨m, ℓ, h1, hℓm, hyb, by dsimp; omega,
                  fun h => Bool.noConfusion h, fun _ => ⟨rfl, by omega⟩⟩
              rcases ih (idx + 1) (by omega) (by omega) _ (y ++ [(R.mach.out q_p a_p)[idx]])
                  (s₂ + 1) hinv_peek with ⟨tr', s', hrun_rest, hinv'⟩
              refine ⟨tr', s', MPRun.epsCons hstep1 ?_, hinv'⟩
              rw [hnp_t, hstk₁, hs1_eq]
              exact MPRun.epsCons (γ := [some ()]) (by simp [hashSimPDA]) hrun_rest

/-- `Proposition 4.2(a)`: Every language in `DCFL_S` (`L ≤_tt^A L_#`) belongs to `GJLZ24.IsDCFL`. -/
theorem isDCFLSimple_implies_gjlz24_isDCFL {α : Type} [Fintype α] [DecidableEq α]
    {L : Language α} (hL : IsDCFLSimple L) : GJLZ24.IsDCFL L := by
  rcases hL with ⟨S, k, hFS, hDS, R, hR⟩
  let _ := hFS; let _ := hDS
  let K := Finset.univ.sup (fun p : S × Fin k => (R.queries p.1 p.2).length)
  let M_out := Finset.univ.sup (fun p : S × α => (R.mach.out p.1 p.2).length)
  have hK : ∀ q i, (R.queries q i).length ≤ K := fun q i =>
    Finset.le_sup (f := fun p : S × Fin k => (R.queries p.1 p.2).length) (Finset.mem_univ (q, i))
  have hM : ∀ q a, (R.mach.out q a).length ≤ M_out := fun q a =>
    Finset.le_sup (f := fun p : S × α => (R.mach.out p.1 p.2).length) (Finset.mem_univ (q, a))
  let P := hashSimPDA R K M_out hK hM
  have hsim_w : ∀ (w : List α) (q : S) (tr : HashSimTrack K) (y : BinWord) (s : ℕ),
      HashTrackInv K tr y (List.replicate s (some ()) ++ [none]) →
      ∃ (tr' : HashSimTrack K) (s' : ℕ),
        MPRun P ((q, tr, none), List.replicate s (some ()) ++ [none]) w
          ((R.mach.run q w, tr', none), List.replicate s' (some ()) ++ [none]) ∧
        HashTrackInv K tr' (y ++ (R.mach.outTrace q w).flatten)
          (List.replicate s' (some ()) ++ [none]) := by
    intro w
    induction w with
    | nil =>
        intro q tr y s hinv
        exact ⟨tr, s, MPRun.refl _, by simpa using hinv⟩
    | cons a w ih =>
        intro q tr y s hinv
        rcases hashSimPDA_flush R K M_out hK hM (R.mach.step q a) q a
            (R.mach.out q a).length 0 (Nat.zero_le _) (by simp) tr y s hinv with
          ⟨tr₁, s₁, hflush, hinv₁⟩
        rcases ih (R.mach.step q a) tr₁ (y ++ R.mach.out q a) s₁ (by simpa using hinv₁) with
          ⟨tr₂, s₂, hrest, hinv₂⟩
        refine ⟨tr₂, s₂, ?_, ?_⟩
        · cases s with
          | zero =>
              refine MPRun.read (γ := [none]) (by simp [P, hashSimPDA]; rfl) ?_
              simpa [P, Fin.ext_iff] using hflush.trans hrest
          | succ s₀ =>
              refine MPRun.read (γ := [some ()]) (by simp [P, hashSimPDA]; rfl) ?_
              simpa [P, Fin.ext_iff, List.replicate_succ] using hflush.trans hrest
        · simpa [MealyMach.outTrace_cons, List.flatten_cons, List.append_assoc] using hinv₂
  rcases P.toGJLZ24IsDCFL with ⟨Q', Γ', hQ', hΓ', hQd', hGd', P_g, hdet, hP_g⟩
  refine ⟨Q', Γ', hQ', hΓ', hQd', hGd', P_g, hdet, fun w => ?_⟩
  rw [hP_g w, hR w]
  change (∃ c_end, MPRun P (P.start, [P.initSym]) w c_end ∧ P.accept c_end.1) ↔
    R.AcceptsVia L_hash w
  have hinv₀ : HashTrackInv K (some (false, 0, false)) []
      (List.replicate 0 (some ()) ++ [none]) :=
    ⟨0, rfl, 0, rfl, rfl, fun _ => rfl, fun h => by cases h⟩
  rcases hsim_w w R.start (some (false, 0, false)) [] 0 hinv₀ with ⟨tr', s', hrun', hinv'⟩
  have hacc_iff : P.accept (R.mach.run R.start w, tr', none) ↔ R.AcceptsVia L_hash w := by
    simp only [P, hashSimPDA, TotalMealyTTReducer.AcceptsVia, true_and]
    have hfun : (fun i => hashExtAccept K (R.queries (R.mach.run R.start w) i) tr') =
        (fun i => propBool (L_hash ((R.mach.outTrace R.start w).flatten ++
          R.queries (R.mach.run R.start w) i))) := by
      funext i
      exact hashExtAccept_eq_propBool (by simpa using hinv') (hK _ i)
    rw [hfun]
  constructor
  · rintro ⟨c_end, hrun_c, hacc_c⟩
    have hpend : c_end.1.2.2 = none := hacc_c.1
    have hstop_c : P.stepEps c_end.1 c_end.2.head? = none := by
      rcases c_end with ⟨⟨qc, tc, pc⟩, sc⟩; rw [show pc = none from hpend]
      cases sc.head? <;> simp [P, hashSimPDA]
    have hstop' : P.stepEps (R.mach.run R.start w, tr', none)
        (List.replicate s' (some ()) ++ [none]).head? = none := by
      cases (List.replicate s' (some ()) ++ [none]).head? <;> simp [P, hashSimPDA]
    have heq := mpRun_det_unique P (fun ⟨q, t, p⟩ => by cases p <;> simp [P, hashSimPDA])
      hstop_c hstop' hrun_c (by simpa [P, hashSimPDA] using hrun')
    rw [heq] at hacc_c; exact hacc_iff.mp hacc_c
  · intro hacc
    exact ⟨((R.mach.run R.start w, tr', none), List.replicate s' (some ()) ++ [none]),
      by simpa [P, hashSimPDA] using hrun', hacc_iff.mpr hacc⟩

/-- Exact canonical word `0^m 1^ℓ` (`ℓ ≤ m`) used in `Proposition 4.2` to classify
`L_hash`-live prefix outputs of length `≤ M`. -/
def ExactHashPair (m ℓ : ℕ) (_ : ℓ ≤ m) : BinWord :=
  List.replicate m 0 ++ List.replicate ℓ 1

/-- Quotient of `BinWord` outputs of length `≤ M` modulo `L_hash`-suffix equivalence:
either `dead` (cannot be extended to `L_hash`) or `pair m ℓ` (`ℓ ≤ m ≤ M`). -/
inductive HashPrefixClass (M : ℕ) where
  -- Output word is already outside `0^* 1^*` with `#1 ≤ #0`, so no suffix enters `L_hash`.
  | dead : HashPrefixClass M
  -- Live prefix `0^m 1^ℓ` with `ℓ ≤ m ≤ M`.
  | pair (m ℓ : ℕ) (hm : m ≤ M) (hℓ : ℓ ≤ m) : HashPrefixClass M
  deriving DecidableEq

/-- Exact triangular count `(M + 1) * (M + 2) / 2` of live pairs `(m, ℓ)` with `0 ≤ ℓ ≤ m ≤ M`. -/
def hashPrefixPairCount (M : ℕ) : ℕ :=
  (M + 1) * (M + 2) / 2

private def sigmaTriEquiv (M : ℕ) :
    (Σ m : Fin (M + 2), Fin (m.1 + 1)) ≃ (Σ m : Fin (M + 1), Fin (m.1 + 1)) ⊕ Fin (M + 2) where
  toFun p :=
    if h : p.1.1 < M + 1 then Sum.inl ⟨⟨p.1.1, h⟩, p.2⟩
    else Sum.inr ⟨p.2.1, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun
    | Sum.inl p => ⟨⟨p.1.1, by omega⟩, p.2⟩
    | Sum.inr k => ⟨⟨M + 1, Nat.lt_succ_self _⟩, k⟩
  left_inv p := by
    rcases p with ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    dsimp only; split_ifs with h
    · rfl
    · have : m = M + 1 := by omega
      subst this; rfl
  right_inv x := by
    rcases x with ⟨⟨m, hm⟩, k⟩ | k
    · dsimp only; simp [hm]
    · simp

private theorem card_sigma_tri (M : ℕ) :
    Fintype.card (Σ m : Fin (M + 1), Fin (m.1 + 1)) = (M + 1) * (M + 2) / 2 := by
  induction M with
  | zero => decide
  | succ M ih =>
      rw [Fintype.card_congr (sigmaTriEquiv M), Fintype.card_sum, Fintype.card_fin, ih]
      have hdiv : 2 ∣ (M + 1) * (M + 2) := by
        rcases Nat.even_or_odd (M + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (M + 2), by rw [hk]; ring⟩
        · have hM2 : M + 2 = 2 * (k + 1) := by omega
          exact ⟨(M + 1) * (k + 1), by rw [hM2]; ring⟩
      rcases hdiv with ⟨q, hq⟩
      rw [hq, Nat.mul_div_right _ (by omega)]
      have h2 : (M + 1 + 1) * (M + 1 + 2) = 2 * (q + (M + 2)) := by
        calc (M + 1 + 1) * (M + 1 + 2) = (M + 1) * (M + 2) + 2 * (M + 2) := by ring
        _ = 2 * q + 2 * (M + 2) := by rw [hq]
        _ = 2 * (q + (M + 2)) := by ring
      rw [h2, Nat.mul_div_right _ (by omega)]

private def hashPrefixClassEquiv (M : ℕ) :
    HashPrefixClass M ≃ Unit ⊕ Σ m : Fin (M + 1), Fin (m.1 + 1) where
  toFun
    | .dead => Sum.inl ()
    | .pair m ℓ hm hℓ => Sum.inr ⟨⟨m, Nat.lt_succ_of_le hm⟩, ⟨ℓ, Nat.lt_succ_of_le hℓ⟩⟩
  invFun
    | Sum.inl () => .dead
    | Sum.inr ⟨m, ℓ⟩ => .pair m.1 ℓ.1 (by have := m.isLt; omega) (by have := ℓ.isLt; omega)
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟨m, hm⟩, ⟨ℓ, hℓ⟩⟩ <;> rfl

/-- Exact quadratic cardinality of `HashPrefixClass M`: `1 + (M + 1) * (M + 2) / 2`. -/
theorem hashPrefixClass_card (M : ℕ) :
    @Fintype.card (HashPrefixClass M) (Fintype.ofEquiv _ (hashPrefixClassEquiv M).symm) =
      1 + hashPrefixPairCount M := by
  let inst : Fintype (HashPrefixClass M) := Fintype.ofEquiv _ (hashPrefixClassEquiv M).symm
  change Fintype.card (HashPrefixClass M) = 1 + (M + 1) * (M + 2) / 2
  rw [Fintype.card_congr (hashPrefixClassEquiv M), Fintype.card_sum, Fintype.card_unit,
    card_sigma_tri]

private noncomputable def hashPrefixClassify (M : ℕ) (y : BinWord) (hy : y.length ≤ M) :
    HashPrefixClass M :=
  let _ := Classical.propDecidable
  if h : ∃ m ℓ : ℕ, ∃ hℓ : ℓ ≤ m, y = ExactHashPair m ℓ hℓ then
    let m := Classical.choose h
    let ℓ := Classical.choose (Classical.choose_spec h)
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    have hℓ : ℓ ≤ m := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    have hm : m ≤ M := by
      have hlen := congrArg List.length hspec
      change y.length = (ExactHashPair m ℓ hℓ).length at hlen
      rw [ExactHashPair, List.length_append, List.length_replicate, List.length_replicate] at hlen
      exact Nat.le_trans (Nat.le_add_right m ℓ) (hlen ▸ hy)
    .pair m ℓ hm hℓ
  else .dead

private theorem hashPrefixClassify_eq_sound {M : ℕ} {y₁ y₂ : BinWord}
    (h1 : y₁.length ≤ M) (h2 : y₂.length ≤ M)
    (heq : hashPrefixClassify M y₁ h1 = hashPrefixClassify M y₂ h2) :
    y₁ = y₂ ∨ (¬ IsHashPrefix y₁ ∧ ¬ IsHashPrefix y₂) := by
  classical
  have hc : ∀ (y : BinWord) (hy : y.length ≤ M),
      (∃ m ℓ : ℕ, ∃ (hℓ : ℓ ≤ m) (hm : m ≤ M),
        hashPrefixClassify M y hy = .pair m ℓ hm hℓ ∧ y = ExactHashPair m ℓ hℓ) ∨
      (hashPrefixClassify M y hy = .dead ∧ ¬ IsHashPrefix y) := by
    intro y hy
    simp only [hashPrefixClassify]
    split_ifs with h
    · left
      let m := Classical.choose h
      let ℓ := Classical.choose (Classical.choose_spec h)
      let hℓ : ℓ ≤ m := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      have hm : m ≤ M := by
        have hlen := congrArg List.length hspec
        change y.length = (ExactHashPair m ℓ hℓ).length at hlen
        rw [ExactHashPair, List.length_append, List.length_replicate, List.length_replicate] at hlen
        exact Nat.le_trans (Nat.le_add_right m ℓ) (hlen ▸ hy)
      exact ⟨m, ℓ, hℓ, hm, rfl, hspec⟩
    · right; refine ⟨rfl, ?_⟩
      rintro (⟨m, hy_eq⟩ | ⟨m, ℓ, _, hℓm, hy_eq⟩)
      · exact h ⟨m, 0, Nat.zero_le m, by simpa [ExactHashPair] using hy_eq⟩
      · exact h ⟨m, ℓ, hℓm, hy_eq⟩
  rcases hc y₁ h1 with ⟨m₁, ℓ₁, hℓ₁, hm₁, hcls₁, hy₁⟩ | ⟨hcls₁, hnd₁⟩
  · rcases hc y₂ h2 with ⟨m₂, ℓ₂, hℓ₂, hm₂, hcls₂, hy₂⟩ | ⟨hcls₂, _⟩
    · rw [hcls₁, hcls₂] at heq; cases heq; left; exact hy₁.trans hy₂.symm
    · rw [hcls₁, hcls₂] at heq; cases heq
  · rcases hc y₂ h2 with ⟨m₂, ℓ₂, hℓ₂, hm₂, hcls₂, hy₂⟩ | ⟨_, hnd₂⟩
    · rw [hcls₁, hcls₂] at heq; cases heq
    · right; exact ⟨hnd₁, hnd₂⟩

private theorem exp_beats_quad (A : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ A * (N + 1) ^ 2 < 2 ^ N := by
  have hpow_sq : ∀ k : ℕ, (k + 5) ^ 2 < 2 ^ (k + 5) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have hk : (k + 1 + 5) ^ 2 < 2 * (k + 5) ^ 2 := by
          have : 2 * (k + 5) ^ 2 = (k + 1 + 5) ^ 2 + (k ^ 2 + 8 * k + 14) := by ring
          omega
        calc (k + 1 + 5) ^ 2 < 2 * (k + 5) ^ 2 := hk
        _ < 2 * 2 ^ (k + 5) := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 2 ^ (k + 1 + 5) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  let m := max 10 (9 * A + 1)
  have hm5 : 5 ≤ m := by omega
  have h1 : m ^ 2 < 2 ^ m := by
    simpa [show m - 5 + 5 = m by omega] using hpow_sq (m - 5)
  refine ⟨2 * m, by omega, ?_⟩
  have hle1 : (2 * m + 1) ^ 2 ≤ 9 * m ^ 2 := by nlinarith
  have h12 : A * (2 * m + 1) ^ 2 ≤ A * (9 * m ^ 2) := Nat.mul_le_mul_left A hle1
  have h23 : A * (9 * m ^ 2) < m ^ 3 := by
    have : 9 * A < m := by omega
    calc A * (9 * m ^ 2) = (9 * A) * m ^ 2 := by ring
    _ < m * m ^ 2 := Nat.mul_lt_mul_of_pos_right this (by positivity)
    _ = m ^ 3 := by ring
  have h34 : m ^ 3 < m ^ 4 := by
    have : 1 < m := by omega
    calc m ^ 3 = 1 * m ^ 3 := (Nat.one_mul _).symm
    _ < m * m ^ 3 := Nat.mul_lt_mul_of_pos_right this (by positivity)
    _ = m ^ 4 := by ring
  have h4pow : m ^ 4 < 2 ^ (2 * m) := by
    have : (m ^ 2) ^ 2 < (2 ^ m) ^ 2 := Nat.pow_lt_pow_left h1 (by omega)
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
    _ < (2 ^ m) ^ 2 := this
    _ = 2 ^ (2 * m) := by rw [← Nat.pow_mul]; ring_nf
  omega

/-- `Proposition 4.2(b)`: `L_R = { w 2 w^R | w ∈ {0, 1}^* }` does not belong to `DCFL_S`
(via the `2^N` binary prefix separation vs quadratic `|S| · (1 + (CN+1)(CN+2)/2)` bound). -/
theorem L_R_not_isDCFLSimple : ¬ IsDCFLSimple L_R := by
  rintro ⟨S, k, hFS, hDS, R, hR⟩
  let _ := hFS; let _ := hDS
  let C := Finset.univ.sup (fun p : S × Fin 3 => (R.mach.out p.1 p.2).length)
  have hC : ∀ s a, (R.mach.out s a).length ≤ C := fun s a =>
    Finset.le_sup (f := fun p : S × Fin 3 => (R.mach.out p.1 p.2).length) (Finset.mem_univ (s, a))
  have hout_le : ∀ (s : S) (w : List (Fin 3)),
      (R.mach.outTrace s w).flatten.length ≤ C * w.length := by
    intro s w
    induction w generalizing s with
    | nil => simp [MealyMach.outTrace]
    | cons a u ih =>
        simp only [MealyMach.outTrace_cons, List.flatten_cons, List.length_append,
          List.length_cons]
        have h1 := hC s a
        have h2 := ih (R.mach.step s a)
        calc (R.mach.out s a).length + (R.mach.outTrace (R.mach.step s a) u).flatten.length
            ≤ C + C * u.length := Nat.add_le_add h1 h2
        _ = C * (u.length + 1) := by ring
  let A_coef := Fintype.card S * (C + 2) ^ 2
  rcases exp_beats_quad A_coef with ⟨N, hN1, hN_lt⟩
  let _ : Fintype (HashPrefixClass (C * N)) :=
    Fintype.ofEquiv _ (hashPrefixClassEquiv (C * N)).symm
  let enc : (Fin N → Fin 2) → S × HashPrefixClass (C * N) := fun f =>
    let w := (List.ofFn f).map Fin.castSucc
    have hw_len : w.length = N := by simp [w]
    have hy_len : (R.mach.outTrace R.start w).flatten.length ≤ C * N :=
      hw_len ▸ hout_le R.start w
    (R.mach.run R.start w, hashPrefixClassify (C * N) _ hy_len)
  have hcard_lt : Fintype.card (S × HashPrefixClass (C * N)) < Fintype.card (Fin N → Fin 2) := by
    rw [Fintype.card_prod, hashPrefixClass_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    have htri : 1 + hashPrefixPairCount (C * N) ≤ (C + 2) ^ 2 * (N + 1) ^ 2 := by
      simp only [hashPrefixPairCount]
      have hdiv : (C * N + 1) * (C * N + 2) / 2 ≤ (C * N + 1) * (C * N + 2) := Nat.div_le_self _ _
      have hexp : 1 + (C * N + 1) * (C * N + 2) ≤ (C + 2) ^ 2 * (N + 1) ^ 2 := by
        have hge : C * N + 3 ≤ (C + 2) * (N + 1) := by
          have : (C + 2) * (N + 1) = C * N + C + 2 * N + 2 := by ring
          omega
        have hsq : (C * N + 3) * (C * N + 3) ≤ ((C + 2) * (N + 1)) * ((C + 2) * (N + 1)) :=
          Nat.mul_le_mul hge hge
        have hdiff : 1 + (C * N + 1) * (C * N + 2) ≤ (C * N + 3) * (C * N + 3) := by
          have : (C * N + 3) * (C * N + 3) =
              (1 + (C * N + 1) * (C * N + 2)) + (3 * (C * N) + 6) := by ring
          omega
        calc 1 + (C * N + 1) * (C * N + 2) ≤ (C * N + 3) * (C * N + 3) := hdiff
        _ ≤ ((C + 2) * (N + 1)) * ((C + 2) * (N + 1)) := hsq
        _ = (C + 2) ^ 2 * (N + 1) ^ 2 := by ring
      omega
    have hmul : Fintype.card S * (1 + hashPrefixPairCount (C * N)) ≤
        A_coef * (N + 1) ^ 2 := by
      calc Fintype.card S * (1 + hashPrefixPairCount (C * N))
          ≤ Fintype.card S * ((C + 2) ^ 2 * (N + 1) ^ 2) := Nat.mul_le_mul_left _ htri
      _ = A_coef * (N + 1) ^ 2 := by simp only [A_coef]; ring
    exact lt_of_le_of_lt hmul hN_lt
  rcases Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt with ⟨f₁, f₂, hne, heq⟩
  let u₁ : BinWord := List.ofFn f₁
  let u₂ : BinWord := List.ofFn f₂
  have hu_ne : u₁ ≠ u₂ := fun h => hne (funext fun i => by
    have := congrArg (fun l : BinWord => l[i.1]?) h
    simpa [u₁, u₂] using this)
  let w₁ : List (Fin 3) := u₁.map Fin.castSucc
  let w₂ : List (Fin 3) := u₂.map Fin.castSucc
  let suf : List (Fin 3) := [2] ++ u₁.reverse.map Fin.castSucc
  have hst_eq : R.mach.run R.start w₁ = R.mach.run R.start w₂ := congrArg Prod.fst heq
  have hcls_eq : hashPrefixClassify (C * N) (R.mach.outTrace R.start w₁).flatten
      (by simpa [w₁, u₁] using hout_le R.start w₁) =
      hashPrefixClassify (C * N) (R.mach.outTrace R.start w₂).flatten
      (by simpa [w₂, u₂] using hout_le R.start w₂) := congrArg Prod.snd heq
  have hy_rel := hashPrefixClassify_eq_sound _ _ hcls_eq
  have hacc_eq : R.AcceptsVia L_hash (w₁ ++ suf) ↔ R.AcceptsVia L_hash (w₂ ++ suf) := by
    simp only [TotalMealyTTReducer.AcceptsVia, MealyMach.run_append, MealyMach.outTrace_append,
      List.flatten_append, hst_eq]
    rcases hy_rel with hy_eq | ⟨hnd₁, hnd₂⟩
    · rw [hy_eq]
    · have hfalse : ∀ (y : BinWord) (hnd : ¬ IsHashPrefix y) (s_out p : BinWord),
          L_hash (y ++ (s_out ++ p)) ↔ False := by
        intro y hnd s_out p
        simp only [iff_false]; intro hmem
        apply isHashPrefix_append_closed (isHashPrefix_append_closed hnd (tail := s_out)) (tail := p)
        rcases hmem with ⟨n, hn, hn_eq⟩
        right; exact ⟨n, n, hn, le_rfl, by simpa [List.append_assoc] using hn_eq⟩
      have hvec : (fun i => propBool (L_hash ((R.mach.outTrace R.start w₁).flatten ++
            (R.mach.outTrace (R.mach.run R.start w₂) suf).flatten ++
            R.queries (R.mach.run (R.mach.run R.start w₂) suf) i))) =
          (fun i => propBool (L_hash ((R.mach.outTrace R.start w₂).flatten ++
            (R.mach.outTrace (R.mach.run R.start w₂) suf).flatten ++
            R.queries (R.mach.run (R.mach.run R.start w₂) suf) i))) := by
        funext i
        rw [Bool.eq_iff_iff, propBool_eq_true, propBool_eq_true]
        simp only [List.append_assoc]
        exact (hfalse _ hnd₁ _ _).trans (hfalse _ hnd₂ _ _).symm
      rw [hvec]
  have h1_in : L_R (w₁ ++ suf) := ⟨u₁, by simp [w₁, suf, List.append_assoc]⟩
  have h2_in : L_R (w₂ ++ suf) := (hR (w₂ ++ suf)).mpr (hacc_eq.mp ((hR (w₁ ++ suf)).mp h1_in))
  rcases h2_in with ⟨v, hv⟩
  have hv_split : ∀ (a b c d : BinWord),
      a.map Fin.castSucc ++ [2] ++ b.map Fin.castSucc =
      c.map Fin.castSucc ++ [2] ++ d.map Fin.castSucc → a = c ∧ b = d := by
    intro a b c d heq_ab
    have hidx : (a.map Fin.castSucc).length = (c.map Fin.castSucc).length := by
      by_contra hne_len
      wlog hlt : (a.map Fin.castSucc).length < (c.map Fin.castSucc).length generalizing a b c d
      · exact this c d a b heq_ab.symm (fun h => hne_len h.symm)
          (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne_len h.symm))
      have hget := congrArg (fun l : List (Fin 3) => l[(a.map Fin.castSucc).length]?) heq_ab
      rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
      simp only [Nat.sub_self] at hget
      have hlt1 : (a.map Fin.castSucc).length < (c.map Fin.castSucc ++ [2]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt, List.getElem?_map] at hget
      rcases Option.map_eq_some_iff.mp hget.symm with ⟨x, _, hx⟩
      have hx_lt : x.1 < 2 := x.isLt
      have hval := congrArg Fin.val hx; dsimp at hval; omega
    have hinj := List.append_inj (by simpa [List.append_assoc] using heq_ab) hidx
    have ha : a = c := List.map_injective_iff.mpr (@Fin.castSucc_injective 2) hinj.1
    have hb_map : b.map Fin.castSucc = d.map Fin.castSucc := (List.cons.inj hinj.2).2
    have hb : b = d := List.map_injective_iff.mpr (@Fin.castSucc_injective 2) hb_map
    exact ⟨ha, hb⟩
  have h2v := hv_split u₂ u₁.reverse v v.reverse (by simpa [w₂, suf, List.append_assoc] using hv)
  have hrev : u₁ = v := by
    have := congrArg List.reverse h2v.2; simpa using this
  exact hu_ne (hrev.trans h2v.1.symm)

end Prop42Section

/-! ## 3. Non-Closure Under Concatenation, Intersection, and Union (`Proposition 4.4`) -/

section Prop44Section

private theorem replicate_eq_cons_pred {α : Type} {n : ℕ} (hn : 1 ≤ n) (x : α) :
    List.replicate n x = x :: List.replicate (n - 1) x := by
  have h : (n - 1) + 1 = n := by omega
  conv_lhs => rw [← h, List.replicate_succ]

private def leadingEq (x : Fin 2) : BinWord → ℕ
  | [] => 0
  | c :: t => if c = x then leadingEq x t + 1 else 0

private theorem leadingEq_append (x : Fin 2) (a b : BinWord) :
    leadingEq x (a ++ b) =
      if (∀ y ∈ a, y = x) then a.length + leadingEq x b else leadingEq x a := by
  induction a with
  | nil => simp
  | cons c t ih =>
      simp only [List.cons_append, leadingEq]
      by_cases hc : c = x
      · subst hc
        simp only [↓reduceIte, List.mem_cons, forall_eq_or_imp, true_and, List.length_cons, ih]
        split_ifs <;> omega
      · simp [hc]

private theorem leadingEq_replicate_append (x y : Fin 2) (hxy : x ≠ y) (m : ℕ) (b : BinWord) :
    leadingEq x (List.replicate m x ++ y :: b) = m := by
  rw [leadingEq_append]
  simp [leadingEq, hxy.symm]

private theorem leadingEq_append_mem {x : Fin 2} (a b : BinWord) :
    leadingEq x (a ++ b) =
      if ∃ y ∈ a, y ≠ x then leadingEq x a else a.length + leadingEq x b := by
  rw [leadingEq_append]
  by_cases h1 : ∀ y ∈ a, y = x <;> by_cases h2 : ∃ y ∈ a, y ≠ x
  · rcases h2 with ⟨y, hy, hne⟩; exact absurd (h1 y hy) hne
  · rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left h2]
  · exfalso; apply h1; intro y hy; by_contra hne; exact h2 ⟨y, hy, hne⟩

/-- Concatenation square `L_#^2 = L_# · L_#` (`Proposition 4.4` witness for `DCFL_S`). -/
def L_hash_sq : Language (Fin 2) :=
  L_hash * L_hash

private theorem mem_L_hash_sq_iff (w : BinWord) :
    L_hash_sq w ↔
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
        w = List.replicate m 0 ++ List.replicate m 1 ++
          List.replicate n 0 ++ List.replicate n 1 := by
  change w ∈ L_hash * L_hash ↔ _
  rw [Language.mem_mul]
  constructor
  · rintro ⟨a, ⟨m, hm, rfl⟩, b, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨m, n, hm, hn, by simp [List.append_assoc]⟩
  · rintro ⟨m, n, hm, hn, rfl⟩
    exact ⟨List.replicate m 0 ++ List.replicate m 1, ⟨m, hm, rfl⟩,
      List.replicate n 0 ++ List.replicate n 1, ⟨n, hn, rfl⟩, by simp [List.append_assoc]⟩

private theorem L_hash_sq_block_iff {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    L_hash_sq (List.replicate a 0 ++ List.replicate b 1 ++
      List.replicate c 0 ++ List.replicate d 1) ↔ a = b ∧ c = d := by
  rw [mem_L_hash_sq_iff]
  constructor
  · rintro ⟨m, n, hm, hn, heq⟩
    have hl0 := congrArg (leadingEq 0) heq
    have hb_eq := replicate_eq_cons_pred hb (1 : Fin 2)
    have hm_eq := replicate_eq_cons_pred hm (1 : Fin 2)
    have hl_lhs : leadingEq 0 (List.replicate a 0 ++ List.replicate b 1 ++
        List.replicate c 0 ++ List.replicate d 1) = a := by
      rw [List.append_assoc, List.append_assoc, hb_eq]
      exact leadingEq_replicate_append 0 1 (by decide) a _
    have hl_rhs : leadingEq 0 (List.replicate m 0 ++ List.replicate m 1 ++
        List.replicate n 0 ++ List.replicate n 1) = m := by
      rw [List.append_assoc, List.append_assoc, hm_eq]
      exact leadingEq_replicate_append 0 1 (by decide) m _
    rw [hl_lhs, hl_rhs] at hl0; subst m
    have heq1 : List.replicate b (1 : Fin 2) ++ List.replicate c 0 ++ List.replicate d 1 =
        List.replicate a 1 ++ List.replicate n 0 ++ List.replicate n 1 := by
      simpa only [List.append_assoc] using
        List.append_cancel_left (by simpa only [List.append_assoc] using heq)
    have hl1 := congrArg (leadingEq 1) heq1
    have hc_eq := replicate_eq_cons_pred hc (0 : Fin 2)
    have hn_eq := replicate_eq_cons_pred hn (0 : Fin 2)
    have hl1_lhs : leadingEq 1 (List.replicate b 1 ++ List.replicate c 0 ++ List.replicate d 1) =
        b := by
      rw [List.append_assoc, hc_eq]
      exact leadingEq_replicate_append 1 0 (by decide) b _
    have hl1_rhs : leadingEq 1 (List.replicate a 1 ++ List.replicate n 0 ++ List.replicate n 1) =
        a := by
      rw [List.append_assoc, hn_eq]
      exact leadingEq_replicate_append 1 0 (by decide) a _
    rw [hl1_lhs, hl1_rhs] at hl1; subst b
    have heq2 : List.replicate c (0 : Fin 2) ++ List.replicate d 1 =
        List.replicate n 0 ++ List.replicate n 1 :=
      List.append_cancel_left (by simpa only [List.append_assoc] using heq1)
    rcases bin_zeros_ones_inj heq2 with ⟨hcn, hdn⟩
    exact ⟨rfl, hcn.trans hdn.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨a, c, ha, hc, rfl⟩

private theorem isHashPrefix_zero_one_tail {A B : ℕ} (h1 : 1 ≤ B) {u : BinWord}
    (hpre : IsHashPrefix (List.replicate A 0 ++ List.replicate B 1 ++ u)) :
    u = List.replicate u.length 1 ∧ B + u.length ≤ A := by
  induction u using List.reverseRecOn with
  | nil =>
      refine ⟨rfl, ?_⟩
      rcases hpre with ⟨k, hk⟩ | ⟨m, ℓ, _, hℓm, hk⟩
      · have hmem : (1 : Fin 2) ∈ List.replicate k (0 : Fin 2) := by
          rw [← hk]; simp [show B ≠ 0 by omega]
        rcases List.mem_replicate.mp hmem with ⟨_, h⟩; cases h
      · simp only [List.append_nil] at hk
        rcases bin_zeros_ones_inj hk with ⟨rfl, rfl⟩; simp; omega
  | append_singleton u b ih =>
      have hpre_u : IsHashPrefix (List.replicate A 0 ++ List.replicate B 1 ++ u) := by
        rcases hpre with ⟨k, hk⟩ | ⟨m, ℓ, h1', hℓm, hk⟩
        · have hmem : (1 : Fin 2) ∈ List.replicate k (0 : Fin 2) := by
            rw [← hk]; simp [show B ≠ 0 by omega]
          rcases List.mem_replicate.mp hmem with ⟨_, h⟩; cases h
        · rw [← List.append_assoc] at hk
          have hlen := congrArg List.length hk
          simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
          have hm_le_A : m ≤ A := by
            by_contra hlt
            have hget := congrArg (fun l : BinWord => l[A]?) hk
            have hl : (List.replicate A (0 : Fin 2) ++ List.replicate B 1 ++ u ++ [b])[A]? =
                some 1 := by
              rw [List.append_assoc, List.append_assoc,
                List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
              simp [show 0 < B by omega]
            have hr : (List.replicate m (0 : Fin 2) ++ List.replicate ℓ 1)[A]? = some 0 := by
              rw [List.getElem?_append_left (by simp; omega)]
              simp [show A < m by omega]
            rw [hl, hr] at hget; cases hget
          have hrep : List.replicate ℓ (1 : Fin 2) = List.replicate (ℓ - 1) 1 ++ [1] := by
            have hsub : (ℓ - 1) + 1 = ℓ := by omega
            conv_lhs => rw [← hsub, List.replicate_succ']
          rw [hrep, ← List.append_assoc] at hk
          have hinj := List.append_inj hk (by
            simp only [List.length_append, List.length_replicate]; omega)
          right; exact ⟨m, ℓ - 1, by omega, by omega, hinj.1⟩
      rcases ih hpre_u with ⟨hu, hle⟩
      have hb1 : b = 1 := by
        rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
        · exfalso
          have hpre' :
              IsHashPrefix (List.replicate A 0 ++ List.replicate (B + u.length) 1 ++ [0]) := by
            have heq_p : List.replicate A (0 : Fin 2) ++ List.replicate (B + u.length) 1 ++ [0] =
                List.replicate A 0 ++ List.replicate B 1 ++ (u ++ [0]) := by
              conv_rhs => rw [hu]
              rw [List.replicate_add]; simp only [List.append_assoc]
            rw [heq_p]; exact hpre
          exact isHashPrefix_not_cons_zero (by omega) hle hpre'
        · rfl
      subst hb1
      have hle' : B + (u.length + 1) ≤ A := by
        rcases hpre with ⟨k, hk⟩ | ⟨m, ℓ, _, hℓm, hk⟩
        · have hmem : (1 : Fin 2) ∈ List.replicate k (0 : Fin 2) := by
            rw [← hk]; simp [show B ≠ 0 by omega]
          rcases List.mem_replicate.mp hmem with ⟨_, h⟩; cases h
        · have hk' : List.replicate A (0 : Fin 2) ++ List.replicate (B + (u.length + 1)) 1 =
              List.replicate m 0 ++ List.replicate ℓ 1 := by
            have heq_p : List.replicate A (0 : Fin 2) ++ List.replicate (B + (u.length + 1)) 1 =
                List.replicate A 0 ++ List.replicate B 1 ++ (u ++ [1]) := by
              conv_rhs => rw [hu]
              rw [List.replicate_add, List.replicate_succ']; simp only [List.append_assoc]
            rw [heq_p]; exact hk
          rcases bin_zeros_ones_inj hk' with ⟨rfl, hℓ⟩; omega
      refine ⟨?_, by simp; omega⟩
      have hlen_u : (u ++ [1]).length = u.length + 1 := by simp
      rw [hlen_u, List.replicate_succ']
      conv_lhs => rw [hu]

private theorem not_mem_L_hash_of_count_one_lt_zero {w : BinWord}
    (hlt : w.count 1 < w.count 0) : ¬ L_hash w := by
  rintro ⟨n, _, rfl⟩
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
    show ((0 : Fin 2) == 1) = false by decide,
    show ((1 : Fin 2) == 0) = false by decide] at hlt
  omega

/-- `Proposition 4.4`: `L_#^2 = L_# · L_#` does not belong to `DCFL_S` (concatenation
non-closure of `DCFL_S`). -/
theorem L_hash_sq_not_isDCFLSimple : ¬ IsDCFLSimple L_hash_sq := by
  rintro ⟨S, k, hFS, hDS, R, hR⟩
  let _ := hFS; let _ := hDS
  let K := Finset.univ.sup (fun p : S × Fin k => (R.queries p.1 p.2).length)
  let C := Finset.univ.sup (fun p : S × Fin 2 => (R.mach.out p.1 p.2).length)
  have hK : ∀ q i, (R.queries q i).length ≤ K := fun q i =>
    Finset.le_sup (f := fun p : S × Fin k => (R.queries p.1 p.2).length) (Finset.mem_univ (q, i))
  have hC : ∀ q a, (R.mach.out q a).length ≤ C := fun q a =>
    Finset.le_sup (f := fun p : S × Fin 2 => (R.mach.out p.1 p.2).length) (Finset.mem_univ (q, a))
  have hout_le : ∀ (q : S) (w : BinWord), (R.mach.outTrace q w).flatten.length ≤ C * w.length := by
    intro q w; induction w generalizing q with
    | nil => simp [MealyMach.outTrace_nil]
    | cons a u ih =>
        rw [MealyMach.outTrace_cons, List.flatten_cons, List.length_append, List.length_cons]
        have h1 := hC q a; have h2 := ih (R.mach.step q a)
        calc (R.mach.out q a).length + (R.mach.outTrace (R.mach.step q a) u).flatten.length
            ≤ C + C * u.length := Nat.add_le_add h1 h2
        _ = C * (u.length + 1) := by ring
  have hpair_contra : ∀ (m : ℕ) (hm : 1 ≤ m) {n₁ n₂ : ℕ} (hn1 : 1 ≤ n₁) (hn2 : 1 ≤ n₂)
      (hne : n₁ ≠ n₂),
      let pref := List.replicate m (0 : Fin 2) ++ List.replicate m 1
      let q_mid := R.mach.run R.start pref
      let y := (R.mach.outTrace R.start pref).flatten
      let u₁ := (R.mach.outTrace q_mid (List.replicate n₁ 0)).flatten
      let u₂ := (R.mach.outTrace q_mid (List.replicate n₂ 0)).flatten
      R.mach.run q_mid (List.replicate n₁ 0) = R.mach.run q_mid (List.replicate n₂ 0) →
      (y ++ u₁ = y ++ u₂ ∨ (¬ IsHashPrefix (y ++ u₁) ∧ ¬ IsHashPrefix (y ++ u₂))) →
      False := by
    intro m hm n₁ n₂ hn1 hn2 hne pref q_mid y u₁ u₂ hst_eq hy_rel
    let suf := List.replicate n₁ (1 : Fin 2)
    have hacc_eq : R.AcceptsVia L_hash (pref ++ List.replicate n₁ 0 ++ suf) ↔
        R.AcceptsVia L_hash (pref ++ List.replicate n₂ 0 ++ suf) := by
      simp only [TotalMealyTTReducer.AcceptsVia, MealyMach.run_append,
        MealyMach.outTrace_append, List.flatten_append]
      have hst_eq' : R.mach.run (R.mach.run R.start pref) (List.replicate n₁ 0) =
          R.mach.run (R.mach.run R.start pref) (List.replicate n₂ 0) := hst_eq
      rw [hst_eq']
      have hcongr : ∀ {s : S} {f g : Fin k → Bool}, f = g →
          (R.truthTable s f = true ↔ R.truthTable s g = true) := fun h => by rw [h]
      apply hcongr; funext i; rw [Bool.eq_iff_iff, propBool_eq_true, propBool_eq_true]
      rcases hy_rel with hy_eq' | ⟨hnd₁, hnd₂⟩
      · have hxy : (R.mach.outTrace R.start pref).flatten ++ u₁ =
            (R.mach.outTrace R.start pref).flatten ++ u₂ := hy_eq'
        rw [hxy]
      · have hfalse : ∀ (y₀ u₀ rest : BinWord), ¬ IsHashPrefix (y₀ ++ u₀) →
            (L_hash (y₀ ++ (u₀ ++ rest)) ↔ False) := by
          intro y₀ u₀ rest hnd; simp only [iff_false]; intro hmem
          apply isHashPrefix_append_closed hnd (tail := rest)
          rcases hmem with ⟨n, hn, hn_eq⟩
          right; exact ⟨n, n, hn, le_rfl, by simpa [List.append_assoc] using hn_eq⟩
        simp only [List.append_assoc]
        exact (hfalse y u₁ _ hnd₁).trans (hfalse y u₂ _ hnd₂).symm
    have h1_in : L_hash_sq (pref ++ List.replicate n₁ 0 ++ suf) :=
      (L_hash_sq_block_iff hm hm hn1 hn1).mpr ⟨rfl, rfl⟩
    have h2_in : L_hash_sq (pref ++ List.replicate n₂ 0 ++ suf) :=
      (hR _).mpr (hacc_eq.mp ((hR _).mp h1_in))
    exact hne ((L_hash_sq_block_iff hm hm hn2 hn1).mp h2_in).2.symm
  have hno1 : ∀ m : ℕ, 1 ≤ m →
      (1 : Fin 2) ∉ (R.mach.outTrace R.start (List.replicate m 0 ++ List.replicate m 1)).flatten := by
    intro m hm hmem1
    let pref := List.replicate m (0 : Fin 2) ++ List.replicate m 1
    let q_mid := R.mach.run R.start pref
    let y := (R.mach.outTrace R.start pref).flatten
    change (1 : Fin 2) ∈ y at hmem1
    by_cases hpre : IsHashPrefix y
    · have hy_ab : ∃ A B : ℕ, 1 ≤ B ∧ B ≤ A ∧ y = List.replicate A 0 ++ List.replicate B 1 := by
        rcases hpre with ⟨A, hA⟩ | ⟨A, B, h1, hBA, hAB⟩
        · exfalso; rw [hA] at hmem1
          exact (by decide : (1 : Fin 2) ≠ 0) (List.mem_replicate.mp hmem1).2
        · exact ⟨A, B, h1, hBA, hAB⟩
      rcases hy_ab with ⟨A, B, hB1, hBA, hy_eq⟩
      let N := Fintype.card S * (A + 2) + 1
      have hcard_lt : Fintype.card (S × Option (Fin (A + 1))) < Fintype.card (Fin N) := by
        simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
        rw [show A + 1 + 1 = A + 2 by ring]; omega
      let enc : Fin N → S × Option (Fin (A + 1)) := fun i =>
        let _ := Classical.propDecidable
        let u := (R.mach.outTrace q_mid (List.replicate (i.1 + 1) 0)).flatten
        (R.mach.run q_mid (List.replicate (i.1 + 1) 0),
          if h : IsHashPrefix (y ++ u) then
            some ⟨min u.length A, Nat.lt_succ_of_le (min_le_right _ _)⟩
          else none)
      rcases Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt with ⟨i₁, i₂, hne, heq⟩
      let n₁ := i₁.1 + 1; let n₂ := i₂.1 + 1
      let u₁ := (R.mach.outTrace q_mid (List.replicate n₁ 0)).flatten
      let u₂ := (R.mach.outTrace q_mid (List.replicate n₂ 0)).flatten
      have htag_eq := congrArg Prod.snd heq
      dsimp only [enc] at htag_eq
      have hy_rel : y ++ u₁ = y ++ u₂ ∨ (¬ IsHashPrefix (y ++ u₁) ∧ ¬ IsHashPrefix (y ++ u₂)) := by
        classical
        change (if h : IsHashPrefix (y ++ u₁) then
            some (⟨min u₁.length A, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (A + 1)) else none) =
          (if h : IsHashPrefix (y ++ u₂) then
            some (⟨min u₂.length A, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (A + 1)) else none)
          at htag_eq
        by_cases hp₁ : IsHashPrefix (y ++ u₁) <;> by_cases hp₂ : IsHashPrefix (y ++ u₂) <;>
          simp only [hp₁, hp₂, ↓reduceDIte] at htag_eq
        · left
          have hfin := congrArg Fin.val (Option.some.inj htag_eq)
          dsimp at hfin
          have hu₁ := isHashPrefix_zero_one_tail hB1 (hy_eq ▸ hp₁)
          have hu₂ := isHashPrefix_zero_one_tail hB1 (hy_eq ▸ hp₂)
          have hlen_eq : u₁.length = u₂.length := by
            rw [min_eq_left (by omega), min_eq_left (by omega)] at hfin; exact hfin
          rw [hu₁.1, hu₂.1, hlen_eq]
        · cases htag_eq
        · cases htag_eq
        · right; exact ⟨hp₁, hp₂⟩
      exact hpair_contra m hm (by omega) (by omega) (fun h => hne (Fin.ext (by omega)))
        (congrArg Prod.fst heq) hy_rel
    · have hcard_lt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by
        simp only [Fintype.card_fin]; omega
      let enc : Fin (Fintype.card S + 1) → S := fun i =>
        R.mach.run q_mid (List.replicate (i.1 + 1) 0)
      rcases Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt with ⟨i₁, i₂, hne, heq⟩
      exact hpair_contra m hm (by omega) (by omega) (fun h => hne (Fin.ext (by omega))) heq
        (Or.inr ⟨isHashPrefix_append_closed hpre, isHashPrefix_append_closed hpre⟩)
  have hzero_all : ∀ (m r : ℕ), 1 ≤ m → r ≤ m →
      ∃ len : ℕ, (R.mach.outTrace R.start (List.replicate m 0 ++ List.replicate r 1)).flatten =
        List.replicate len 0 := by
    intro m r hm hrm
    have hpref : (R.mach.outTrace R.start (List.replicate m 0 ++ List.replicate r 1)).flatten <+:
        (R.mach.outTrace R.start (List.replicate m 0 ++ List.replicate m 1)).flatten := by
      have hrep : List.replicate m (0 : Fin 2) ++ List.replicate m 1 =
          (List.replicate m 0 ++ List.replicate r 1) ++ List.replicate (m - r) 1 := by
        have h1 : List.replicate m (1 : Fin 2) = List.replicate r 1 ++ List.replicate (m - r) 1 := by
          rw [← List.replicate_add, show r + (m - r) = m by omega]
        rw [h1, List.append_assoc]
      exact ⟨(R.mach.outTrace (R.mach.run R.start (List.replicate m 0 ++ List.replicate r 1))
          (List.replicate (m - r) 1)).flatten,
        by conv_rhs => rw [hrep, MealyMach.outTrace_append, List.flatten_append]⟩
    have hno_sub : (1 : Fin 2) ∉
        (R.mach.outTrace R.start (List.replicate m 0 ++ List.replicate r 1)).flatten := fun hm' =>
      hno1 m hm (hpref.subset hm')
    refine ⟨_, List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩⟩
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
    · rfl
    · exact absurd hb hno_sub
  have hbig : ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      K + 2 * C + 1 ≤ (R.mach.outTrace R.start (List.replicate m₀ 0)).flatten.length := by
    by_contra hlt_all
    push Not at hlt_all
    let B := K + 2 * C + 1
    have hcard_lt : Fintype.card (S × Fin B) < Fintype.card (Fin (Fintype.card S * B + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; omega
    let enc : Fin (Fintype.card S * B + 1) → S × Fin B := fun i =>
      let m := i.1 + 1
      (R.mach.run R.start (List.replicate m 0),
        ⟨(R.mach.outTrace R.start (List.replicate m 0)).flatten.length, hlt_all m (by omega)⟩)
    rcases Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt with ⟨i₁, i₂, hne, heq⟩
    let m₁ := i₁.1 + 1; let m₂ := i₂.1 + 1
    have hst_eq : R.mach.run R.start (List.replicate m₁ 0) =
        R.mach.run R.start (List.replicate m₂ 0) := congrArg Prod.fst heq
    have hlen_eq : (R.mach.outTrace R.start (List.replicate m₁ 0)).flatten.length =
        (R.mach.outTrace R.start (List.replicate m₂ 0)).flatten.length :=
      congrArg Fin.val (congrArg Prod.snd heq)
    rcases hzero_all m₁ 0 (by omega) (by omega) with ⟨l₁, hl₁⟩
    rcases hzero_all m₂ 0 (by omega) (by omega) with ⟨l₂, hl₂⟩
    simp only [List.replicate_zero, List.append_nil] at hl₁ hl₂
    have hy_eq : (R.mach.outTrace R.start (List.replicate m₁ 0)).flatten =
        (R.mach.outTrace R.start (List.replicate m₂ 0)).flatten := by
      rw [hl₁, hl₂]; rw [hl₁, hl₂, List.length_replicate, List.length_replicate] at hlen_eq
      rw [hlen_eq]
    let suf := List.replicate m₁ (1 : Fin 2) ++ [0, 1]
    have hacc_eq : R.AcceptsVia L_hash (List.replicate m₁ 0 ++ suf) ↔
        R.AcceptsVia L_hash (List.replicate m₂ 0 ++ suf) := by
      simp only [TotalMealyTTReducer.AcceptsVia, MealyMach.run_append,
        MealyMach.outTrace_append, List.flatten_append, hst_eq, hy_eq]
    have h1_in : L_hash_sq (List.replicate m₁ 0 ++ suf) := by
      rw [show List.replicate m₁ (0 : Fin 2) ++ suf =
        List.replicate m₁ 0 ++ List.replicate m₁ 1 ++ List.replicate 1 0 ++ List.replicate 1 1 by
          simp [suf, List.append_assoc]]
      exact (L_hash_sq_block_iff (by omega) (by omega) le_rfl le_rfl).mpr ⟨rfl, rfl⟩
    have h2_in : L_hash_sq (List.replicate m₂ 0 ++ suf) :=
      (hR _).mpr (hacc_eq.mp ((hR _).mp h1_in))
    rw [show List.replicate m₂ (0 : Fin 2) ++ suf =
      List.replicate m₂ 0 ++ List.replicate m₁ 1 ++ List.replicate 1 0 ++ List.replicate 1 1 by
        simp [suf, List.append_assoc]] at h2_in
    exact (fun h => hne (Fin.ext (by omega)))
      ((L_hash_sq_block_iff (by omega) (by omega) le_rfl le_rfl).mp h2_in).1.symm
  rcases hbig with ⟨m₀, hm₀, hm₀_len⟩
  have hcard_lt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by
    simp only [Fintype.card_fin]; omega
  let enc : Fin (Fintype.card S + 1) → S := fun i => R.mach.run R.start (List.replicate (m₀ + i.1) 0)
  rcases Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt with ⟨i₁, i₂, hne, heq⟩
  wlog hlt_i : i₁.1 < i₂.1 generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt_i) (fun h =>
      hne (Fin.ext h.symm)))
  let m₁ := m₀ + i₁.1; let m₂ := m₀ + i₂.1
  have hm₁_ge : m₀ ≤ m₁ := Nat.le_add_right _ _
  have hm₁_lt_m₂ : m₁ < m₂ := by omega
  have hst_eq : R.mach.run R.start (List.replicate m₁ 0) = R.mach.run R.start (List.replicate m₂ 0) :=
    heq
  let suf := List.replicate m₁ (1 : Fin 2) ++ [0, 1]
  have hzeros_count : ∀ m : ℕ, m₀ ≤ m →
      K + 2 * C + 1 ≤ ((R.mach.outTrace R.start (List.replicate m 0)).flatten).count 0 := by
    intro m hm
    rcases hzero_all m₀ 0 hm₀ (Nat.zero_le _) with ⟨l₀, hl₀⟩
    simp only [List.replicate_zero, List.append_nil] at hl₀
    have hrep : List.replicate m (0 : Fin 2) =
        List.replicate m₀ 0 ++ List.replicate (m - m₀) 0 := by
      rw [← List.replicate_add, show m₀ + (m - m₀) = m by omega]
    rw [hrep, MealyMach.outTrace_append, List.flatten_append, hl₀, List.count_append]
    simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte]
    have hge_l0 : K + 2 * C + 1 ≤ l₀ := by
      have := hm₀_len; rw [hl₀, List.length_replicate] at this; exact this
    omega
  have hall_false : ∀ (m : ℕ) (hm0 : m₀ ≤ m) (hm1 : m₁ ≤ m) (q : BinWord) (hq : q.length ≤ K),
      ¬ L_hash ((R.mach.outTrace R.start (List.replicate m 0 ++ suf)).flatten ++ q) := by
    intro m hm0 hm1 q hq
    apply not_mem_L_hash_of_count_one_lt_zero
    have hsplit_suf : List.replicate m (0 : Fin 2) ++ suf =
        (List.replicate m 0 ++ List.replicate m₁ 1) ++ [0, 1] := by simp [suf, List.append_assoc]
    rw [hsplit_suf, MealyMach.outTrace_append, List.flatten_append,
      MealyMach.outTrace_append, List.flatten_append]
    rcases hzero_all m m₁ (by omega) hm1 with ⟨lz, hlz⟩
    have h0_ge := hzeros_count m hm0
    have h1_z : (R.mach.outTrace R.start (List.replicate m 0 ++ List.replicate m₁ 1)).flatten.count 1 =
        0 := by rw [hlz]; simp [List.count_replicate]
    have h2_le : ((R.mach.outTrace (R.mach.run R.start
        (List.replicate m 0 ++ List.replicate m₁ 1)) [0, 1]).flatten).length ≤ 2 * C := by
      simpa [Nat.mul_comm] using
        hout_le (R.mach.run R.start (List.replicate m 0 ++ List.replicate m₁ 1)) [0, 1]
    have h1_2 : ((R.mach.outTrace (R.mach.run R.start
        (List.replicate m 0 ++ List.replicate m₁ 1)) [0, 1]).flatten).count 1 ≤ 2 * C :=
      le_trans List.count_le_length h2_le
    have h1_q : q.count 1 ≤ K := le_trans List.count_le_length hq
    rw [MealyMach.outTrace_append, List.flatten_append] at h1_z
    simp only [List.count_append] at h1_z ⊢
    omega
  have hacc_eq : R.AcceptsVia L_hash (List.replicate m₁ 0 ++ suf) ↔
      R.AcceptsVia L_hash (List.replicate m₂ 0 ++ suf) := by
    simp only [TotalMealyTTReducer.AcceptsVia, MealyMach.run_append, hst_eq]
    have hvec : (fun i => propBool (L_hash ((R.mach.outTrace R.start (List.replicate m₁ 0 ++ suf)).flatten ++
          R.queries (R.mach.run (R.mach.run R.start (List.replicate m₂ 0)) suf) i))) =
        (fun i => propBool (L_hash ((R.mach.outTrace R.start (List.replicate m₂ 0 ++ suf)).flatten ++
          R.queries (R.mach.run (R.mach.run R.start (List.replicate m₂ 0)) suf) i))) := by
      funext i
      rw [Bool.eq_iff_iff, propBool_eq_true, propBool_eq_true]
      exact ⟨fun h => absurd h (hall_false m₁ hm₁_ge le_rfl _ (hK _ i)),
        fun h => absurd h (hall_false m₂ (le_trans hm₁_ge hm₁_lt_m₂.le) hm₁_lt_m₂.le _ (hK _ i))⟩
    rw [hvec]
  have h1_in : L_hash_sq (List.replicate m₁ 0 ++ suf) := by
    rw [show List.replicate m₁ (0 : Fin 2) ++ suf =
      List.replicate m₁ 0 ++ List.replicate m₁ 1 ++ List.replicate 1 0 ++ List.replicate 1 1 by
        simp [suf, List.append_assoc]]
    exact (L_hash_sq_block_iff (by omega) (by omega) le_rfl le_rfl).mpr ⟨rfl, rfl⟩
  have h2_in : L_hash_sq (List.replicate m₂ 0 ++ suf) := (hR _).mpr (hacc_eq.mp ((hR _).mp h1_in))
  rw [show List.replicate m₂ (0 : Fin 2) ++ suf =
    List.replicate m₂ 0 ++ List.replicate m₁ 1 ++ List.replicate 1 0 ++ List.replicate 1 1 by
      simp [suf, List.append_assoc]] at h2_in
  have hm_eq := ((L_hash_sq_block_iff (by omega) (by omega) le_rfl le_rfl).mp h2_in).1
  omega

/-- Finite regular prefix `{[], [1]}` for proving `DCFL` concatenation non-closure. -/
def A_cat_4_4 : Language (Fin 2) :=
  fun w => w = [] ∨ w = [1]

/-- Companion language `{0^n 1^n | n ≥ 1} ∪ {1 0^n 1^{2n} | n ≥ 1}` in `DCFL_S`. -/
def B_cat_4_4 : Language (Fin 2) :=
  fun w =>
    (∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n 0 ++ List.replicate n 1) ∨
    (∃ n : ℕ, 1 ≤ n ∧ w = [1] ++ List.replicate n 0 ++ List.replicate (2 * n) 1)

private def dfaA_cat : DFA (Fin 2) (Fin 3) where
  start := 0
  step
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | _, _ => 2
  accept := {0, 1}

/-- `A_cat_4_4 = {[], [1]}` is regular, hence in `DCFL_S` and `DCFL`. -/
theorem A_cat_4_4_isRegular : Language.IsRegular A_cat_4_4 := by
  refine ⟨Fin 3, inferInstance, dfaA_cat, ?_⟩
  ext w; change w ∈ dfaA_cat.accepts ↔ A_cat_4_4 w
  simp only [DFA.mem_accepts, A_cat_4_4]
  have hdead : ∀ (u : BinWord), dfaA_cat.evalFrom 2 u = 2 := by
    intro u; induction u with
    | nil => rfl
    | cons a t ih =>
        rw [DFA.evalFrom_cons]
        have hs : dfaA_cat.step 2 a = 2 := by
          rcases show a = 0 ∨ a = 1 by omega with rfl | rfl <;> rfl
        rw [hs]; exact ih
  cases w with
  | nil => simp [dfaA_cat]
  | cons a t =>
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
      · change dfaA_cat.evalFrom dfaA_cat.start (0 :: t) ∈ dfaA_cat.accept ↔ _
        rw [DFA.evalFrom_cons]
        have hs : dfaA_cat.step 0 0 = 2 := rfl
        rw [show dfaA_cat.start = 0 from rfl, hs, hdead t]
        constructor
        · intro h
          change (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1 at h
          rcases h with h0 | h1
          · cases h0
          · cases h1
        · rintro (h | h) <;> cases h
      · cases t with
        | nil =>
            change dfaA_cat.evalFrom dfaA_cat.start [1] ∈ dfaA_cat.accept ↔ _
            rw [DFA.evalFrom_cons]
            have hs : dfaA_cat.step dfaA_cat.start 1 = 1 := rfl
            rw [hs, DFA.evalFrom_nil]
            simp [dfaA_cat]
        | cons b s =>
            change dfaA_cat.evalFrom dfaA_cat.start (1 :: b :: s) ∈ dfaA_cat.accept ↔ _
            rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
            have hs0 : dfaA_cat.step 0 1 = 1 := rfl
            have hs1 : dfaA_cat.step 1 b = 2 := by
              rcases show b = 0 ∨ b = 1 by omega with rfl | rfl <;> rfl
            rw [show dfaA_cat.start = 0 from rfl, hs0, hs1, hdead s]
            constructor
            · intro h
              change (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1 at h
              rcases h with h0 | h1
              · cases h0
              · cases h1
            · rintro (h | h) <;> cases h

/-- `A_cat_4_4 ∈ DCFL_S`. -/
theorem A_cat_4_4_isDCFLSimple : IsDCFLSimple A_cat_4_4 :=
  prop_4_1_isRegular_implies_isDCFLSimple A_cat_4_4_isRegular

/-- `A_cat_4_4 ∈ GJLZ24.IsDCFL`. -/
theorem A_cat_4_4_gjlz24_isDCFL : GJLZ24.IsDCFL A_cat_4_4 :=
  isDCFLSimple_implies_gjlz24_isDCFL A_cat_4_4_isDCFLSimple

private def reducerB_cat : TotalMealyTTReducer (Fin 6) (Fin 2) (Fin 2) 1 where
  mach :=
    { step := fun s a => match s.1, a.1 with
        | 0, 0 => 1 | 0, _ => 2 | 1, _ => 1 | 2, 0 => 2 | 2, _ => 4
        | 3, 0 => 5 | 3, _ => 4 | 4, 0 => 5 | 4, _ => 3 | _, _ => 5
      out := fun s a => match s.1, a.1 with
        | 0, 0 => [0] | 1, _ => [a] | 2, 0 => [0] | 4, 1 => [1] | _, _ => [] }
  start := 0
  queries := fun _ _ => []
  truthTable := fun s vec => decide (s = 1 ∨ s = 3) && vec 0

private theorem reducerB_cat_q1 (u : BinWord) :
    reducerB_cat.mach.run 1 u = 1 ∧ (reducerB_cat.mach.outTrace 1 u).flatten = u := by
  induction u with
  | nil => simp [MealyMach.run_nil, MealyMach.outTrace_nil]
  | cons a t ih =>
      rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons]
      have hs : reducerB_cat.mach.step 1 a = 1 := rfl
      have ho : reducerB_cat.mach.out 1 a = [a] := rfl
      rw [hs, ho]; exact ⟨ih.1, by simp [ih.2]⟩

private theorem reducerB_cat_q5 (u : BinWord) : reducerB_cat.mach.run 5 u = 5 := by
  induction u with
  | nil => rfl
  | cons a t ih =>
      rw [MealyMach.run_cons]
      have hs : reducerB_cat.mach.step 5 a = 5 := by
        rcases show a = 0 ∨ a = 1 by omega with rfl | rfl <;> rfl
      rw [hs]; exact ih

private theorem reducerB_cat_q3_spec (u : BinWord) :
    (reducerB_cat.mach.run 3 u = 3 ∧
      ∃ k : ℕ, u = List.replicate (2 * k) 1 ∧
        (reducerB_cat.mach.outTrace 3 u).flatten = List.replicate k 1) ∨
    reducerB_cat.mach.run 3 u ≠ 3 := by
  have h34 : ∀ (b : Bool) (u : BinWord),
      (reducerB_cat.mach.run (if b then 3 else 4) u = 3 ∧
        ∃ k : ℕ, u = List.replicate (if b then 2 * k else 2 * k + 1) 1 ∧
          (reducerB_cat.mach.outTrace (if b then 3 else 4) u).flatten =
            List.replicate (if b then k else k + 1) 1) ∨
      reducerB_cat.mach.run (if b then 3 else 4) u ≠ 3 := by
    intro b u
    induction u generalizing b with
    | nil =>
        cases b
        · right; decide
        · left; refine ⟨rfl, 0, rfl, rfl⟩
    | cons a t ih =>
        rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
        · right; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, MealyMach.run_cons,
              show reducerB_cat.mach.step 4 0 = 5 from rfl, reducerB_cat_q5]; decide
          · simp only [↓reduceIte, MealyMach.run_cons,
              show reducerB_cat.mach.step 3 0 = 5 from rfl, reducerB_cat_q5]; decide
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, MealyMach.run_cons, MealyMach.outTrace_cons,
              List.flatten_cons, show reducerB_cat.mach.step 4 1 = 3 from rfl,
              show reducerB_cat.mach.out 4 1 = [1] from rfl]
            rcases ih true with ⟨hr, k, hk_u, hk_out⟩ | hne
            · simp only [↓reduceIte] at hr hk_u hk_out
              left; refine ⟨hr, k, ?_, ?_⟩
              · rw [hk_u, List.replicate_succ]
              · rw [hk_out, show k + 1 = 1 + k by omega, List.replicate_add]; rfl
            · simp only [↓reduceIte] at hne; exact Or.inr hne
          · simp only [↓reduceIte, MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons,
              show reducerB_cat.mach.step 3 1 = 4 from rfl,
              show reducerB_cat.mach.out 3 1 = [] from rfl]
            rcases ih false with ⟨hr, k, hk_u, hk_out⟩ | hne
            · simp only [Bool.false_eq_true, ↓reduceIte] at hr hk_u hk_out
              left; refine ⟨hr, k + 1, ?_, ?_⟩
              · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ, hk_u]
              · simpa using hk_out
            · simp only [Bool.false_eq_true, ↓reduceIte] at hne; exact Or.inr hne
  simpa using h34 true u

private theorem reducerB_cat_q2_spec (u : BinWord) :
    (reducerB_cat.mach.run 2 u = 3 ∧
      ∃ m k : ℕ, u = List.replicate m 0 ++ List.replicate (2 * (k + 1)) 1 ∧
        (reducerB_cat.mach.outTrace 2 u).flatten =
          List.replicate m 0 ++ List.replicate (k + 1) 1) ∨
    reducerB_cat.mach.run 2 u ≠ 3 := by
  induction u with
  | nil => right; decide
  | cons a t ih =>
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
      · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons]
        have hs : reducerB_cat.mach.step 2 0 = 2 := rfl
        have ho : reducerB_cat.mach.out 2 0 = [0] := rfl
        rw [hs, ho]
        rcases ih with ⟨hr, m, k, ht, htr⟩ | hne
        · left; refine ⟨hr, m + 1, k, ?_, ?_⟩
          · rw [ht, List.replicate_succ]; rfl
          · rw [htr, List.replicate_succ]; rfl
        · right; exact hne
      · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons]
        have hs : reducerB_cat.mach.step 2 1 = 4 := rfl
        have ho : reducerB_cat.mach.out 2 1 = [] := rfl
        rw [hs, ho]
        cases t with
        | nil => right; decide
        | cons c s =>
            rcases show c = 0 ∨ c = 1 by omega with rfl | rfl
            · right; rw [MealyMach.run_cons]
              have hs4 : reducerB_cat.mach.step 4 0 = 5 := rfl
              rw [hs4, reducerB_cat_q5]; decide
            · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons]
              have hs4 : reducerB_cat.mach.step 4 1 = 3 := rfl
              have ho4 : reducerB_cat.mach.out 4 1 = [1] := rfl
              rw [hs4, ho4]
              rcases reducerB_cat_q3_spec s with ⟨hr, k, hs_u, hs_out⟩ | hne
              · left; refine ⟨hr, 0, k, ?_, ?_⟩
                · rw [hs_u, List.replicate_zero, List.nil_append,
                    show 2 * (k + 1) = 1 + 1 + 2 * k by omega,
                    List.replicate_add, List.replicate_add]; rfl
                · rw [hs_out, List.replicate_zero, List.nil_append,
                    show k + 1 = 1 + k by omega, List.replicate_add]; rfl
              · right; exact hne

/-- `B_cat_4_4 ∈ DCFL_S`. -/
theorem B_cat_4_4_isDCFLSimple : IsDCFLSimple B_cat_4_4 := by
  refine ⟨Fin 6, 1, inferInstance, inferInstance, reducerB_cat, fun w => ?_⟩
  simp only [TotalMealyTTReducer.AcceptsVia, B_cat_4_4]
  cases w with
  | nil =>
      constructor
      · rintro (⟨n, hn, heq⟩ | ⟨n, _, heq⟩)
        · cases n with
          | zero => omega
          | succ _ => simp at heq
        · simp at heq
      · intro h; exfalso; revert h; decide
  | cons a t =>
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
      · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons]
        have hs : reducerB_cat.mach.step reducerB_cat.start 0 = 1 := rfl
        have ho : reducerB_cat.mach.out reducerB_cat.start 0 = [0] := rfl
        rw [hs, ho, (reducerB_cat_q1 t).1, (reducerB_cat_q1 t).2]
        have hq : reducerB_cat.queries 1 0 = [] := rfl
        have hdec1 : decide ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 3) = true := by decide
        change _ ↔ (decide ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 3) &&
          propBool (L_hash ([0] ++ t ++ reducerB_cat.queries 1 0))) = true
        rw [hdec1, hq, List.append_nil, Bool.true_and, propBool_eq_true]
        constructor
        · rintro (⟨n, hn, heq⟩ | ⟨n, _, heq⟩)
          · exact ⟨n, hn, by simpa using heq⟩
          · simp at heq
        · rintro ⟨n, hn, heq⟩; exact Or.inl ⟨n, hn, by simpa using heq⟩
      · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons]
        have hs : reducerB_cat.mach.step reducerB_cat.start 1 = 2 := rfl
        have ho : reducerB_cat.mach.out reducerB_cat.start 1 = [] := rfl
        rw [hs, ho, List.nil_append]
        rcases reducerB_cat_q2_spec t with ⟨hr, m, k, ht, htr⟩ | hne
        · rw [hr, htr]
          have hq : reducerB_cat.queries 3 0 = [] := rfl
          have hdec3 : decide ((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 3) = true := by decide
          change _ ↔ (decide ((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 3) &&
            propBool (L_hash ((List.replicate m 0 ++ List.replicate (k + 1) 1) ++
              reducerB_cat.queries 3 0))) = true
          rw [hdec3, hq, List.append_nil, Bool.true_and, propBool_eq_true]
          constructor
          · rintro (⟨n, hn, heq⟩ | ⟨n, hn, heq⟩)
            · exfalso; rw [replicate_eq_cons_pred hn (0 : Fin 2)] at heq; cases heq
            · rw [List.append_assoc, List.singleton_append, List.cons.injEq] at heq
              have heq2 := heq.2; rw [ht] at heq2
              rcases bin_zeros_ones_inj heq2 with ⟨hm_n, hk_n⟩
              refine ⟨m, by omega, ?_⟩
              rw [show k + 1 = m by omega]
          · rintro ⟨n, hn, heq⟩
            rcases bin_zeros_ones_inj heq with ⟨rfl, hn_k⟩
            right; refine ⟨m, hn, ?_⟩
            rw [ht, show 2 * (k + 1) = 2 * m by omega]; rfl
        · have hne1 : reducerB_cat.mach.run 2 t ≠ 1 := by
            clear hne; intro hrun
            suffices h : ∀ (q : Fin 6) (u : BinWord),
                (q ≠ 0 ∧ q ≠ 1) → reducerB_cat.mach.run q u ≠ 1 from
              h 2 t (by decide) hrun
            intro q u hq; induction u generalizing q with
            | nil => exact hq.2
            | cons x xs ih =>
                rw [MealyMach.run_cons]; apply ih
                rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
                all_goals
                  have hq' : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
                  rcases hq' with rfl | rfl | rfl | rfl <;> decide
          have hdec : (decide (reducerB_cat.mach.run 2 t = 1 ∨ reducerB_cat.mach.run 2 t = 3)) =
              false := decide_eq_false (not_or.mpr ⟨hne1, hne⟩)
          change _ ↔ (decide (reducerB_cat.mach.run 2 t = 1 ∨ reducerB_cat.mach.run 2 t = 3) && _) =
            true
          rw [hdec, Bool.false_and, Bool.false_eq_true, iff_false]
          rintro (⟨n, hn, heq⟩ | ⟨n, hn, heq⟩)
          · rw [replicate_eq_cons_pred hn (0 : Fin 2)] at heq; cases heq
          · rw [List.append_assoc, List.singleton_append, List.cons.injEq] at heq
            rcases n with _ | n'
            · omega
            · have h3 : ∀ k₀ : ℕ, reducerB_cat.mach.run 3 (List.replicate (2 * k₀) 1) = 3 := by
                intro k₀; induction k₀ with
                | zero => rfl
                | succ k₁ ihk =>
                    rw [show 2 * (k₁ + 1) = 1 + 1 + 2 * k₁ by omega, List.replicate_add,
                      List.replicate_add, MealyMach.run_append, MealyMach.run_append]
                    exact ihk
              have hreach3 : ∀ m₀ k₀ : ℕ,
                  reducerB_cat.mach.run 2
                    (List.replicate m₀ 0 ++ List.replicate (2 * (k₀ + 1)) 1) = 3 := by
                intro m₀ k₀; induction m₀ with
                | zero =>
                    rw [List.replicate_zero, List.nil_append,
                      show 2 * (k₀ + 1) = 1 + 1 + 2 * k₀ by omega,
                      List.replicate_add, List.replicate_add, MealyMach.run_append,
                      MealyMach.run_append]
                    exact h3 k₀
                | succ m₁ ihm =>
                    rw [List.replicate_succ, List.cons_append, MealyMach.run_cons]; exact ihm
              apply hne; rw [heq.2]; exact hreach3 (n' + 1) n'

/-- `B_cat_4_4 ∈ GJLZ24.IsDCFL`. -/
theorem B_cat_4_4_gjlz24_isDCFL : GJLZ24.IsDCFL B_cat_4_4 :=
  isDCFLSimple_implies_gjlz24_isDCFL B_cat_4_4_isDCFLSimple

private def prepend1GSM : PNP.GG69TrioAndTransducerCore.GSM (Fin 2) (Fin 2) where
  Q := Fin 3
  start := (0 : Fin 3)
  accept := fun q => decide (q = (1 : Fin 3))
  step
    | ⟨0, _⟩, ⟨0, _⟩ => (1 : Fin 3)
    | ⟨0, _⟩, _ => (2 : Fin 3)
    | ⟨1, _⟩, _ => (1 : Fin 3)
    | ⟨2, _⟩, _ => (2 : Fin 3)
  out
    | ⟨0, _⟩, ⟨0, _⟩ => [1, 0]
    | ⟨0, _⟩, _ => []
    | ⟨1, _⟩, a => [a]
    | ⟨2, _⟩, _ => []

private theorem invGSM_prepend1_eq_L_n2n :
    PNP.BinaryDCFL.invGSM prepend1GSM (A_cat_4_4 * B_cat_4_4) = PNP.BinaryDCFL.L_n2n := by
  have h1s : ∀ (u : BinWord), prepend1GSM.evalState (1 : Fin 3) u = (1 : Fin 3) := by
    intro u; induction u with | nil => rfl | cons a t ih => exact ih
  have h2s : ∀ (u : BinWord), prepend1GSM.evalState (2 : Fin 3) u = (2 : Fin 3) := by
    intro u; induction u with | nil => rfl | cons a t ih => exact ih
  have h1o : ∀ (u : BinWord), prepend1GSM.evalOut (1 : Fin 3) u = u := by
    intro u; induction u with
    | nil => rfl
    | cons a t ih =>
        have : prepend1GSM.evalOut (1 : Fin 3) (a :: t) =
            prepend1GSM.out (1 : Fin 3) a ++ prepend1GSM.evalOut (prepend1GSM.step (1 : Fin 3) a) t :=
          rfl
        rw [this]; exact congrArg (a :: ·) ih
  ext w
  change (prepend1GSM.accept (prepend1GSM.evalState prepend1GSM.start w) = true ∧
    (prepend1GSM.evalOut prepend1GSM.start w) ∈ A_cat_4_4 * B_cat_4_4) ↔
    w ∈ PNP.BinaryDCFL.L_n2n
  rw [show w ∈ PNP.BinaryDCFL.L_n2n ↔
      (∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n 0 ++ List.replicate n 1) ∨
      (∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n 0 ++ List.replicate (2 * n) 1) by
    simp only [PNP.BinaryDCFL.L_n2n, PNP.BinaryDCFL.L_n1n,
      PNP.BinaryDCFL.L_n2nOnly, PNP.BinaryDCFL.b0, PNP.BinaryDCFL.b1]; rfl]
  cases w with
  | nil =>
      constructor
      · intro h; exfalso; exact absurd h.1 (by decide)
      · rintro (⟨n, hn, heq⟩ | ⟨n, hn, heq⟩) <;>
          (rw [replicate_eq_cons_pred hn (0 : Fin 2)] at heq; cases heq)
  | cons a t =>
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
      · have hst : prepend1GSM.evalState (0 : Fin 3) (0 :: t) = (1 : Fin 3) := h1s t
        have ho : prepend1GSM.evalOut (0 : Fin 3) (0 :: t) = [1, 0] ++ t := by
          change [1, 0] ++ prepend1GSM.evalOut (1 : Fin 3) t = _; rw [h1o t]
        rw [show prepend1GSM.start = (0 : Fin 3) from rfl, hst, ho,
          show prepend1GSM.accept (1 : Fin 3) = true from rfl,
          show ((true : Bool) = true) ↔ True from iff_true_intro rfl, true_and, Language.mem_mul]
        constructor
        · rintro ⟨x, hx, y, hy, hxy⟩
          rcases hx with rfl | rfl
          · simp only [List.nil_append] at hxy
            rcases hy with ⟨n, hn, heq⟩ | ⟨n, hn, heq⟩
            · exfalso; rw [replicate_eq_cons_pred hn (0 : Fin 2), hxy] at heq; cases heq
            · right; rw [hxy] at heq; simp only [List.cons_append] at heq
              exact ⟨n, hn, (List.cons.inj heq).2⟩
          · simp only [List.singleton_append] at hxy
            have hy_eq : y = 0 :: t := (List.cons.inj hxy).2
            rcases hy with ⟨n, hn, heq⟩ | ⟨n, hn, heq⟩
            · left; exact ⟨n, hn, by rw [← hy_eq, heq]⟩
            · exfalso; rw [hy_eq] at heq; cases heq
        · rintro (⟨n, hn, heq⟩ | ⟨n, hn, heq⟩)
          · exact ⟨[1], Or.inr rfl, 0 :: t, Or.inl ⟨n, hn, by simpa using heq⟩, rfl⟩
          · exact ⟨[], Or.inl rfl, [1] ++ (0 :: t),
              Or.inr ⟨n, hn, by simpa [List.append_assoc] using heq⟩, rfl⟩
      · have hst2 : prepend1GSM.evalState (0 : Fin 3) (1 :: t) = (2 : Fin 3) := h2s t
        have hacc2 : prepend1GSM.accept (2 : Fin 3) = false := rfl
        rw [show prepend1GSM.start = (0 : Fin 3) from rfl, hst2, hacc2]
        constructor
        · intro h; exact absurd h.1 Bool.false_ne_true
        · rintro (⟨n, hn, heq⟩ | ⟨n, hn, heq⟩) <;>
            (rw [replicate_eq_cons_pred hn (0 : Fin 2)] at heq; cases heq)

/-- `Proposition 4.4`: Neither `GJLZ24.IsDCFL` nor `DCFL_S` is closed under concatenation. -/
theorem dcfl_and_dcflSimple_not_closed_mul :
    IsDCFLSimple A_cat_4_4 ∧ IsDCFLSimple B_cat_4_4 ∧
    GJLZ24.IsDCFL A_cat_4_4 ∧ GJLZ24.IsDCFL B_cat_4_4 ∧
    ¬ GJLZ24.IsDCFL (A_cat_4_4 * B_cat_4_4) ∧
    ¬ IsDCFLSimple (A_cat_4_4 * B_cat_4_4) := by
  have hnd : ¬ GJLZ24.IsDCFL (A_cat_4_4 * B_cat_4_4) := by
    intro hdcfl
    have hat := gjlz24_isDCFL_to_atlasDCFL _ hdcfl
    have hinv := PNP.BinaryDCFL.dcfl_closed_invGSM prepend1GSM hat
    rw [invGSM_prepend1_eq_L_n2n] at hinv
    exact PNP.BinaryDCFL.not_isDeterministicContextFree_L_n2n hinv
  exact ⟨A_cat_4_4_isDCFLSimple, B_cat_4_4_isDCFLSimple,
    A_cat_4_4_gjlz24_isDCFL, B_cat_4_4_gjlz24_isDCFL, hnd,
    fun h => hnd (isDCFLSimple_implies_gjlz24_isDCFL h)⟩

/-- First intersection witness `L1_4_4 = { 0^a 1^b 0^c | 1 ≤ a, b, c ∧ a = b }`. -/
def L1_4_4 : Language (Fin 2) :=
  fun w => ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
    w = List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ∧ a = b

/-- Second intersection witness `L2_4_4 = { 0^a 1^b 0^c | 1 ≤ a, b, c ∧ b = c }`. -/
def L2_4_4 : Language (Fin 2) :=
  fun w => ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
    w = List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ∧ b = c

/-- Non-CFL witness `L_0n1n0n = { 0^n 1^n 0^n | 1 ≤ n }` = `L1_4_4 ∩ L2_4_4`. -/
def L_0n1n0n : Language (Fin 2) :=
  fun w => ∃ n : ℕ, 1 ≤ n ∧
    w = List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 0

private def reducerL1_4_4 : TotalMealyTTReducer (Fin 5) (Fin 2) (Fin 2) 1 where
  mach :=
    { step := fun s a => match s.1, a.1 with
        | 0, 0 => 1 | 0, _ => 4 | 1, 0 => 1 | 1, _ => 2
        | 2, 1 => 2 | 2, _ => 3 | 3, 0 => 3 | 3, _ => 4 | _, _ => 4
      out := fun s a => match s.1, a.1 with
        | 0, 0 => [0] | 1, 0 => [0] | 1, _ => [1] | 2, 1 => [1] | _, _ => [] }
  start := 0
  queries := fun _ _ => []
  truthTable := fun s vec => decide (s = 3) && vec 0

private def reducerL2_4_4 : TotalMealyTTReducer (Fin 5) (Fin 2) (Fin 2) 1 where
  mach :=
    { step := reducerL1_4_4.mach.step
      out := fun s a => match s.1, a.1 with
        | 1, 1 => [0] | 2, 1 => [0] | 2, _ => [1] | 3, 0 => [1] | _, _ => [] }
  start := 0
  queries := fun _ _ => []
  truthTable := fun s vec => decide (s = 3) && vec 0

private theorem block_zero_one_zero_inj {a b c a' b' c' : ℕ}
    (_ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (_ha' : 1 ≤ a') (hb' : 1 ≤ b') (hc' : 1 ≤ c')
    (heq : List.replicate a (0 : Fin 2) ++ List.replicate b 1 ++ List.replicate c 0 =
      List.replicate a' 0 ++ List.replicate b' 1 ++ List.replicate c' 0) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hb1 := replicate_eq_cons_pred hb (1 : Fin 2)
  have hb2 := replicate_eq_cons_pred hb' (1 : Fin 2)
  have hl0 := congrArg (leadingEq 0) heq
  have hL : leadingEq 0 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0) = a := by
    rw [List.append_assoc, hb1]; exact leadingEq_replicate_append 0 1 (by decide) a _
  have hR : leadingEq 0 (List.replicate a' 0 ++ List.replicate b' 1 ++ List.replicate c' 0) = a' := by
    rw [List.append_assoc, hb2]; exact leadingEq_replicate_append 0 1 (by decide) a' _
  rw [hL, hR] at hl0; subst a'
  have heq1 : List.replicate b (1 : Fin 2) ++ List.replicate c 0 =
      List.replicate b' 1 ++ List.replicate c' 0 :=
    List.append_cancel_left (as := List.replicate a (0 : Fin 2))
      (by simpa [List.append_assoc] using heq)
  have hc1 := replicate_eq_cons_pred hc (0 : Fin 2)
  have hc2 := replicate_eq_cons_pred hc' (0 : Fin 2)
  have hl1 := congrArg (leadingEq 1) heq1
  have hL1 : leadingEq 1 (List.replicate b 1 ++ List.replicate c 0) = b := by
    rw [hc1]; exact leadingEq_replicate_append 1 0 (by decide) b _
  have hR1 : leadingEq 1 (List.replicate b' 1 ++ List.replicate c' 0) = b' := by
    rw [hc2]; exact leadingEq_replicate_append 1 0 (by decide) b' _
  rw [hL1, hR1] at hl1; subst b'
  have heq2 : List.replicate c (0 : Fin 2) = List.replicate c' 0 := List.append_cancel_left heq1
  have hcl := congrArg List.length heq2
  simp only [List.length_replicate] at hcl
  exact ⟨rfl, rfl, hcl⟩

private theorem run_reducer3 (u : BinWord) :
    (reducerL1_4_4.mach.run 3 u = 3 ∧ ∃ c : ℕ, u = List.replicate c 0 ∧
      (reducerL1_4_4.mach.outTrace 3 u).flatten = [] ∧
      (reducerL2_4_4.mach.outTrace 3 u).flatten = List.replicate c 1) ∨
    reducerL1_4_4.mach.run 3 u = 4 := by
  induction u with
  | nil => left; exact ⟨rfl, 0, rfl, rfl, rfl⟩
  | cons a t ih =>
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
      · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons,
          MealyMach.outTrace_cons, List.flatten_cons]
        have hs1 : reducerL1_4_4.mach.step 3 0 = 3 := rfl
        have hs2 : reducerL2_4_4.mach.step 3 0 = 3 := rfl
        have ho1 : reducerL1_4_4.mach.out 3 0 = [] := rfl
        have ho2 : reducerL2_4_4.mach.out 3 0 = [1] := rfl
        rw [hs1, hs2, ho1, ho2]
        rcases ih with ⟨hr, c, hc, ht1, ht2⟩ | h4
        · left; refine ⟨hr, c + 1, ?_, ?_, ?_⟩
          · rw [hc, List.replicate_succ]
          · simpa using ht1
          · rw [ht2, List.replicate_succ]; rfl
        · right; exact h4
      · right; rw [MealyMach.run_cons]
        have hs1 : reducerL1_4_4.mach.step 3 1 = 4 := rfl
        rw [hs1]; clear ih
        induction t with
        | nil => rfl
        | cons x xs ihx =>
            rw [MealyMach.run_cons]
            have hs4 : reducerL1_4_4.mach.step 4 x = 4 := by
              rcases show x = 0 ∨ x = 1 by omega with rfl | rfl <;> rfl
            rw [hs4]; exact ihx

private theorem run_reducer_full (w : BinWord) :
    (reducerL1_4_4.mach.run 0 w = 3 ∧
      ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
        w = List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ∧
        (reducerL1_4_4.mach.outTrace 0 w).flatten = List.replicate a 0 ++ List.replicate b 1 ∧
        (reducerL2_4_4.mach.outTrace 0 w).flatten = List.replicate b 0 ++ List.replicate c 1) ∨
    reducerL1_4_4.mach.run 0 w ≠ 3 := by
  have h2 : ∀ u,
      (reducerL1_4_4.mach.run 2 u = 3 ∧ ∃ b c : ℕ, 1 ≤ c ∧
        u = List.replicate b 1 ++ List.replicate c 0 ∧
        (reducerL1_4_4.mach.outTrace 2 u).flatten = List.replicate b 1 ∧
        (reducerL2_4_4.mach.outTrace 2 u).flatten = List.replicate b 0 ++ List.replicate c 1) ∨
      reducerL1_4_4.mach.run 2 u ≠ 3 := by
    intro u; induction u with
    | nil => right; decide
    | cons x xs ih =>
        rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
        · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons,
            MealyMach.outTrace_cons, List.flatten_cons]
          simp only [show reducerL1_4_4.mach.step 2 0 = 3 from rfl,
            show reducerL2_4_4.mach.step 2 0 = 3 from rfl,
            show reducerL1_4_4.mach.out 2 0 = [] from rfl,
            show reducerL2_4_4.mach.out 2 0 = [1] from rfl]
          rcases run_reducer3 xs with ⟨hr, c, hxs, ht1, ht2⟩ | h4
          · left; refine ⟨hr, 0, c + 1, by omega, ?_, ?_, ?_⟩
            · rw [hxs, List.replicate_zero, List.nil_append, List.replicate_succ]
            · simpa using ht1
            · rw [ht2, List.replicate_zero, List.nil_append, List.replicate_succ]; rfl
          · right; rw [h4]; decide
        · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons,
            MealyMach.outTrace_cons, List.flatten_cons]
          simp only [show reducerL1_4_4.mach.step 2 1 = 2 from rfl,
            show reducerL2_4_4.mach.step 2 1 = 2 from rfl,
            show reducerL1_4_4.mach.out 2 1 = [1] from rfl,
            show reducerL2_4_4.mach.out 2 1 = [0] from rfl]
          rcases ih with ⟨hr, b, c, hc, hxs, ht1, ht2⟩ | hne
          · left; refine ⟨hr, b + 1, c, hc, ?_, ?_, ?_⟩
            · rw [hxs, List.replicate_succ, List.cons_append]
            · rw [ht1, List.replicate_succ]; rfl
            · rw [ht2, List.replicate_succ, List.cons_append]; rfl
          · right; exact hne
  have h1 : ∀ u,
      (reducerL1_4_4.mach.run 1 u = 3 ∧ ∃ a b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
        u = List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ∧
        (reducerL1_4_4.mach.outTrace 1 u).flatten = List.replicate a 0 ++ List.replicate b 1 ∧
        (reducerL2_4_4.mach.outTrace 1 u).flatten = List.replicate b 0 ++ List.replicate c 1) ∨
      reducerL1_4_4.mach.run 1 u ≠ 3 := by
    intro u; induction u with
    | nil => right; decide
    | cons x xs ih =>
        rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
        · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons,
            MealyMach.outTrace_cons, List.flatten_cons]
          simp only [show reducerL1_4_4.mach.step 1 0 = 1 from rfl,
            show reducerL2_4_4.mach.step 1 0 = 1 from rfl,
            show reducerL1_4_4.mach.out 1 0 = [0] from rfl,
            show reducerL2_4_4.mach.out 1 0 = [] from rfl]
          rcases ih with ⟨hr, a, b, c, hb, hc, hxs, ht1, ht2⟩ | hne
          · left; refine ⟨hr, a + 1, b, c, hb, hc, ?_, ?_, ?_⟩
            · rw [hxs, List.replicate_succ, List.cons_append, List.cons_append]
            · rw [ht1, List.replicate_succ, List.cons_append]; rfl
            · simpa using ht2
          · right; exact hne
        · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons,
            MealyMach.outTrace_cons, List.flatten_cons]
          simp only [show reducerL1_4_4.mach.step 1 1 = 2 from rfl,
            show reducerL2_4_4.mach.step 1 1 = 2 from rfl,
            show reducerL1_4_4.mach.out 1 1 = [1] from rfl,
            show reducerL2_4_4.mach.out 1 1 = [0] from rfl]
          rcases h2 xs with ⟨hr, b, c, hc, hxs, ht1, ht2⟩ | hne
          · left; refine ⟨hr, 0, b + 1, c, by omega, hc, ?_, ?_, ?_⟩
            · rw [hxs, List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append]
            · rw [ht1, List.replicate_zero, List.nil_append, List.replicate_succ]; rfl
            · rw [ht2, List.replicate_succ, List.cons_append]; rfl
          · right; exact hne
  cases w with
  | nil => right; decide
  | cons x xs =>
      rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
      · rw [MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons,
          MealyMach.outTrace_cons, List.flatten_cons]
        simp only [show reducerL1_4_4.mach.step 0 0 = 1 from rfl,
          show reducerL2_4_4.mach.step 0 0 = 1 from rfl,
          show reducerL1_4_4.mach.out 0 0 = [0] from rfl,
          show reducerL2_4_4.mach.out 0 0 = [] from rfl]
        rcases h1 xs with ⟨hr, a, b, c, hb, hc, hxs, ht1, ht2⟩ | hne
        · left; refine ⟨hr, a + 1, b, c, by omega, hb, hc, ?_, ?_, ?_⟩
          · rw [hxs, List.replicate_succ, List.cons_append, List.cons_append]
          · rw [ht1, List.replicate_succ, List.cons_append]; rfl
          · simpa using ht2
        · right; exact hne
      · right; rw [MealyMach.run_cons, show reducerL1_4_4.mach.step 0 1 = 4 from rfl]
        have h4 : ∀ (u : BinWord), reducerL1_4_4.mach.run 4 u = 4 := by
          intro u; induction u with
          | nil => rfl
          | cons y ys ihy =>
              rw [MealyMach.run_cons]
              have hs4 : reducerL1_4_4.mach.step 4 y = 4 := by
                rcases show y = 0 ∨ y = 1 by omega with rfl | rfl <;> rfl
              rw [hs4]; exact ihy
        rw [h4 xs]; decide

private theorem reducerL1_4_4_run_eq (s : Fin 5) (w : BinWord) :
    reducerL2_4_4.mach.run s w = reducerL1_4_4.mach.run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a t ih =>
      rw [MealyMach.run_cons, MealyMach.run_cons]
      exact ih _

private theorem reducerL1_reach3 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    reducerL1_4_4.mach.run 0 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0) = 3 := by
  have ha1 := replicate_eq_cons_pred ha (0 : Fin 2)
  have hb1 := replicate_eq_cons_pred hb (1 : Fin 2)
  have hc1 := replicate_eq_cons_pred hc (0 : Fin 2)
  have h0 : ∀ n : ℕ, reducerL1_4_4.mach.run 1 (List.replicate n 0) = 1 := by
    intro n; induction n with | zero => rfl | succ n ihn => exact ihn
  have h1 : ∀ n : ℕ, reducerL1_4_4.mach.run 2 (List.replicate n 1) = 2 := by
    intro n; induction n with | zero => rfl | succ n ihn => exact ihn
  have h2 : ∀ n : ℕ, reducerL1_4_4.mach.run 3 (List.replicate n 0) = 3 := by
    intro n; induction n with | zero => rfl | succ n ihn => exact ihn
  rw [ha1, List.cons_append, List.cons_append, MealyMach.run_cons]
  have hs00 : reducerL1_4_4.mach.step 0 0 = 1 := rfl
  rw [hs00, List.append_assoc, MealyMach.run_append, h0 (a - 1), hb1,
    List.cons_append, MealyMach.run_cons]
  have hs11 : reducerL1_4_4.mach.step 1 1 = 2 := rfl
  rw [hs11, MealyMach.run_append, h1 (b - 1), hc1, MealyMach.run_cons]
  exact h2 (c - 1)

/-- `L1_4_4 ∈ DCFL_S`. -/
theorem L1_4_4_isDCFLSimple : IsDCFLSimple L1_4_4 := by
  refine ⟨Fin 5, 1, inferInstance, inferInstance, reducerL1_4_4, fun w => ?_⟩
  dsimp only [TotalMealyTTReducer.AcceptsVia, L1_4_4]
  have hstart : reducerL1_4_4.start = 0 := rfl
  have hq : ∀ s i, reducerL1_4_4.queries s i = [] := fun _ _ => rfl
  have htt : ∀ s vec, reducerL1_4_4.truthTable s vec = (decide (s = 3) && vec 0) := fun _ _ => rfl
  rw [hstart]; simp only [hq, List.append_nil, htt]
  rcases run_reducer_full w with ⟨hr, a, b, c, ha, hb, hc, hw, ho1, _⟩ | hne
  · rw [hr, ho1]; simp only [decide_true, Bool.true_and, propBool_eq_true]
    constructor
    · rintro ⟨a', b', c', ha', hb', hc', hw', hab'⟩
      rcases block_zero_one_zero_inj ha hb hc ha' hb' hc' (hw.symm.trans hw') with
        ⟨ha_eq, hb_eq, _⟩
      exact ⟨a', ha', by rw [ha_eq, hb_eq, hab']⟩
    · rintro ⟨n, _, heq⟩
      rcases bin_zeros_ones_inj heq with ⟨han, hbn⟩
      exact ⟨a, b, c, ha, hb, hc, hw, han.trans hbn.symm⟩
  · have hdec : decide (reducerL1_4_4.mach.run 0 w = 3) = false := decide_eq_false hne
    rw [hdec]; simp only [Bool.false_and, Bool.false_eq_true, iff_false]
    rintro ⟨a, b, c, ha, hb, hc, hw, _⟩
    exact hne (by rw [hw]; exact reducerL1_reach3 ha hb hc)

/-- `L2_4_4 ∈ DCFL_S`. -/
theorem L2_4_4_isDCFLSimple : IsDCFLSimple L2_4_4 := by
  refine ⟨Fin 5, 1, inferInstance, inferInstance, reducerL2_4_4, fun w => ?_⟩
  dsimp only [TotalMealyTTReducer.AcceptsVia, L2_4_4]
  have hstart : reducerL2_4_4.start = 0 := rfl
  have hq : ∀ s i, reducerL2_4_4.queries s i = [] := fun _ _ => rfl
  have htt : ∀ s vec, reducerL2_4_4.truthTable s vec = (decide (s = 3) && vec 0) := fun _ _ => rfl
  rw [hstart, reducerL1_4_4_run_eq]; simp only [hq, List.append_nil, htt]
  rcases run_reducer_full w with ⟨hr, a, b, c, ha, hb, hc, hw, _, ho2⟩ | hne
  · rw [hr, ho2]; simp only [decide_true, Bool.true_and, propBool_eq_true]
    constructor
    · rintro ⟨a', b', c', ha', hb', hc', hw', hbc'⟩
      rcases block_zero_one_zero_inj ha hb hc ha' hb' hc' (hw.symm.trans hw') with
        ⟨_, hb_eq, hc_eq⟩
      exact ⟨b', hb', by rw [hb_eq, hc_eq, hbc']⟩
    · rintro ⟨n, _, heq⟩
      rcases bin_zeros_ones_inj heq with ⟨hbn, hcn⟩
      exact ⟨a, b, c, ha, hb, hc, hw, hbn.trans hcn.symm⟩
  · have hdec : decide (reducerL1_4_4.mach.run 0 w = 3) = false := decide_eq_false hne
    rw [hdec]; simp only [Bool.false_and, Bool.false_eq_true, iff_false]
    rintro ⟨a, b, c, ha, hb, hc, hw, _⟩
    exact hne (by rw [hw]; exact reducerL1_reach3 ha hb hc)

/-- `L1_4_4 ∩ L2_4_4 = L_0n1n0n`. -/
theorem L1_4_4_inter_L2_4_4_eq :
    (fun w => L1_4_4 w ∧ L2_4_4 w) = L_0n1n0n := by
  ext w; constructor
  · rintro ⟨⟨a, b, c, ha, hb, hc, hw, rfl⟩, ⟨a', b', c', ha', hb', hc', hw', hbc⟩⟩
    rcases block_zero_one_zero_inj ha hb hc ha' hb' hc' (hw.symm.trans hw') with ⟨rfl, rfl, rfl⟩
    exact ⟨a, ha, by rw [hw, hbc]⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, n, n, hn, hn, hn, rfl, rfl⟩, ⟨n, n, n, hn, hn, hn, rfl, rfl⟩⟩

private theorem count_true_le_count_one_masked {a : BinWord} {m : List Bool}
    (hlen : m.length = a.length) (himp : ∀ i : ℕ, m[i]? = some true → a[i]? = some 1) :
    m.count true ≤ a.count 1 := by
  induction a generalizing m with
  | nil => cases m with | nil => simp | cons _ _ => simp at hlen
  | cons c t ih =>
      cases m with
      | nil => simp at hlen
      | cons b mt =>
          have hb1 : b = true → c = 1 := fun h => by
            have := himp 0 (by simp [h]); simpa using this
          have hmt := ih (by simp at hlen; omega) fun (i : ℕ) hi => by
            simpa using himp (i + 1) (by simpa using hi)
          cases b with
          | false => simp [List.count_cons]; omega
          | true => simp [hb1 rfl]; omega

private theorem count_true_append_masked {u₁ u₂ : BinWord} {m₁ m₂ : List Bool}
    (hl1 : m₁.length = u₁.length)
    (himp : ∀ i : ℕ, (m₁ ++ m₂)[i]? = some true → (u₁ ++ u₂)[i]? = some 1) :
    (∀ i : ℕ, m₁[i]? = some true → u₁[i]? = some 1) ∧
    (∀ i : ℕ, m₂[i]? = some true → u₂[i]? = some 1) := by
  constructor
  · intro i hi
    by_cases hlt : i < m₁.length
    · have := himp i (by rw [List.getElem?_append_left hlt]; exact hi)
      rwa [List.getElem?_append_left (by omega)] at this
    · have : m₁[i]? = none := List.getElem?_eq_none (by omega)
      rw [this] at hi; cases hi
  · intro i hi
    have := himp (m₁.length + i) (by rw [List.getElem?_append_right (by omega)]; simpa using hi)
    rwa [List.getElem?_append_right (by omega), show m₁.length + i - u₁.length = i by omega] at this

private theorem L_0n1n0n_leading_and_rev {w : BinWord} (hw : L_0n1n0n w) :
    leadingEq 0 w = w.count 1 ∧ leadingEq 0 w.reverse = w.count 1 := by
  rcases hw with ⟨n, hn, rfl⟩
  have h1 := replicate_eq_cons_pred hn (1 : Fin 2)
  have hc : (List.replicate n (0 : Fin 2) ++ List.replicate n 1 ++ List.replicate n 0).count 1 =
      n := by
    simp [List.count_append, List.count_replicate,
      show ((0 : Fin 2) == 1) = false by decide]
  have hrev : (List.replicate n (0 : Fin 2) ++ List.replicate n 1 ++ List.replicate n 0).reverse =
      List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 0 := by
    simp [List.append_assoc]
  have hl : leadingEq 0 (List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 0) = n := by
    rw [List.append_assoc, h1]; exact leadingEq_replicate_append 0 1 (by decide) n _
  rw [hc, hrev, hl]; exact ⟨rfl, rfl⟩

/-- `L_0n1n0n` fails Ogden's pumping lemma, hence is not context-free. -/
theorem L_0n1n0n_not_ogdenCFL : ¬ PNP.Ogden68.IsCFL L_0n1n0n := by
  intro hcfl
  rcases PNP.Ogden68.isCFL_satisfiesOgden hcfl with ⟨p, hp1, hogden⟩
  let z : BinWord := List.replicate p 0 ++ List.replicate p 1 ++ List.replicate p 0
  let mask : List Bool := List.replicate p false ++ List.replicate p true ++ List.replicate p false
  have hz : L_0n1n0n z := ⟨p, hp1, rfl⟩
  have hlen_mz : mask.length = z.length := by simp [mask, z]
  have hcnt_m : p ≤ mask.count true := by simp [mask, List.count_replicate]
  rcases hogden z hz mask hlen_mz hcnt_m with
    ⟨u, v, w, x, y, mU, mV, mW, mX, mY, hsplit, hmsplit, hlU, hlV, hlW, hlX, _, hmvx, _, _, hpump⟩
  have hz_mask : ∀ i : ℕ, mask[i]? = some true → z[i]? = some 1 := by
    intro i hi
    dsimp only [mask, z] at hi ⊢
    by_cases hlt1 : i < p
    · rw [List.append_assoc, List.getElem?_append_left (by simp; exact hlt1)] at hi
      simp [show i < p from hlt1] at hi
    · by_cases hlt2 : i < 2 * p
      · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
          List.getElem?_append_left (by simp; omega)] at hi
        rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
          List.getElem?_append_left (by simp; omega)]
        simp [show i - p < p by omega]
      · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
          List.getElem?_append_right (by simp; omega)] at hi
        simp [List.getElem?_replicate] at hi
  have himp_full : ∀ i : ℕ, (mU ++ mV ++ mW ++ mX ++ mY)[i]? = some true →
      (u ++ v ++ w ++ x ++ y)[i]? = some 1 := by rw [hmsplit, hsplit]; exact hz_mask
  have h0 : ∀ i : ℕ, (mU ++ (mV ++ (mW ++ (mX ++ mY))))[i]? = some true →
      (u ++ (v ++ (w ++ (x ++ y))))[i]? = some 1 := by
    simpa only [List.append_assoc] using himp_full
  have h1 := (count_true_append_masked hlU h0).2
  have hmV_imp := (count_true_append_masked hlV h1).1
  have h2 := (count_true_append_masked hlV h1).2
  have h3 := (count_true_append_masked hlW h2).2
  have hmX_imp := (count_true_append_masked hlX h3).1
  have hmV_le : mV.count true ≤ v.count 1 := count_true_le_count_one_masked hlV hmV_imp
  have hmX_le : mX.count true ≤ x.count 1 := count_true_le_count_one_masked hlX hmX_imp
  have hvx1 : 1 ≤ v.count 1 + x.count 1 := by omega
  let z2 := u ++ PNP.Ogden68.repeatList 2 v ++ w ++ PNP.Ogden68.repeatList 2 x ++ y
  have hz2 : L_0n1n0n z2 := hpump 2
  have hcnt_z1 : z.count 1 = (u ++ v ++ w ++ x ++ y).count 1 := by rw [hsplit]
  have hcnt_z2 : z2.count 1 = z.count 1 + v.count 1 + x.count 1 := by
    simp only [z2, PNP.Ogden68.repeatList_succ, PNP.Ogden68.repeatList_zero, List.append_nil,
      hcnt_z1, List.count_append]
    omega
  have h1_lt : z.count 1 < z2.count 1 := by omega
  have hspec1 := L_0n1n0n_leading_and_rev hz
  have hspec2 := L_0n1n0n_leading_and_rev hz2
  have hv_no1 : (1 : Fin 2) ∉ v := by
    intro h1v
    have hlead : leadingEq 0 z2 = leadingEq 0 z := by
      have hz_eq : z = (u ++ v) ++ (w ++ x ++ y) := by rw [← hsplit]; simp [List.append_assoc]
      have hz2_eq : z2 = (u ++ v) ++ (v ++ w ++ x ++ x ++ y) := by
        simp [z2, PNP.Ogden68.repeatList_succ, PNP.Ogden68.repeatList_zero, List.append_assoc]
      have hex : ∃ b ∈ u ++ v, b ≠ (0 : Fin 2) := ⟨1, List.mem_append_right u h1v, by decide⟩
      have hhex : (∃ b ∈ u ++ v, b ≠ (0 : Fin 2)) ↔ True := iff_true_intro hex
      have h1 : leadingEq 0 z2 = leadingEq 0 (u ++ v) := by
        rw [hz2_eq, leadingEq_append_mem]; simp only [hhex, ↓reduceIte]
      have h2 : leadingEq 0 z = leadingEq 0 (u ++ v) := by
        rw [hz_eq, leadingEq_append_mem]; simp only [hhex, ↓reduceIte]
      exact h1.trans h2.symm
    omega
  have hx_no1 : (1 : Fin 2) ∉ x := by
    intro h1x
    have hlead_rev : leadingEq 0 z2.reverse = leadingEq 0 z.reverse := by
      have hzr : z.reverse =
          (y.reverse ++ x.reverse) ++ (w.reverse ++ v.reverse ++ u.reverse) := by
        rw [← hsplit]; simp [List.append_assoc]
      have hz2r : z2.reverse =
          (y.reverse ++ x.reverse) ++
            (x.reverse ++ w.reverse ++ v.reverse ++ v.reverse ++ u.reverse) := by
        simp [z2, PNP.Ogden68.repeatList_succ, PNP.Ogden68.repeatList_zero, List.append_assoc]
      have hex : ∃ b ∈ y.reverse ++ x.reverse, b ≠ (0 : Fin 2) :=
        ⟨1, List.mem_append_right _ (List.mem_reverse.mpr h1x), by decide⟩
      have hhex : (∃ b ∈ y.reverse ++ x.reverse, b ≠ (0 : Fin 2)) ↔ True := iff_true_intro hex
      have h1 : leadingEq 0 z2.reverse = leadingEq 0 (y.reverse ++ x.reverse) := by
        rw [hz2r, leadingEq_append_mem]; simp only [hhex, ↓reduceIte]
      have h2 : leadingEq 0 z.reverse = leadingEq 0 (y.reverse ++ x.reverse) := by
        rw [hzr, leadingEq_append_mem]; simp only [hhex, ↓reduceIte]
      exact h1.trans h2.symm
    omega
  have hv0 : v.count 1 = 0 := List.count_eq_zero.mpr hv_no1
  have hx0 : x.count 1 = 0 := List.count_eq_zero.mpr hx_no1
  omega

/-- `L_0n1n0n ∉ GJLZ24.IsDCFL`. -/
theorem L_0n1n0n_not_gjlz24_isDCFL : ¬ GJLZ24.IsDCFL L_0n1n0n := by
  intro h
  have hat := (gjlz24_isDCFL_to_atlasDCFL L_0n1n0n h).isContextFree
  exact L_0n1n0n_not_ogdenCFL ((PNP.BinaryDCFL.isContextFree_iff_ogdenCFL L_0n1n0n).mp hat)

/-- `L_0n1n0n ∉ DCFL_S`. -/
theorem L_0n1n0n_not_isDCFLSimple : ¬ IsDCFLSimple L_0n1n0n :=
  fun h => L_0n1n0n_not_gjlz24_isDCFL (isDCFLSimple_implies_gjlz24_isDCFL h)

/-- `Proposition 4.4` full bundle: non-closure of `DCFL_S` and `DCFL` under
concatenation, intersection, and union. -/
theorem prop_4_4_nonclosure :
    (IsDCFLSimple L_hash ∧ ¬ IsDCFLSimple L_hash_sq) ∧
    (IsDCFLSimple A_cat_4_4 ∧ IsDCFLSimple B_cat_4_4 ∧
      GJLZ24.IsDCFL A_cat_4_4 ∧ GJLZ24.IsDCFL B_cat_4_4 ∧
      ¬ GJLZ24.IsDCFL (A_cat_4_4 * B_cat_4_4) ∧ ¬ IsDCFLSimple (A_cat_4_4 * B_cat_4_4)) ∧
    (IsDCFLSimple L1_4_4 ∧ IsDCFLSimple L2_4_4 ∧
      GJLZ24.IsDCFL L1_4_4 ∧ GJLZ24.IsDCFL L2_4_4 ∧
      ¬ GJLZ24.IsDCFL (fun w => L1_4_4 w ∧ L2_4_4 w) ∧
      ¬ IsDCFLSimple (fun w => L1_4_4 w ∧ L2_4_4 w)) ∧
    (IsDCFLSimple L1_4_4ᶜ ∧ IsDCFLSimple L2_4_4ᶜ ∧
      GJLZ24.IsDCFL L1_4_4ᶜ ∧ GJLZ24.IsDCFL L2_4_4ᶜ ∧
      ¬ GJLZ24.IsDCFL (L1_4_4ᶜ + L2_4_4ᶜ) ∧
      ¬ IsDCFLSimple (L1_4_4ᶜ + L2_4_4ᶜ)) := by
  have h1_d := isDCFLSimple_implies_gjlz24_isDCFL L1_4_4_isDCFLSimple
  have h2_d := isDCFLSimple_implies_gjlz24_isDCFL L2_4_4_isDCFLSimple
  have h1c_s := prop_4_3_compl L1_4_4_isDCFLSimple
  have h2c_s := prop_4_3_compl L2_4_4_isDCFLSimple
  have h1c_d := gjlz24_isDCFL_compl h1_d
  have h2c_d := gjlz24_isDCFL_compl h2_d
  have hinter_d : ¬ GJLZ24.IsDCFL (fun w => L1_4_4 w ∧ L2_4_4 w) := by
    rw [L1_4_4_inter_L2_4_4_eq]; exact L_0n1n0n_not_gjlz24_isDCFL
  have hinter_s : ¬ IsDCFLSimple (fun w => L1_4_4 w ∧ L2_4_4 w) :=
    fun h => hinter_d (isDCFLSimple_implies_gjlz24_isDCFL h)
  have hunion_d : ¬ GJLZ24.IsDCFL (L1_4_4ᶜ + L2_4_4ᶜ) := by
    intro hu
    have hcc := gjlz24_isDCFL_compl hu
    have hinter_cc : GJLZ24.IsDCFL (fun w => L1_4_4 w ∧ L2_4_4 w) := by
      have heq : (L1_4_4ᶜ + L2_4_4ᶜ)ᶜ = (fun w => L1_4_4 w ∧ L2_4_4 w) :=
        funext fun w => propext (by change ¬ (¬ L1_4_4 w ∨ ¬ L2_4_4 w) ↔ _; tauto)
      rwa [← heq]
    exact hinter_d hinter_cc
  have hunion_s : ¬ IsDCFLSimple (L1_4_4ᶜ + L2_4_4ᶜ) :=
    fun h => hunion_d (isDCFLSimple_implies_gjlz24_isDCFL h)
  exact ⟨⟨mealyTTReduces_refl L_hash, L_hash_sq_not_isDCFLSimple⟩,
    dcfl_and_dcflSimple_not_closed_mul,
    ⟨L1_4_4_isDCFLSimple, L2_4_4_isDCFLSimple, h1_d, h2_d, hinter_d, hinter_s⟩,
    ⟨h1c_s, h2c_s, h1c_d, h2c_d, hunion_d, hunion_s⟩⟩

/-- Combined `Proposition 4` bundle (`Prop 4.1`, `Prop 4.2`, `Prop 4.3`, `Prop 4.4`). -/
theorem prop_4_bundle :
    (∀ {α : Type} {L : Language α}, Language.IsRegular L → IsDCFLSimple L) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      IsDCFLSimple L → GJLZ24.IsDCFL L) ∧
    (GJLZ24.IsDCFL L_R ∧ ¬ IsDCFLSimple L_R) ∧
    (∀ {α : Type} {L : Language α}, IsDCFLSimple L → IsDCFLSimple Lᶜ) ∧
    (∀ {α : Type} {L R_lang : Language α},
      IsDCFLSimple L → Language.IsRegular R_lang → IsDCFLSimple (fun w => L w ∧ R_lang w)) ∧
    (∀ {α : Type} {L R_lang : Language α},
      IsDCFLSimple L → Language.IsRegular R_lang → IsDCFLSimple (L + R_lang)) ∧
    (¬ IsDCFLSimple L_hash_sq ∧ ¬ GJLZ24.IsDCFL (A_cat_4_4 * B_cat_4_4) ∧
      ¬ GJLZ24.IsDCFL (fun w => L1_4_4 w ∧ L2_4_4 w) ∧ ¬ GJLZ24.IsDCFL (L1_4_4ᶜ + L2_4_4ᶜ)) :=
  ⟨fun h => prop_4_1_isRegular_implies_isDCFLSimple h,
    fun h => isDCFLSimple_implies_gjlz24_isDCFL h,
    ⟨L_R_gjlz24_isDCFL, L_R_not_isDCFLSimple⟩,
    fun h => prop_4_3_compl h,
    fun hL hR => prop_4_3_inter_regular hL hR,
    fun hL hR => prop_4_3_add_regular hL hR,
    ⟨L_hash_sq_not_isDCFLSimple, dcfl_and_dcflSimple_not_closed_mul.2.2.2.2.1,
      prop_4_4_nonclosure.2.2.1.2.2.2.2.1, prop_4_4_nonclosure.2.2.2.2.2.2.2.1⟩⟩

end Prop44Section

/-! ## 4. Main Characterization, Strict Hierarchy, Witnesses, Negative Controls, and Scope -/

section MainTheoremsSection

/-- Defining equivalence of `IsDCFLSimple L` with both total and partial Mealy
truth-table reductions to `L_#` (`Lemma 2`). -/
theorem dcflSimple_iff_reduces_L_hash {α : Type} (L : Language α) :
    IsDCFLSimple L ↔ MealyTTReduces L L_hash ∧ PartialMealyTTReduces L L_hash :=
  ⟨fun h => ⟨h, (partialMealyTTReduces_iff_mealyTTReduces L L_hash).mpr h⟩, fun h => h.1⟩

/-- `Corollary 3` for `BinaryDCFL.IsDeterministicContextFree`: every non-regular
deterministic context-free language reduces `L_# ≤_tt^A L` via a `3`-state partial
(and totalized `4`-state) Mealy truth-table transducer. -/
theorem cor3_of_atlasDCFL_not_isRegular {α : Type} [Fintype α] [DecidableEq α]
    {L : Language α} (hDCFL : BinaryDCFL.IsDeterministicContextFree L)
    (hNReg : ¬ Language.IsRegular L) :
    PartialMealyTTReduces L_hash L ∧ MealyTTReduces L_hash L :=
  cor3_of_gjlz24_isDCFL_not_isRegular (atlasDCFL_to_gjlz24_isDCFL L hDCFL) hNReg

/-- Strict hierarchy `REG ⊊ DCFL_S ⊊ DCFL` under `GJLZ24.IsDCFL`. -/
theorem jancar_sima_strict_hierarchy_gjlz24 :
    (∀ {α : Type} {L : Language α}, Language.IsRegular L → IsDCFLSimple L) ∧
    (IsDCFLSimple L_hash ∧ ¬ Language.IsRegular L_hash) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      IsDCFLSimple L → GJLZ24.IsDCFL L) ∧
    (GJLZ24.IsDCFL L_R ∧ ¬ IsDCFLSimple L_R) :=
  ⟨fun h => prop_4_1_isRegular_implies_isDCFLSimple h,
    ⟨mealyTTReduces_refl L_hash, L_hash_not_isRegular⟩,
    fun h => isDCFLSimple_implies_gjlz24_isDCFL h,
    ⟨L_R_gjlz24_isDCFL, L_R_not_isDCFLSimple⟩⟩

/-- Strict hierarchy `REG ⊊ DCFL_S ⊊ DCFL ⊊ CFL` under `BinaryDCFL`. -/
theorem jancar_sima_strict_hierarchy_atlas :
    (∀ {α : Type} {L : Language α}, Language.IsRegular L → IsDCFLSimple L) ∧
    (IsDCFLSimple L_hash ∧ ¬ Language.IsRegular L_hash) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      IsDCFLSimple L → BinaryDCFL.IsDeterministicContextFree L) ∧
    (BinaryDCFL.IsDeterministicContextFree L_R ∧ ¬ IsDCFLSimple L_R) ∧
    (∀ {α : Type} {L : Language α}, BinaryDCFL.IsDeterministicContextFree L → L.IsContextFree) ∧
    (BinaryDCFL.L_n2n.IsContextFree ∧ ¬ BinaryDCFL.IsDeterministicContextFree BinaryDCFL.L_n2n) :=
  ⟨fun h => prop_4_1_isRegular_implies_isDCFLSimple h, ⟨mealyTTReduces_refl L_hash, L_hash_not_isRegular⟩,
    fun h => gjlz24_isDCFL_to_atlasDCFL _ (isDCFLSimple_implies_gjlz24_isDCFL h),
    ⟨gjlz24_isDCFL_to_atlasDCFL _ L_R_gjlz24_isDCFL, L_R_not_isDCFLSimple⟩,
    fun h => h.isContextFree,
    ⟨BinaryDCFL.isContextFree_L_n2n, BinaryDCFL.not_isDeterministicContextFree_L_n2n⟩⟩

/-- Positive concrete `3`-state partial Mealy witness: `cor3PartialReducer` has `Fin 3` states
and reduces `L_hash` to `L_hash` with `u = []`, `v = []`, `x = [0]`, `y = [1]`, `z = []`. -/
theorem cor3_concrete_3state_L_hash_witness :
    MealyTTReduces L_hash L_hash ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (L_hash ([] ++ repeatList m [0] ++ [] ++ repeatList n [1] ++ []) ↔
        (Cor3Cmp.eq.eval m n ^^ false) = true)) := by
  have hrep : ∀ (x : Fin 2) (m : ℕ), repeatList m [x] = List.replicate m x := fun x m => by
    induction m with | zero => rfl | succ m ih => simp [repeatList, ih, List.replicate_succ]
  refine ⟨mealyTTReduces_refl L_hash, fun m n hm _ => ?_⟩
  simp only [List.nil_append, List.append_nil, hrep, Cor3Cmp.eval, Bool.xor_false, decide_eq_true_eq]
  exact ⟨fun ⟨k, _, hk⟩ => (bin_zeros_ones_inj hk).1.trans (bin_zeros_ones_inj hk).2.symm,
    fun h => ⟨m, hm, h ▸ rfl⟩⟩

/-- Positive concrete binary word witnesses for `L_hash`, `L_hash_sq`, and `L_R`. -/
theorem concrete_word_witnesses :
    L_hash [0, 1] ∧ L_hash [0, 0, 1, 1] ∧ ¬ L_hash [0, 0, 1] ∧
    L_hash_sq [0, 1, 0, 1] ∧ L_R [0, 1, 2, 1, 0] := by
  refine ⟨⟨1, le_rfl, rfl⟩, ⟨2, by omega, rfl⟩, ?_, ?_, ⟨[0, 1], rfl⟩⟩
  · rintro ⟨n, _, hn⟩
    have hlen := congrArg List.length hn
    simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at hlen; omega
  · rw [mem_L_hash_sq_iff]; exact ⟨1, 1, le_rfl, le_rfl, rfl⟩

private theorem dfa_evalFrom_append {α σ : Type} (D : DFA α σ) (q : σ) (u v : List α) :
    D.evalFrom q (u ++ v) = D.evalFrom (D.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append, DFA.evalFrom_cons]; exact ih (D.step q a)

/-- Negative control: Mealy truth-table reductions preserve regularity, so `L_hash`
cannot reduce via `≤_tt^A` to a regular language. -/
theorem mealyTTReduces_regular_preserves {α β : Type} {L : Language α} {R_lang : Language β}
    (hred : MealyTTReduces L R_lang) (hReg : Language.IsRegular R_lang) : Language.IsRegular L := by
  rcases hred with ⟨S, k, hFS, hDS, R, hR⟩
  rcases hReg with ⟨σ, hFσ, D, rfl⟩
  let _ := hFS; let _ := hDS; let _ := hFσ
  let D_comp : DFA α (S × (Fin k → σ)) :=
    { start := (R.start, fun _ => D.evalFrom D.start [])
      step := fun ⟨s, vec⟩ a => (R.mach.step s a, fun i => D.evalFrom (vec i) (R.mach.out s a))
      accept := { p | R.truthTable p.1
        (fun i => propBool (D.evalFrom (p.2 i) (R.queries p.1 i) ∈ D.accept)) = true } }
  have heval : ∀ (w : List α) (s : S) (vec : Fin k → σ),
      D_comp.evalFrom (s, vec) w =
        (R.mach.run s w, fun i => D.evalFrom (vec i) (R.mach.outTrace s w).flatten) := by
    intro w; induction w with
    | nil => intro s vec; rfl
    | cons a u ih =>
        intro s vec
        simp only [DFA.evalFrom_cons, MealyMach.run_cons, MealyMach.outTrace_cons, List.flatten_cons, D_comp]
        rw [ih (R.mach.step s a) (fun i => D.evalFrom (vec i) (R.mach.out s a))]
        refine Prod.ext rfl (funext fun i => (dfa_evalFrom_append D (vec i) _ _).symm)
  refine ⟨S × (Fin k → σ), inferInstance, D_comp, ?_⟩
  ext w; change D_comp.evalFrom D_comp.start w ∈ D_comp.accept ↔ L w
  rw [show D_comp.start = (R.start, fun _ => D.evalFrom D.start []) from rfl, heval w R.start _, hR w]
  change (R.truthTable (R.mach.run R.start w) (fun i => propBool
    (D.evalFrom (D.evalFrom D.start (R.mach.outTrace R.start w).flatten)
      (R.queries (R.mach.run R.start w) i) ∈ D.accept)) = true) ↔ R.AcceptsVia D.accepts w
  simp only [TotalMealyTTReducer.AcceptsVia]
  have hfun : (fun i => propBool (D.evalFrom (D.evalFrom D.start
      (R.mach.outTrace R.start w).flatten) (R.queries (R.mach.run R.start w) i) ∈ D.accept)) =
      (fun i => propBool (D.accepts ((R.mach.outTrace R.start w).flatten ++
        R.queries (R.mach.run R.start w) i))) := by
    funext i; rw [← dfa_evalFrom_append]; rfl
  rw [hfun]

/-- Negative control: `L_hash` does not `≤_tt^A`-reduce to any regular language
(in particular not to `∅`). -/
theorem L_hash_not_reduces_to_regular {β : Type} {R_lang : Language β}
    (hReg : Language.IsRegular R_lang) : ¬ MealyTTReduces L_hash R_lang :=
  fun h => L_hash_not_isRegular (mealyTTReduces_regular_preserves h hReg)

/-- Unified scope record summarizing the Jančar–Šíma (MFCS '21) formalization. -/
structure JancarSima21ScopeRecord : Prop where
  -- `Lemma 2`: partial and total Mealy truth-table reductions coincide.
  lemma2_partial_iff_total :
    ∀ {α β : Type} (A : Language α) (B : Language β), PartialMealyTTReduces A B ↔ MealyTTReduces A B
  -- `Theorem 1` & `Corollary 3`: every non-regular DCFL computes `L_#` via `≤_tt^A`.
  cor3_simplest_nonreg :
    ∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      GJLZ24.IsDCFL L → ¬ Language.IsRegular L → PartialMealyTTReduces L_hash L ∧ MealyTTReduces L_hash L
  -- `GJLZ24 ↔ BinaryDCFL` equivalence on finite alphabets.
  gjlz_atlas_equiv :
    ∀ {α : Type} [Fintype α] [DecidableEq α] (L : Language α),
      GJLZ24.IsDCFL L ↔ BinaryDCFL.IsDeterministicContextFree L
  -- `Proposition 4.1`: `REG ⊆ DCFL_S`.
  prop41_reg_subset_simple : ∀ {α : Type} {L : Language α}, Language.IsRegular L → IsDCFLSimple L
  -- `Proposition 4.2`: `DCFL_S ⊊ DCFL` (`L_R ∈ DCFL \ DCFL_S`).
  prop42_simple_strict_subset_dcfl :
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α}, IsDCFLSimple L → GJLZ24.IsDCFL L) ∧
    (GJLZ24.IsDCFL L_R ∧ ¬ IsDCFLSimple L_R)
  -- `Proposition 4.3`: Boolean complement and regular intersection/union closure of `DCFL_S`.
  prop43_closure :
    (∀ {α : Type} {L : Language α}, IsDCFLSimple L → IsDCFLSimple Lᶜ) ∧
    (∀ {α : Type} {L R_lang : Language α},
      IsDCFLSimple L → Language.IsRegular R_lang → IsDCFLSimple (fun w => L w ∧ R_lang w)) ∧
    (∀ {α : Type} {L R_lang : Language α},
      IsDCFLSimple L → Language.IsRegular R_lang → IsDCFLSimple (L + R_lang))
  -- `Proposition 4.4`: non-closure of `DCFL_S` and `DCFL` under `*`, `∩`, `∪`.
  prop44_nonclosure :
    ¬ IsDCFLSimple L_hash_sq ∧ ¬ GJLZ24.IsDCFL (A_cat_4_4 * B_cat_4_4) ∧
    ¬ GJLZ24.IsDCFL (fun w => L1_4_4 w ∧ L2_4_4 w) ∧ ¬ GJLZ24.IsDCFL (L1_4_4ᶜ + L2_4_4ᶜ)

/-- Canonical inhabitant of `JancarSima21ScopeRecord`. -/
theorem jancarSima21ScopeRecord_witness : JancarSima21ScopeRecord :=
  ⟨partialMealyTTReduces_iff_mealyTTReduces, fun hD hNR => cor3_of_gjlz24_isDCFL_not_isRegular hD hNR,
    gjlz24_isDCFL_iff_atlasDCFL, fun h => prop_4_1_isRegular_implies_isDCFLSimple h,
    ⟨fun h => isDCFLSimple_implies_gjlz24_isDCFL h, ⟨L_R_gjlz24_isDCFL, L_R_not_isDCFLSimple⟩⟩,
    ⟨fun h => prop_4_3_compl h, fun hL hR => prop_4_3_inter_regular hL hR,
      fun hL hR => prop_4_3_add_regular hL hR⟩,
    ⟨L_hash_sq_not_isDCFLSimple, dcfl_and_dcflSimple_not_closed_mul.2.2.2.2.1,
      prop_4_4_nonclosure.2.2.1.2.2.2.2.1, prop_4_4_nonclosure.2.2.2.2.2.2.2.1⟩⟩

end MainTheoremsSection

end PNP.JancarSima21
