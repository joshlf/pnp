/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Halting
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import PNP.MF71AutomataSuccinctnessCore

/-!
# Meyer–Fischer (`1971`) Grammar Succinctness and Non-Recursive Tradeoff Core

This module formalizes the abstract descriptional-complexity framework, the single-tape Turing
machine computation-history CFG encoding (`nonValCompCFG`), and Flagship Theorem 1 of A. R. Meyer
and M. J. Fischer, *Economy of description by automata, grammars, and formal systems*, 12th Annual
Symposium on Switching and Automata Theory (SWAT 1971), pp. 188–191,
`doi:10.1109/swat.1971.11`.

## Main Definitions and Theorems

1. **Abstract descriptional complexity systems (`DescSystem`, `BoundedTradeoff`):** formalizes an
   effective family of descriptions `d : ℕ` with semantics `sem d : Language α` and description
   size `size d : ℕ`, together with computability helpers for bounded quantification and finite
   list conjunctions of r.e. predicates.
2. **Concrete finite single-tape Turing machines (`FinTM0`) and universal compilation
   (`exists_universal_finTM0`):** compiles the universal partial recursive function on
   `Nat.Partrec.Code` through Mathlib's `ToPartrec`, `PartrecToTM2`, `TM2to1`, and `TM1to0`
   pipeline into a single fixed finite single-tape machine with a primitive recursive input encoder
   whose halting predicate agrees with `Nat.Partrec.Code.eval`.
3. **Computation-history CFG encoding (`nonValCompCFG`):** using the CFG combinators from
   `PNP.MF71AutomataSuccinctnessCore`, constructs for any `FinTM0` machine `M` and input `x` an
   explicit `ContextFreeGrammar` over `HistSym mΓ mQ` whose language is `Set.univ` when `M` does
   not halt on `x` and `Set.univ \ {validHistOf M x t}` when `M` halts on `x` at step `t`
   (`nonValCompCFG_language_of_not_halts`, `nonValCompCFG_language_of_haltsAt`), hence always
   regular (`nonValCompCFG_isRegular`) with linear size in `x.length` (`nonValCompCFG_size_le`).
4. **Flagship Theorem 1 (`mf71_nonrecursive_cfg_vs_dfa_tradeoff`):** for every total computable
   function `f : ℕ → ℕ`, there exists a context-free grammar `G` recognizing a regular language
   such that every equivalent finite DFA has strictly more than `f (cfgSize G)` states, alongside
   undecidability of CFG universality (`cfg_universality_undecidable`).
-/

namespace PNP.MF71GrammarAndNonRecursiveCore

open scoped Computability
open PNP.MF71AutomataSuccinctnessCore

/-! ## Section 1: Abstract Descriptional Complexity Systems and Computability Helpers -/

/-- An abstract descriptional complexity system over alphabet `α`: natural-number descriptions
`d : ℕ` with language semantics `sem d : Language α` and description size `size d : ℕ`. -/
structure DescSystem (α : Type) where
  -- Language denoted by description `d`.
  sem : ℕ → Language α
  -- Description size of `d`.
  size : ℕ → ℕ

/-- The class of languages representable in descriptional system `S`. -/
def DescSystem.Langs {α : Type} (S : DescSystem α) : Set (Language α) :=
  { L | ∃ d : ℕ, S.sem d = L }

/-- Assertion that `f : ℕ → ℕ` upper-bounds the representation size tradeoff from `S₁` to `S₂`
on the intersection `S₁.Langs ∩ S₂.Langs`. -/
def BoundedTradeoff {α : Type} (S₁ S₂ : DescSystem α) (f : ℕ → ℕ) : Prop :=
  ∀ d₁ : ℕ, S₁.sem d₁ ∈ S₂.Langs →
    ∃ d₂ : ℕ, S₂.sem d₂ = S₁.sem d₁ ∧ S₂.size d₂ ≤ f (S₁.size d₁)

/-- Any function from a finite type `Fin k` to a `Primcodable` type is primitive recursive. -/
theorem primrec_of_fin {k : ℕ} {β : Type*} [Primcodable β] (f : Fin k → β) : Primrec f := by
  rw [← Primrec.encode_iff]
  let tbl : List ℕ := List.ofFn (fun j : Fin k => Encodable.encode (f j))
  have hget : Primrec (fun i : Fin k =>
      Option.casesOn (motive := fun _ => ℕ) (tbl[i.val]?) 0 (fun b => b)) :=
    Primrec.option_casesOn
      ((Primrec.list_getElem?₁ tbl).comp Primrec.fin_val)
      (Primrec.const 0) Primrec₂.right
  refine hget.of_eq fun i => ?_
  simp [tbl, i.isLt]

/-- Any binary function on finite types `Fin k₁ × Fin k₂` is primitive recursive. -/
theorem primrec₂_of_fin {k₁ k₂ : ℕ} {β : Type*} [Primcodable β]
    (f : Fin k₁ → Fin k₂ → β) : Primrec₂ f := by
  let g : Fin (k₁ * k₂) → β := fun idx =>
    f ⟨idx.val / k₂, Nat.div_lt_of_lt_mul (Nat.mul_comm k₁ k₂ ▸ idx.isLt)⟩
      ⟨idx.val % k₂, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by
        have hlt : idx.val < k₁ * k₂ := idx.isLt
        have hzero : k₁ * k₂ = 0 := by simp [h0]
        omega))⟩
  have hg : Primrec g := primrec_of_fin g
  have hpair : Primrec (fun p : Fin k₁ × Fin k₂ =>
      (⟨p.1.val * k₂ + p.2.val, by
        have h1 : p.1.val + 1 ≤ k₁ := p.1.isLt
        have h2 : p.2.val < k₂ := p.2.isLt
        have hmul : (p.1.val + 1) * k₂ ≤ k₁ * k₂ := Nat.mul_le_mul_right k₂ h1
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega⟩ : Fin (k₁ * k₂))) := by
    rw [← Primrec.fin_val_iff]
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fin_val.comp Primrec.fst) (Primrec.const k₂))
      (Primrec.fin_val.comp Primrec.snd)
  refine (hg.comp hpair).of_eq fun p => ?_
  have hk2 : 0 < k₂ := Nat.pos_of_ne_zero (fun h0 => by have := p.2.isLt; omega)
  have hdiv : (p.1.val * k₂ + p.2.val) / k₂ = p.1.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hk2, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
  have hmod : (p.1.val * k₂ + p.2.val) % k₂ = p.2.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  simp only [g]
  congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]

/-- Evaluating `(L a).any (p a)` is computable whenever `L` and `p` are computable. -/
theorem computable_list_any_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} (hL : Computable L)
    {p : α → β → Bool} (hp : Computable₂ p) :
    Computable (fun a => (L a).any (p a)) := by
  have hgetFn : Computable (fun q : List β × ℕ => q.1[q.2]?) := Computable.list_getElem?
  have hpFn : Computable (fun q : α × β => p q.1 q.2) := hp
  have horFn : Computable (fun q : Bool × Bool => q.1 || q.2) := Primrec.or.to_comp
  have hprojA : Computable (fun r : α × (ℕ × Bool) => r.1) := Computable.fst
  have hprojK : Computable (fun r : α × (ℕ × Bool) => r.2.1) := Computable.fst.comp Computable.snd
  have hprojB : Computable (fun r : α × (ℕ × Bool) => r.2.2) := Computable.snd.comp Computable.snd
  have hget := hgetFn.comp (Computable.pair (hL.comp hprojA) hprojK)
  have hpb : Computable₂ (fun (r : α × (ℕ × Bool)) (b : β) => p r.1 b) :=
    hpFn.comp (Computable.pair (hprojA.comp Computable.fst) Computable.snd)
  have hitem := Computable.option_casesOn hget (Computable.const false) hpb
  have hstep : Computable₂ (fun (a : α) (kb : ℕ × Bool) =>
      kb.2 || Option.casesOn (motive := fun _ => Bool) ((L a)[kb.1]?) false (fun b => p a b)) :=
    (horFn.comp (Computable.pair hprojB hitem)).of_eq fun ⟨a, k, b⟩ => by
      cases h : (L a)[k]? <;> simp [h]
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp.comp hL) (Computable.const false) hstep
  refine hrec.of_eq fun a => ?_
  have htake : ∀ n : ℕ,
      Nat.rec (motive := fun _ => Bool) false
        (fun k acc => acc || Option.casesOn (motive := fun _ => Bool) ((L a)[k]?) false (fun b => p a b))
        n = ((L a).take n).any (p a) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [ih]
      by_cases hlt : k < (L a).length
      · rw [List.take_succ_eq_append_getElem hlt, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false, List.getElem?_eq_getElem hlt]
      · rw [List.take_of_length_le (Nat.le_of_not_lt hlt),
          List.take_of_length_le (by omega : (L a).length ≤ k + 1),
          List.getElem?_eq_none (Nat.le_of_not_lt hlt), Bool.or_false]
  simpa using htake (L a).length

/-- Bounded existential quantification over a computable predicate on `ℕ` is computable. -/
theorem computablePred_exists_lt {α : Type*} [Primcodable α]
    {P : α → ℕ → Prop} (hP : ComputablePred (fun p : α × ℕ => P p.1 p.2))
    {B : α → ℕ} (hB : Computable B) :
    ComputablePred (fun a => ∃ t < B a, P a t) := by
  classical
  obtain ⟨hdec, hcomp⟩ := hP
  have hany : Computable (fun a =>
      (List.range (B a)).any (fun t => @decide (P a t) (hdec (a, t)))) :=
    computable_list_any_bool (Primrec.list_range.to_comp.comp hB) hcomp
  refine ⟨inferInstance, hany.of_eq fun a => ?_⟩
  by_cases hex : ∃ t < B a, P a t
  · rw [decide_eq_true hex]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact hex
  · rw [decide_eq_false hex]
    simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact hex

/-! ## Section 2: Concrete Finite Single-Tape Turing Machines (`FinTM0`) and Universal Machine -/

/-- A concrete finite single-tape Turing machine (Post–Turing `TM0` model) with:
- Tape alphabet `Fin (mΓ + 1)` where `0` is the blank symbol,
- State set `Fin (mQ + 1)` where `0` is the initial state,
- Deterministic transition table `step`. -/
structure FinTM0 (mΓ mQ : ℕ) where
  -- Deterministic transition function: `none` halts; `some (q', s)` executes `s` and enters `q'`.
  step : Fin (mQ + 1) → Fin (mΓ + 1) → Option (Fin (mQ + 1) × Turing.TM0.Stmt (Fin (mΓ + 1)))

/-- Configuration symbol of a `FinTM0 mΓ mQ`: either a tape symbol `inl a` or a state `inr q`. -/
abbrev CfgSym (mΓ mQ : ℕ) : Type :=
  Fin (mΓ + 1) ⊕ Fin (mQ + 1)

/-- History alphabet of a `FinTM0 mΓ mQ`: configuration symbols plus alternating block separators
`sep0` (preceding forward even-step configurations) and `sep1` (preceding reversed odd-step
configurations). -/
inductive HistSym (mΓ mQ : ℕ) : Type
  | sym : CfgSym mΓ mQ → HistSym mΓ mQ
  | sep0 : HistSym mΓ mQ
  | sep1 : HistSym mΓ mQ
deriving DecidableEq

/-- `Fintype` instance for `HistSym mΓ mQ`. -/
instance instFintypeHistSym (mΓ mQ : ℕ) : Fintype (HistSym mΓ mQ) :=
  Fintype.ofEquiv (Option (Option (CfgSym mΓ mQ)))
    { toFun := fun
        | none => .sep0
        | some none => .sep1
        | some (some s) => .sym s
      invFun := fun
        | .sep0 => none
        | .sep1 => some none
        | .sym s => some (some s)
      left_inv := fun x => by rcases x with _ | _ | s <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Initial configuration string for input `x : List (Fin (mΓ + 1))` with one leading blank buffer
and one trailing blank buffer: `[0, q₀, c₀, ..., 0]`. -/
def initCfg {mΓ mQ : ℕ} (x : List (Fin (mΓ + 1))) : List (CfgSym mΓ mQ) :=
  [.inl 0, .inr 0] ++ (if x = [] then [.inl 0] else x.map Sum.inl) ++ [.inl 0]

/-- Well-formed forward configuration predicate: `u = L.map inl ++ [inl d, inr q, inl c] ++ R.map inl`,
so there is a unique state symbol `q` with at least one tape symbol on each side. -/
def IsForwardCfg {mΓ mQ : ℕ} (u : List (CfgSym mΓ mQ)) : Prop :=
  ∃ (L R : List (Fin (mΓ + 1))) (d c : Fin (mΓ + 1)) (q : Fin (mQ + 1)),
    u = L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl

/-- Extract all tape symbols from a pure-tape prefix; returns `none` if a state symbol occurs. -/
def toTapeList {mΓ mQ : ℕ} : List (CfgSym mΓ mQ) → Option (List (Fin (mΓ + 1)))
  | [] => some []
  | .inl a :: rest => (toTapeList rest).map (a :: ·)
  | .inr _ :: _ => none

/-- `toTapeList u = some L` iff `u = L.map Sum.inl`. -/
theorem toTapeList_eq_some {mΓ mQ : ℕ} (u : List (CfgSym mΓ mQ)) (L : List (Fin (mΓ + 1))) :
    toTapeList u = some L ↔ u = L.map Sum.inl := by
  induction u generalizing L with
  | nil =>
    simp only [toTapeList, Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro h; cases L <;> simp_all
  | cons s u ih =>
    cases s with
    | inl a =>
      simp only [toTapeList, Option.map_eq_some_iff]
      constructor
      · rintro ⟨L', hL', rfl⟩
        rw [(ih L').mp hL']
        rfl
      · intro h
        cases L with
        | nil => simp at h
        | cons b L' =>
          simp only [List.map_cons, List.cons.injEq, Sum.inl.injEq] at h
          obtain ⟨rfl, hu⟩ := h
          exact ⟨L', (ih L').mpr hu, rfl⟩
    | inr q =>
      simp only [toTapeList, reduceCtorEq, false_iff]
      intro h
      cases L <;> simp at h

/-- Split a forward configuration into `(L, d, q, c, R)` where
`u = L.map inl ++ [inl d, inr q, inl c] ++ R.map inl`. -/
def splitCfgAux {mΓ mQ : ℕ} (acc : List (Fin (mΓ + 1))) :
    List (CfgSym mΓ mQ) →
      Option (List (Fin (mΓ + 1)) × Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1) ×
        List (Fin (mΓ + 1)))
  | .inl d :: .inr q :: .inl c :: rest =>
      (toTapeList rest).map (fun R => (acc.reverse, d, q, c, R))
  | .inl a :: rest => splitCfgAux (a :: acc) rest
  | _ => none

/-- Canonical parser for well-formed forward configurations. -/
def splitCfg {mΓ mQ : ℕ} (u : List (CfgSym mΓ mQ)) :
    Option (List (Fin (mΓ + 1)) × Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1) ×
      List (Fin (mΓ + 1))) :=
  splitCfgAux [] u

/-- Exact specification of `splitCfgAux`. -/
theorem splitCfgAux_eq_some {mΓ mQ : ℕ} (acc : List (Fin (mΓ + 1)))
    (u : List (CfgSym mΓ mQ)) (L R : List (Fin (mΓ + 1)))
    (d c : Fin (mΓ + 1)) (q : Fin (mQ + 1)) :
    splitCfgAux acc u = some (L, d, q, c, R) ↔
      ∃ L' : List (Fin (mΓ + 1)),
        L = acc.reverse ++ L' ∧
        u = L'.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl := by
  induction u generalizing acc L with
  | nil =>
    simp only [splitCfgAux, reduceCtorEq, false_iff, not_exists, not_and]
    intro L' _ hu
    have hlen := congrArg List.length hu
    simp at hlen
  | cons s₁ rest₁ ih =>
    cases s₁ with
    | inr q₁ =>
      simp only [splitCfgAux, reduceCtorEq, false_iff, not_exists, not_and]
      intro L' _ hu
      cases L' <;> simp at hu
    | inl a₁ =>
      cases rest₁ with
      | nil =>
        simp only [splitCfgAux, reduceCtorEq, false_iff, not_exists, not_and]
        intro L' _ hu
        have hlen := congrArg List.length hu
        simp at hlen
        omega
      | cons s₂ rest₂ =>
        cases s₂ with
        | inl a₂ =>
          change splitCfgAux (a₁ :: acc) (.inl a₂ :: rest₂) = some (L, d, q, c, R) ↔ _
          rw [ih (a₁ :: acc) L]
          constructor
          · rintro ⟨L', hL, hrest⟩
            refine ⟨a₁ :: L', by simpa [List.reverse_cons, List.append_assoc] using hL, ?_⟩
            simpa [List.map_cons, List.cons_append] using congrArg (Sum.inl a₁ :: ·) hrest
          · rintro ⟨L', hL, hu⟩
            cases L' with
            | nil => simp at hu
            | cons b L'' =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at hu
              obtain ⟨rfl, hrest⟩ := hu
              exact ⟨L'', by simpa [List.reverse_cons, List.append_assoc] using hL, hrest⟩
        | inr q₂ =>
          cases rest₂ with
          | nil =>
            simp only [splitCfgAux, reduceCtorEq, false_iff, not_exists, not_and]
            intro L' _ hu
            cases L' with
            | nil => simp at hu
            | cons b L'' =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq] at hu
              cases L'' <;> simp at hu
          | cons s₃ rest₃ =>
            cases s₃ with
            | inr q₃ =>
              simp only [splitCfgAux, reduceCtorEq, false_iff, not_exists, not_and]
              intro L' _ hu
              cases L' with
              | nil => simp at hu
              | cons b L'' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq] at hu
                cases L'' <;> simp at hu
            | inl a₃ =>
              simp only [splitCfgAux, Option.map_eq_some_iff, Prod.mk.injEq]
              constructor
              · rintro ⟨R', hR', rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨[], by simp, ?_⟩
                rw [(toTapeList_eq_some rest₃ R').mp hR']
                rfl
              · rintro ⟨L', hL, hu⟩
                cases L' with
                | nil =>
                  simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq,
                    Sum.inl.injEq, Sum.inr.injEq] at hu
                  obtain ⟨rfl, rfl, rfl, hrest⟩ := hu
                  exact ⟨R, (toTapeList_eq_some rest₃ R).mpr hrest,
                    by simpa using hL.symm, rfl, rfl, rfl, rfl⟩
                | cons b L'' =>
                  exfalso
                  simp only [List.map_cons, List.cons_append, List.cons.injEq] at hu
                  cases L'' <;> simp at hu

/-- `splitCfg u = some (L, d, q, c, R)` iff `u = L.map inl ++ [inl d, inr q, inl c] ++ R.map inl`. -/
theorem splitCfg_eq_some {mΓ mQ : ℕ} (u : List (CfgSym mΓ mQ))
    (L R : List (Fin (mΓ + 1))) (d c : Fin (mΓ + 1)) (q : Fin (mQ + 1)) :
    splitCfg u = some (L, d, q, c, R) ↔
      u = L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl := by
  rw [splitCfg, splitCfgAux_eq_some]
  simp

/-- Uniqueness of forward configuration decomposition. -/
theorem forwardCfg_decomp_unique {mΓ mQ : ℕ}
    {L₁ R₁ L₂ R₂ : List (Fin (mΓ + 1))} {d₁ c₁ d₂ c₂ : Fin (mΓ + 1)} {q₁ q₂ : Fin (mQ + 1)}
    (h : L₁.map Sum.inl ++ [.inl d₁, .inr q₁, .inl c₁] ++ R₁.map Sum.inl =
         L₂.map Sum.inl ++ [.inl d₂, .inr q₂, .inl c₂] ++ R₂.map Sum.inl) :
    L₁ = L₂ ∧ d₁ = d₂ ∧ q₁ = q₂ ∧ c₁ = c₂ ∧ R₁ = R₂ := by
  let u := L₁.map Sum.inl ++ [.inl d₁, .inr q₁, .inl c₁] ++ R₁.map Sum.inl
  have h1 : splitCfg u = some (L₁, d₁, q₁, c₁, R₁) := (splitCfg_eq_some u L₁ R₁ d₁ c₁ q₁).mpr rfl
  have h2 : splitCfg u = some (L₂, d₂, q₂, c₂, R₂) := (splitCfg_eq_some u L₂ R₂ d₂ c₂ q₂).mpr h
  rw [h1] at h2
  simpa [Option.some.injEq, Prod.mk.injEq] using h2

/-- Local 3-symbol rewrite table of `M`: maps `(d, q, c)` to `(t₀, t₁, t₂)` or `none` if halting. -/
def stepTriple {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ)
    (d : Fin (mΓ + 1)) (q : Fin (mQ + 1)) (c : Fin (mΓ + 1)) :
    Option (CfgSym mΓ mQ × CfgSym mΓ mQ × CfgSym mΓ mQ) :=
  match M.step q c with
  | none => none
  | some (q', .write a) => some (.inl d, .inr q', .inl a)
  | some (q', .move .left) => some (.inr q', .inl d, .inl c)
  | some (q', .move .right) => some (.inl d, .inl c, .inr q')

/-- Single buffered configuration transition: applies `stepTriple` and pads one blank `0` on both
the left and right ends so that every configuration stays well-formed without boundary cases. -/
def nextCfg {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (u : List (CfgSym mΓ mQ)) :
    Option (List (CfgSym mΓ mQ)) :=
  match splitCfg u with
  | none => none
  | some (L, d, q, c, R) =>
      match stepTriple M d q c with
      | none => none
      | some (t₀, t₁, t₂) =>
          some ([.inl 0] ++ L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl ++ [.inl 0])

/-- Executable halting check on a configuration string. -/
def isHaltingCfg {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (u : List (CfgSym mΓ mQ)) : Bool :=
  match splitCfg u with
  | some (_, _, q, c, _) => (M.step q c).isNone
  | none => false

/-- Every `initCfg x` is a well-formed forward configuration starting and ending with `.inl 0`. -/
theorem initCfg_isForwardCfg {mΓ mQ : ℕ} (x : List (Fin (mΓ + 1))) :
    IsForwardCfg (mQ := mQ) (initCfg x) := by
  cases x with
  | nil =>
    exact ⟨[], [0], 0, 0, 0, by simp [initCfg]⟩
  | cons c rest =>
    exact ⟨[], rest ++ [0], 0, c, 0, by simp [initCfg, List.map_append]⟩

/-- Every step `nextCfg M u = some v` produces a well-formed forward configuration. -/
theorem nextCfg_isForwardCfg {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) {u v : List (CfgSym mΓ mQ)}
    (h : nextCfg M u = some v) : IsForwardCfg v := by
  unfold nextCfg at h
  cases hs : splitCfg u with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨L, d, q, c, R⟩
    simp only [hs] at h
    unfold stepTriple at h
    cases hst : M.step q c with
    | none => simp [hst] at h
    | some qs =>
      rcases qs with ⟨q', st⟩
      simp only [hst] at h
      cases st with
      | write a =>
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨0 :: L, R ++ [0], d, a, q', by simp [List.map_append, List.append_assoc]⟩
      | move dir =>
        cases dir with
        | left =>
          simp only [Option.some.injEq] at h
          subst h
          cases L using List.reverseRecOn with
          | nil =>
            exact ⟨[], c :: (R ++ [0]), 0, d, q', by simp [List.map_append]⟩
          | append_singleton L' e =>
            exact ⟨0 :: L', c :: (R ++ [0]), e, d, q', by
              simp [List.map_append, List.append_assoc]⟩
        | right =>
          simp only [Option.some.injEq] at h
          subst h
          cases R with
          | nil =>
            exact ⟨0 :: L ++ [d], [], c, 0, q', by simp [List.map_append, List.append_assoc]⟩
          | cons e R' =>
            exact ⟨0 :: L ++ [d], R' ++ [0], c, e, q', by
              simp [List.map_append, List.append_assoc]⟩

/-- Iterated `t`-step configuration starting from `initCfg x`. -/
def stepN {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) :
    ℕ → Option (List (CfgSym mΓ mQ))
  | 0 => some (initCfg x)
  | t + 1 => (stepN M x t).bind (nextCfg M)

/-- `M` halts on `x` at exact step `t`. -/
def haltsAt {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) (t : ℕ) : Prop :=
  ∃ u, stepN M x t = some u ∧ isHaltingCfg M u = true

/-- `M` halts on `x` within some finite number of steps. -/
def halts {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) : Prop :=
  ∃ t : ℕ, haltsAt M x t

/-- Executable Boolean test checking whether `M` halts on `x` at step `t`. -/
def haltsAtBool {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) (t : ℕ) : Bool :=
  match stepN M x t with
  | some u => isHaltingCfg M u
  | none => false

/-- `haltsAtBool M x t = true` iff `haltsAt M x t`. -/
theorem haltsAtBool_iff {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) (t : ℕ) :
    haltsAtBool M x t = true ↔ haltsAt M x t := by
  unfold haltsAtBool haltsAt
  cases h : stepN M x t with
  | none => simp
  | some u => simp

/-- If `M` halts at `t`, then `stepN M x (t + 1) = none`. -/
theorem stepN_succ_of_haltsAt {mΓ mQ : ℕ} {M : FinTM0 mΓ mQ} {x : List (Fin (mΓ + 1))}
    {t : ℕ} (h : haltsAt M x t) : stepN M x (t + 1) = none := by
  obtain ⟨u, hu, hhalt⟩ := h
  simp only [stepN, hu, Option.bind_some]
  unfold isHaltingCfg at hhalt
  unfold nextCfg
  cases hs : splitCfg u with
  | none => simp [hs] at hhalt
  | some p =>
    rcases p with ⟨L, d, q, c, R⟩
    simp only [hs, Option.isNone_iff_eq_none] at hhalt
    simp [stepTriple, hhalt]

/-- `stepN M x` stays `none` once it becomes `none`. -/
theorem stepN_none_mono {mΓ mQ : ℕ} {M : FinTM0 mΓ mQ} {x : List (Fin (mΓ + 1))}
    {t k : ℕ} (ht : stepN M x t = none) (hle : t ≤ k) : stepN M x k = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using ht
  | succ d ih => simp [stepN, ih]

/-- Uniqueness of halting step time: a deterministic `FinTM0` can halt at most once. -/
theorem haltsAt_unique {mΓ mQ : ℕ} {M : FinTM0 mΓ mQ} {x : List (Fin (mΓ + 1))}
    {t₁ t₂ : ℕ} (h₁ : haltsAt M x t₁) (h₂ : haltsAt M x t₂) : t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnone := stepN_none_mono (stepN_succ_of_haltsAt h₁) hlt
    obtain ⟨u, hu, _⟩ := h₂
    rw [hnone] at hu
    cases hu
  · have hnone := stepN_none_mono (stepN_succ_of_haltsAt h₂) hgt
    obtain ⟨u, hu, _⟩ := h₁
    rw [hnone] at hu
    cases hu

/-- Decode a well-formed forward configuration into a Mathlib `Turing.TM0.Cfg`. -/
def cfgToTM0 {mΓ mQ : ℕ} (u : List (CfgSym mΓ mQ)) :
    Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))) :=
  match splitCfg u with
  | none => none
  | some (L, d, q, c, R) =>
      some ⟨q, Turing.Tape.mk' (Turing.ListBlank.mk (d :: L.reverse))
        (Turing.ListBlank.mk (c :: R))⟩

/-- Appending a single blank `0` does not change a `Turing.ListBlank`. -/
theorem listBlank_mk_append_zero {mΓ : ℕ} (l : List (Fin (mΓ + 1))) :
    Turing.ListBlank.mk (l ++ [(0 : Fin (mΓ + 1))]) = Turing.ListBlank.mk l := by
  ext n
  simp only [Turing.ListBlank.nth_mk, List.getI_eq_getElem?_getD]
  by_cases h : n < l.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    by_cases h2 : n = l.length
    · subst h2
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some, Option.getD_none]
      rfl
    · rw [List.getElem?_eq_none (by simp; omega)]

/-- `cfgToTM0 (initCfg x)` equals `some (Turing.TM0.init x)`. -/
theorem cfgToTM0_initCfg {mΓ mQ : ℕ} (x : List (Fin (mΓ + 1))) :
    cfgToTM0 (mQ := mQ) (initCfg x) = some (Turing.TM0.init x) := by
  have hL0 : Turing.ListBlank.mk ([(0 : Fin (mΓ + 1))]) = Turing.ListBlank.mk [] := by
    simpa using listBlank_mk_append_zero ([] : List (Fin (mΓ + 1)))
  cases x with
  | nil =>
    have hs : splitCfg (mΓ := mΓ) (mQ := mQ) (initCfg []) = some ([], 0, 0, 0, [0]) := by
      rw [splitCfg_eq_some]; simp [initCfg]
    simp only [cfgToTM0, hs, List.reverse_nil, Option.some.injEq]
    have hR0 : Turing.ListBlank.mk ([(0 : Fin (mΓ + 1)), 0]) = Turing.ListBlank.mk [] := by
      have h1 : ([(0 : Fin (mΓ + 1)), 0]) = [0] ++ [0] := rfl
      rw [h1, listBlank_mk_append_zero, hL0]
    rw [hL0, hR0]
    rfl
  | cons c rest =>
    have hs : splitCfg (mΓ := mΓ) (mQ := mQ) (initCfg (c :: rest)) = some ([], 0, 0, c, rest ++ [0]) := by
      rw [splitCfg_eq_some]; simp [initCfg, List.map_append]
    simp only [cfgToTM0, hs, List.reverse_nil, Option.some.injEq]
    have hR : Turing.ListBlank.mk (c :: (rest ++ [0])) = Turing.ListBlank.mk (c :: rest) := by
      have h1 : c :: (rest ++ [(0 : Fin (mΓ + 1))]) = (c :: rest) ++ [0] := rfl
      rw [h1, listBlank_mk_append_zero]
    rw [hL0, hR]
    rfl

/-- One-step simulation: `nextCfg M` commutes with `Turing.TM0.step M.step` under `cfgToTM0`. -/
theorem cfgToTM0_nextCfg {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) {u : List (CfgSym mΓ mQ)}
    (hu : IsForwardCfg u) :
    (nextCfg M u).bind cfgToTM0 = (cfgToTM0 u).bind (Turing.TM0.step M.step) := by
  obtain ⟨L, R, d, c, q, rfl⟩ := hu
  have hsu : splitCfg (L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl) =
      some (L, d, q, c, R) := (splitCfg_eq_some _ L R d c q).mpr rfl
  simp only [nextCfg, cfgToTM0, hsu, Option.bind_some, Turing.TM0.step, Turing.Tape.mk'_head,
    Turing.ListBlank.head_mk, List.headI_cons]
  unfold stepTriple
  cases hstep : M.step q c with
  | none => rfl
  | some qs =>
    rcases qs with ⟨q', st⟩
    simp only [Option.map_some]
    cases st with
    | write a =>
      have hsv : splitCfg ([.inl 0] ++ L.map Sum.inl ++ [.inl d, .inr q', .inl a] ++
          R.map Sum.inl ++ [.inl 0]) = some (0 :: L, d, q', a, R ++ [0]) := by
        rw [splitCfg_eq_some]; simp [List.map_append, List.append_assoc]
      rw [Option.bind_some]
      unfold cfgToTM0
      simp only [hsv, Option.some.injEq, Turing.TM0.Cfg.mk.injEq, true_and]
      have hL : Turing.ListBlank.mk (d :: (0 :: L).reverse) =
          Turing.ListBlank.mk (d :: L.reverse) := by
        have h1 : d :: (0 :: L).reverse = (d :: L.reverse) ++ [0] := by simp
        rw [h1, listBlank_mk_append_zero]
      have hR : Turing.ListBlank.mk (a :: (R ++ [0])) = Turing.ListBlank.mk (a :: R) := by
        have h1 : a :: (R ++ [(0 : Fin (mΓ + 1))]) = (a :: R) ++ [0] := rfl
        rw [h1, listBlank_mk_append_zero]
      rw [hL, hR]
      simp [Turing.Tape.write, Turing.Tape.mk']
    | move dir =>
      cases dir with
      | left =>
        cases L using List.reverseRecOn with
        | nil =>
          have hsv : splitCfg ([.inl 0] ++ ([] : List (Fin (mΓ + 1))).map Sum.inl ++
              [.inr q', .inl d, .inl c] ++ R.map Sum.inl ++ [.inl 0]) =
              some ([], 0, q', d, c :: (R ++ [0])) := by
            rw [splitCfg_eq_some]; simp [List.map_append]
          rw [Option.bind_some]
          unfold cfgToTM0
          simp only [hsv, List.reverse_nil, Option.some.injEq, Turing.TM0.Cfg.mk.injEq, true_and]
          have hL0 : Turing.ListBlank.mk ([(0 : Fin (mΓ + 1))]) =
              Turing.ListBlank.mk ([] : List (Fin (mΓ + 1))) := by
            simpa using listBlank_mk_append_zero ([] : List (Fin (mΓ + 1)))
          have hR : Turing.ListBlank.mk (d :: c :: (R ++ [0])) =
              Turing.ListBlank.mk (d :: c :: R) := by
            have h1 : d :: c :: (R ++ [(0 : Fin (mΓ + 1))]) = (d :: c :: R) ++ [0] := rfl
            rw [h1, listBlank_mk_append_zero]
          rw [hL0, hR]
          simp [Turing.Tape.move, Turing.Tape.mk', Turing.ListBlank.cons_mk,
            Turing.ListBlank.tail_mk, Turing.ListBlank.head_mk]
        | append_singleton L' e =>
          have hsv : splitCfg ([.inl 0] ++ (L' ++ [e]).map Sum.inl ++
              [.inr q', .inl d, .inl c] ++ R.map Sum.inl ++ [.inl 0]) =
              some (0 :: L', e, q', d, c :: (R ++ [0])) := by
            rw [splitCfg_eq_some]; simp [List.map_append, List.append_assoc]
          rw [Option.bind_some]
          unfold cfgToTM0
          simp only [hsv, Option.some.injEq, Turing.TM0.Cfg.mk.injEq, true_and]
          have hL : Turing.ListBlank.mk (e :: (0 :: L').reverse) =
              Turing.ListBlank.mk (e :: L'.reverse) := by
            have h1 : e :: (0 :: L').reverse = (e :: L'.reverse) ++ [0] := by simp
            rw [h1, listBlank_mk_append_zero]
          have hR : Turing.ListBlank.mk (d :: c :: (R ++ [0])) =
              Turing.ListBlank.mk (d :: c :: R) := by
            have h1 : d :: c :: (R ++ [(0 : Fin (mΓ + 1))]) = (d :: c :: R) ++ [0] := rfl
            rw [h1, listBlank_mk_append_zero]
          rw [hL, hR]
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
          simp [Turing.Tape.move, Turing.Tape.mk', Turing.ListBlank.cons_mk,
            Turing.ListBlank.tail_mk, Turing.ListBlank.head_mk]
      | right =>
        cases R with
        | nil =>
          have hsv : splitCfg ([.inl 0] ++ L.map Sum.inl ++ [.inl d, .inl c, .inr q'] ++
              ([] : List (Fin (mΓ + 1))).map Sum.inl ++ [.inl 0]) =
              some (0 :: L ++ [d], c, q', 0, []) := by
            rw [splitCfg_eq_some]; simp [List.map_append, List.append_assoc]
          rw [Option.bind_some]
          unfold cfgToTM0
          simp only [hsv, Option.some.injEq, Turing.TM0.Cfg.mk.injEq, true_and]
          have hL : Turing.ListBlank.mk (c :: (0 :: L ++ [d]).reverse) =
              Turing.ListBlank.mk (c :: d :: L.reverse) := by
            have h1 : c :: (0 :: L ++ [d]).reverse = (c :: d :: L.reverse) ++ [0] := by simp
            rw [h1, listBlank_mk_append_zero]
          have hR0 : Turing.ListBlank.mk ([(0 : Fin (mΓ + 1))]) =
              Turing.ListBlank.mk ([] : List (Fin (mΓ + 1))) := by
            simpa using listBlank_mk_append_zero ([] : List (Fin (mΓ + 1)))
          rw [hL, hR0]
          simp [Turing.Tape.move, Turing.Tape.mk', Turing.ListBlank.cons_mk,
            Turing.ListBlank.tail_mk, Turing.ListBlank.head_mk]
        | cons e R' =>
          have hsv : splitCfg ([.inl 0] ++ L.map Sum.inl ++ [.inl d, .inl c, .inr q'] ++
              (e :: R').map Sum.inl ++ [.inl 0]) =
              some (0 :: L ++ [d], c, q', e, R' ++ [0]) := by
            rw [splitCfg_eq_some]; simp [List.map_append, List.append_assoc]
          rw [Option.bind_some]
          unfold cfgToTM0
          simp only [hsv, Option.some.injEq, Turing.TM0.Cfg.mk.injEq, true_and]
          have hL : Turing.ListBlank.mk (c :: (0 :: L ++ [d]).reverse) =
              Turing.ListBlank.mk (c :: d :: L.reverse) := by
            have h1 : c :: (0 :: L ++ [d]).reverse = (c :: d :: L.reverse) ++ [0] := by simp
            rw [h1, listBlank_mk_append_zero]
          have hR : Turing.ListBlank.mk (e :: (R' ++ [0])) = Turing.ListBlank.mk (e :: R') := by
            have h1 : e :: (R' ++ [(0 : Fin (mΓ + 1))]) = (e :: R') ++ [0] := rfl
            rw [h1, listBlank_mk_append_zero]
          rw [hL, hR]
          simp [Turing.Tape.move, Turing.Tape.mk', Turing.ListBlank.cons_mk,
            Turing.ListBlank.tail_mk, Turing.ListBlank.head_mk]

/-- Every configuration produced by `stepN M x t` is well-formed. -/
theorem stepN_isForwardCfg {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) :
    ∀ t u, stepN M x t = some u → IsForwardCfg u
  | 0, u, h => by
      simp only [stepN, Option.some.injEq] at h
      subst h
      exact initCfg_isForwardCfg x
  | t + 1, u, h => by
      simp only [stepN] at h
      cases hprev : stepN M x t with
      | none => simp [hprev] at h
      | some v =>
        simp only [hprev, Option.bind_some] at h
        exact nextCfg_isForwardCfg M h

/-- `halts M x` is equivalent to Mathlib's `(Turing.TM0.eval M.step x).Dom`. -/
theorem halts_iff_tm0_eval_dom {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) :
    halts M x ↔ (Turing.TM0.eval (M.step : Turing.TM0.Machine (Fin (mΓ + 1)) (Fin (mQ + 1))) x).Dom := by
  let Mtm : Turing.TM0.Machine (Fin (mΓ + 1)) (Fin (mQ + 1)) := M.step
  let iterTM : ℕ → Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))) :=
    Nat.rec (some (Turing.TM0.init x)) (fun _ o => o.bind (Turing.TM0.step Mtm))
  have hsync : ∀ t, (stepN M x t).bind cfgToTM0 = iterTM t := by
    intro t
    induction t with
    | zero => exact cfgToTM0_initCfg x
    | succ t ih =>
      simp only [stepN, iterTM, ← ih]
      cases hst : stepN M x t with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        exact cfgToTM0_nextCfg M (stepN_isForwardCfg M x t u hst)
  have hdom : (Turing.TM0.eval Mtm x).Dom ↔
      ∃ t cfg, iterTM t = some cfg ∧ Turing.TM0.step Mtm cfg = none := by
    have hmap : (Turing.TM0.eval Mtm x).Dom ↔
        (StateTransition.eval (Turing.TM0.step Mtm) (Turing.TM0.init x)).Dom := by
      simp [Turing.TM0.eval]
    rw [hmap]
    constructor
    · intro h
      have hreach : ∀ a, (∃ b, b ∈ StateTransition.eval (Turing.TM0.step Mtm) a) →
          ∃ t cfg, (Nat.rec (some a) (fun _ o => o.bind (Turing.TM0.step Mtm)) t) = some cfg ∧
            Turing.TM0.step Mtm cfg = none := by
        intro a ⟨b, hb⟩
        have hr := StateTransition.mem_eval.mp hb
        obtain ⟨hreaches, hnone⟩ := hr
        clear hb
        induction hreaches using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨0, b, rfl, hnone⟩
        | @head c d hcd _ ih =>
          obtain ⟨t, cfg, hiter, hhalt⟩ := ih
          refine ⟨t + 1, cfg, ?_, hhalt⟩
          have hstep_cd : Turing.TM0.step Mtm c = some d := Option.mem_def.mp hcd
          have hshift : ∀ k (o : Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1)))),
              Nat.rec (motive := fun _ => Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))))
                (o.bind (Turing.TM0.step Mtm))
                (fun _ x => x.bind (Turing.TM0.step Mtm)) k =
              Nat.rec (motive := fun _ => Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))))
                o (fun _ x => x.bind (Turing.TM0.step Mtm)) (k + 1) := by
            intro k o
            induction k with
            | zero => rfl
            | succ k ihk => simp [ihk]
          rw [← hshift t (some c), Option.bind_some, hstep_cd]
          exact hiter
      exact hreach (Turing.TM0.init x) ⟨_, Part.get_mem h⟩
    · rintro ⟨t, cfg, hiter, hnone⟩
      have hreaches : ∀ k a,
          Nat.rec (motive := fun _ => Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))))
            (some a) (fun _ o => o.bind (Turing.TM0.step Mtm)) k = some cfg →
          Relation.ReflTransGen (fun u v => v ∈ Turing.TM0.step Mtm u) a cfg := by
        intro k
        induction k with
        | zero =>
          intro a ha
          have ha' : a = cfg := Option.some.inj ha
          subst ha'
          exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro a ha
          have hshift :
              Nat.rec (motive := fun _ => Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))))
                ((some a).bind (Turing.TM0.step Mtm))
                (fun _ x => x.bind (Turing.TM0.step Mtm)) k = some cfg := by
            have h1 : ∀ j (o : Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1)))),
                Nat.rec (motive := fun _ => Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))))
                  (o.bind (Turing.TM0.step Mtm))
                  (fun _ x => x.bind (Turing.TM0.step Mtm)) j =
                Nat.rec (motive := fun _ => Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))))
                  o (fun _ x => x.bind (Turing.TM0.step Mtm)) (j + 1) := by
              intro j o
              induction j with
              | zero => rfl
              | succ j ihj => simp [ihj]
            rw [h1]
            exact ha
          cases hst : Turing.TM0.step Mtm a with
          | none =>
            simp only [Option.bind_some, hst] at hshift
            have hnone_k : ∀ j,
                Nat.rec (none : Option (Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1))))
                  (fun _ x => x.bind (Turing.TM0.step Mtm)) j = none := by
              intro j; induction j with | zero => rfl | succ j ihj => simp [ihj]
            rw [hnone_k] at hshift
            cases hshift
          | some b =>
            simp only [Option.bind_some, hst] at hshift
            exact Relation.ReflTransGen.head (Option.mem_def.mpr hst) (ih b hshift)
      have hmem : cfg ∈ StateTransition.eval (Turing.TM0.step Mtm) (Turing.TM0.init x) :=
        StateTransition.mem_eval.mpr ⟨hreaches t (Turing.TM0.init x) hiter, hnone⟩
      exact Part.dom_iff_mem.mpr ⟨cfg, hmem⟩
  rw [hdom]
  constructor
  · rintro ⟨t, u, hu, hhalt⟩
    have hcfg := hsync t
    rw [hu, Option.bind_some] at hcfg
    obtain ⟨L, R, d, c, q, rfl⟩ := stepN_isForwardCfg M x t u hu
    have hsp := (splitCfg_eq_some _ L R d c q).mpr rfl
    simp only [isHaltingCfg, hsp, Option.isNone_iff_eq_none] at hhalt
    simp only [cfgToTM0, hsp] at hcfg
    refine ⟨t, _, hcfg.symm, ?_⟩
    simp [Turing.TM0.step, Turing.Tape.mk'_head, Turing.ListBlank.head_mk, Mtm, hhalt]
  · rintro ⟨t, cfg, hiter, hnone⟩
    have hcfg := hsync t
    rw [hiter] at hcfg
    cases hu : stepN M x t with
    | none => simp [hu] at hcfg
    | some u =>
      simp only [hu, Option.bind_some] at hcfg
      obtain ⟨L, R, d, c, q, rfl⟩ := stepN_isForwardCfg M x t u hu
      have hsp := (splitCfg_eq_some _ L R d c q).mpr rfl
      simp only [cfgToTM0, hsp, Option.some.injEq] at hcfg
      subst hcfg
      simp only [Turing.TM0.step, Turing.Tape.mk'_head, Turing.ListBlank.head_mk,
        List.headI_cons, Option.map_eq_none_iff, Mtm] at hnone
      refine ⟨t, _, hu, ?_⟩
      unfold isHaltingCfg
      rw [hsp]
      simp [hnone]

/-- Bounded-step halting check `haltsAtBool M x t` is primitive recursive in `(x, t)` for any fixed
`FinTM0 mΓ mQ`. -/
theorem haltsAtBool_primrec {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) :
    Primrec₂ (haltsAtBool M) := by
  have hinit : Primrec (@initCfg mΓ mQ) := by
    have hmap : Primrec (fun x : List (Fin (mΓ + 1)) =>
        x.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1)))) :=
      Primrec.list_map Primrec.id (Primrec.sumInl.comp Primrec.snd)
    have hmid : Primrec (fun x : List (Fin (mΓ + 1)) =>
        if x = [] then [Sum.inl 0] else x.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1)))) :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
        (Primrec.const [Sum.inl 0]) hmap
    exact (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const ([Sum.inl 0, Sum.inr 0] : List (CfgSym mΓ mQ))) hmid)
      (Primrec.const ([Sum.inl 0] : List (CfgSym mΓ mQ))))
  have htoTape : Primrec (@toTapeList mΓ mQ) := by
    let stepTape : List (CfgSym mΓ mQ) →
        CfgSym mΓ mQ × List (CfgSym mΓ mQ) × Option (List (Fin (mΓ + 1))) →
        Option (List (Fin (mΓ + 1))) := fun _ p =>
      Sum.casesOn p.1 (fun a => Option.casesOn p.2.2 none (fun tl => some (a :: tl))) (fun _ => none)
    have hstep : Primrec₂ stepTape := by
      refine Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd) ?_ (Primrec.const none)
      refine Primrec.option_casesOn
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const none) ?_
      exact Primrec.option_some.comp
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have hrec : Primrec (fun u : List (CfgSym mΓ mQ) =>
        List.rec (motive := fun _ => Option (List (Fin (mΓ + 1)))) (some [])
          (fun s rest acc => stepTape u (s, rest, acc)) u) :=
      Primrec.list_rec Primrec.id (Primrec.const (some [])) hstep
    refine hrec.of_eq fun u => ?_
    induction u with
    | nil => rfl
    | cons s u ih =>
      cases s with
      | inl a => simp only [stepTape, ih, toTapeList]; cases toTapeList u <;> rfl
      | inr q => rfl
  let SplitOut := Option (List (Fin (mΓ + 1)) × Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1) ×
    List (Fin (mΓ + 1)))
  have hsplit : Primrec (@splitCfg mΓ mQ) := by
    let combine : CfgSym mΓ mQ → List (CfgSym mΓ mQ) → SplitOut → SplitOut :=
      fun s rest ih =>
        match s with
        | .inr _ => none
        | .inl d =>
          match rest with
          | .inr q :: .inl c :: tail =>
              (toTapeList tail).map (fun R => ([], d, q, c, R))
          | _ => ih.map (fun (L, d', q', c', R) => (d :: L, d', q', c', R))
    have hhead3 : Primrec (fun l : List (CfgSym mΓ mQ) =>
        match l with
        | .inl d :: .inr q :: .inl c :: _ => some (d, q, c)
        | _ => none) := by
      have h0 : Primrec (fun l : List (CfgSym mΓ mQ) => l[0]?) :=
        Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)
      have h1 : Primrec (fun l : List (CfgSym mΓ mQ) => l[1]?) :=
        Primrec.list_getElem?.comp Primrec.id (Primrec.const 1)
      have h2 : Primrec (fun l : List (CfgSym mΓ mQ) => l[2]?) :=
        Primrec.list_getElem?.comp Primrec.id (Primrec.const 2)
      have hoptInl : Primrec (fun o : Option (CfgSym mΓ mQ) =>
          Option.casesOn (motive := fun _ => Option (Fin (mΓ + 1))) o none
            (fun s => Sum.casesOn (motive := fun _ => Option (Fin (mΓ + 1))) s some (fun _ => none))) :=
        Primrec.option_casesOn Primrec.id (Primrec.const none)
          (Primrec.sumCasesOn Primrec.snd (Primrec.option_some.comp Primrec.snd) (Primrec.const none))
      have hoptInr : Primrec (fun o : Option (CfgSym mΓ mQ) =>
          Option.casesOn (motive := fun _ => Option (Fin (mQ + 1))) o none
            (fun s => Sum.casesOn (motive := fun _ => Option (Fin (mQ + 1))) s (fun _ => none) some)) :=
        Primrec.option_casesOn Primrec.id (Primrec.const none)
          (Primrec.sumCasesOn Primrec.snd (Primrec.const none) (Primrec.option_some.comp Primrec.snd))
      have hd := hoptInl.comp h0
      have hq := hoptInr.comp h1
      have hc := hoptInl.comp h2
      have hoptPair : ∀ {α β : Type} [Primcodable α] [Primcodable β],
          Primrec (fun p : Option α × Option β =>
            Option.casesOn (motive := fun _ => Option (α × β)) p.1 none (fun a =>
              Option.casesOn (motive := fun _ => Option (α × β)) p.2 none (fun b => some (a, b)))) := by
        intro α β _ _
        refine Primrec.option_casesOn Primrec.fst (Primrec.const none) ?_
        exact Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const none)
          (Primrec.option_some.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
      have hqc := hoptPair.comp (hq.pair hc)
      have hdqc := hoptPair.comp (hd.pair hqc)
      refine hdqc.of_eq fun l => ?_
      cases l with
      | nil => rfl
      | cons s₁ r₁ =>
        cases s₁ with
        | inr _ => rfl
        | inl d =>
          cases r₁ with
          | nil => rfl
          | cons s₂ r₂ =>
            cases s₂ with
            | inl _ => rfl
            | inr q =>
              cases r₂ with
              | nil => rfl
              | cons s₃ tail =>
                cases s₃ with
                | inr _ => rfl
                | inl c => rfl
    have hcomb : Primrec₂ (fun (_ : List (CfgSym mΓ mQ))
        (p : CfgSym mΓ mQ × List (CfgSym mΓ mQ) × SplitOut) =>
        combine p.1 p.2.1 p.2.2) := by
      let T0 := List (CfgSym mΓ mQ) × CfgSym mΓ mQ × List (CfgSym mΓ mQ) × SplitOut
      have hcons : Primrec (fun x : T0 => List.cons x.2.1 x.2.2.1) :=
        Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      have h3 := hhead3.comp hcons
      have hfallback : Primrec (fun x : T0 =>
          Sum.casesOn (motive := fun _ => SplitOut) x.2.1
            (fun d => Option.casesOn (motive := fun _ => SplitOut) x.2.2.2 none
              (fun t => some (d :: t.1, t.2)))
            (fun _ => none)) := by
        refine Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd) ?_ (Primrec.const (none : SplitOut))
        have hih : Primrec (fun y : T0 × Fin (mΓ + 1) => y.1.2.2.2) :=
          Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        refine Primrec.option_casesOn hih (Primrec.const (none : SplitOut)) ?_
        exact Primrec.option_some.comp
          ((Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))
      have htailTape : Primrec (fun p : T0 × (Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1)) =>
          toTapeList p.1.2.2.1.tail.tail) :=
        htoTape.comp (Primrec.list_tail.comp (Primrec.list_tail.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
      have hpackR : Primrec₂ (fun (p : T0 × (Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1)))
          (R : List (Fin (mΓ + 1))) => some (([] : List (Fin (mΓ + 1))), p.2.1, p.2.2.1, p.2.2.2, R)) :=
        Primrec.option_some.comp
          ((Primrec.const ([] : List (Fin (mΓ + 1)))).pair
            ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
              ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
                ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd))))
      have h3some : Primrec₂ (fun (x : T0) (t : Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1)) =>
          Option.casesOn (motive := fun _ => SplitOut) (toTapeList x.2.2.1.tail.tail) none
            (fun R => some ([], t.1, t.2.1, t.2.2, R))) :=
        Primrec.option_casesOn htailTape (Primrec.const (none : SplitOut)) hpackR
      have hbody := Primrec.option_casesOn h3 hfallback h3some
      refine hbody.of_eq fun ⟨_, s, rest, ih⟩ => ?_
      cases s with
      | inr _ => rfl
      | inl d =>
        cases rest with
        | nil => cases ih <;> rfl
        | cons s₂ rest₂ =>
          cases s₂ with
          | inl _ => cases ih <;> rfl
          | inr q =>
            cases rest₂ with
            | nil => cases ih <;> rfl
            | cons s₃ tail =>
              cases s₃ with
              | inl c =>
                cases ht : toTapeList tail <;> simp [combine, ht]
              | inr _ => cases ih <;> rfl
    have hrec : Primrec (fun u : List (CfgSym mΓ mQ) =>
        List.rec (motive := fun _ => SplitOut) none combine u) :=
      Primrec.list_rec Primrec.id (Primrec.const none) hcomb
    refine hrec.of_eq fun u => ?_
    induction u with
    | nil => rfl
    | cons s rest ih =>
      cases s with
      | inr q => rfl
      | inl d =>
        cases rest with
        | nil =>
          change combine (.inl d) [] (List.rec none combine []) = splitCfg [.inl d]
          rfl
        | cons s₂ rest₂ =>
          cases s₂ with
          | inl a₂ =>
            simp only [combine, ih]
            cases hsp : splitCfg (.inl a₂ :: rest₂) with
            | none =>
              symm
              by_contra hne
              cases hsp2 : splitCfg (.inl d :: .inl a₂ :: rest₂) with
              | none => exact hne hsp2
              | some p =>
                rcases p with ⟨L, d', q', c', R⟩
                have heq := (splitCfg_eq_some _ L R d' c' q').mp hsp2
                cases L with
                | nil => simp at heq
                | cons b L' =>
                  simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at heq
                  have hsp' := (splitCfg_eq_some (.inl a₂ :: rest₂) L' R d' c' q').mpr heq.2
                  rw [hsp] at hsp'; cases hsp'
            | some p =>
              rcases p with ⟨L, d', q', c', R⟩
              have heq := (splitCfg_eq_some _ L R d' c' q').mp hsp
              change some (d :: L, d', q', c', R) = splitCfg (.inl d :: .inl a₂ :: rest₂)
              symm
              rw [splitCfg_eq_some]
              simpa [List.map_cons, List.cons_append] using congrArg (Sum.inl d :: ·) heq
          | inr q₂ =>
            cases rest₂ with
            | nil =>
              simp only [combine, ih]
              have hnone1 : splitCfg (mΓ := mΓ) (mQ := mQ) [.inr q₂] = none := rfl
              have hnone2 : splitCfg (mΓ := mΓ) (mQ := mQ) [.inl d, .inr q₂] = none := rfl
              simp [hnone1, hnone2]
            | cons s₃ tail =>
              cases s₃ with
              | inl c₃ =>
                simp only [combine, splitCfg, splitCfgAux, List.reverse_nil]
              | inr q₃ =>
                simp only [combine, ih]
                have hnone1 : splitCfg (.inr q₂ :: .inr q₃ :: tail) = none := rfl
                have hnone2 : splitCfg (.inl d :: .inr q₂ :: .inr q₃ :: tail) = none := rfl
                simp [hnone1, hnone2]
  have htriple : Primrec (fun p : (Fin (mΓ + 1) × Fin (mQ + 1)) × Fin (mΓ + 1) =>
      stepTriple M p.1.1 p.1.2 p.2) := by
    let g : Fin (mΓ + 1) → Fin ((mQ + 1) * (mΓ + 1)) →
        Option (CfgSym mΓ mQ × CfgSym mΓ mQ × CfgSym mΓ mQ) := fun d idx =>
      stepTriple M d
        ⟨idx.val / (mΓ + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm (mQ + 1) (mΓ + 1) ▸ idx.isLt)⟩
        ⟨idx.val % (mΓ + 1), Nat.mod_lt _ (Nat.succ_pos mΓ)⟩
    have hg : Primrec₂ g := primrec₂_of_fin g
    have hidx : Primrec (fun p : (Fin (mΓ + 1) × Fin (mQ + 1)) × Fin (mΓ + 1) =>
        (⟨p.1.2.val * (mΓ + 1) + p.2.val, by
          have h1 : p.1.2.val + 1 ≤ mQ + 1 := p.1.2.isLt
          have h2 : p.2.val < mΓ + 1 := p.2.isLt
          have hm := Nat.mul_le_mul_right (mΓ + 1) h1
          rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ : Fin ((mQ + 1) * (mΓ + 1)))) := by
      rw [← Primrec.fin_val_iff]
      exact Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fin_val.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const (mΓ + 1)))
        (Primrec.fin_val.comp Primrec.snd)
    refine (hg.comp (Primrec.fst.comp Primrec.fst) hidx).of_eq fun ⟨⟨d, q⟩, c⟩ => ?_
    have hdiv : (q.val * (mΓ + 1) + c.val) / (mΓ + 1) = q.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos mΓ), Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hmod : (q.val * (mΓ + 1) + c.val) % (mΓ + 1) = c.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    simp only [g]
    congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]
  have hnext : Primrec (nextCfg M) := by
    have hnext' : Primrec (fun u : List (CfgSym mΓ mQ) =>
        Option.casesOn (motive := fun _ => Option (List (CfgSym mΓ mQ))) (splitCfg u) none (fun p =>
          Option.casesOn (motive := fun _ => Option (List (CfgSym mΓ mQ)))
            (stepTriple M p.2.1 p.2.2.1 p.2.2.2.1) none (fun t =>
            some ([Sum.inl 0] ++ p.1.map Sum.inl ++ [t.1, t.2.1, t.2.2] ++
              p.2.2.2.2.map Sum.inl ++ [Sum.inl 0])))) := by
      refine Primrec.option_casesOn hsplit (Primrec.const none) ?_
      have hst : Primrec (fun x : List (CfgSym mΓ mQ) ×
          (List (Fin (mΓ + 1)) × Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1) × List (Fin (mΓ + 1))) =>
          stepTriple M x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) :=
        htriple.comp
          (((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
      refine Primrec.option_casesOn hst (Primrec.const none) ?_
      have hLmap : Primrec (fun x : (List (CfgSym mΓ mQ) ×
          (List (Fin (mΓ + 1)) × Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1) × List (Fin (mΓ + 1)))) ×
          (CfgSym mΓ mQ × CfgSym mΓ mQ × CfgSym mΓ mQ) =>
          x.1.2.1.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1)))) :=
        Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.sumInl.comp Primrec.snd)
      have hRmap : Primrec (fun x : (List (CfgSym mΓ mQ) ×
          (List (Fin (mΓ + 1)) × Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1) × List (Fin (mΓ + 1)))) ×
          (CfgSym mΓ mQ × CfgSym mΓ mQ × CfgSym mΓ mQ) =>
          x.1.2.2.2.2.2.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1)))) :=
        Primrec.list_map
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
          (Primrec.sumInl.comp Primrec.snd)
      have hmid : Primrec (fun x : (List (CfgSym mΓ mQ) ×
          (List (Fin (mΓ + 1)) × Fin (mΓ + 1) × Fin (mQ + 1) × Fin (mΓ + 1) × List (Fin (mΓ + 1)))) ×
          (CfgSym mΓ mQ × CfgSym mΓ mQ × CfgSym mΓ mQ) =>
          [x.2.1, x.2.2.1, x.2.2.2]) :=
        Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
              (Primrec.const [])))
      exact Primrec.option_some.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp
            (Primrec.list_append.comp
              (Primrec.list_append.comp (Primrec.const ([Sum.inl 0] : List (CfgSym mΓ mQ))) hLmap)
              hmid) hRmap)
          (Primrec.const ([Sum.inl 0] : List (CfgSym mΓ mQ))))
    refine hnext'.of_eq fun u => ?_
    unfold nextCfg
    cases hs : splitCfg u with
    | none => rfl
    | some p =>
      rcases p with ⟨L, d, q, c, R⟩
      cases ht : stepTriple M d q c <;> simp [ht]
  have hstepN : Primrec₂ (stepN M) := by
    let stepAcc : (List (Fin (mΓ + 1)) × ℕ) → ℕ × Option (List (CfgSym mΓ mQ)) →
        Option (List (CfgSym mΓ mQ)) := fun _ pair =>
      Option.casesOn (motive := fun _ => Option (List (CfgSym mΓ mQ))) pair.2 none (nextCfg M)
    have hstepAcc : Primrec₂ stepAcc :=
      Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none)
        (hnext.comp Primrec.snd)
    have hrec : Primrec (fun p : List (Fin (mΓ + 1)) × ℕ =>
        Nat.rec (motive := fun _ => Option (List (CfgSym mΓ mQ)))
          (some (initCfg p.1))
          (fun n acc => stepAcc p (n, acc)) p.2) :=
      Primrec.nat_rec' Primrec.snd (Primrec.option_some.comp (hinit.comp Primrec.fst)) hstepAcc
    refine hrec.of_eq fun ⟨x, t⟩ => ?_
    induction t with
    | zero => rfl
    | succ t ih => simp only [stepN, ih, stepAcc]; cases stepN M x t <;> rfl
  have hisHalt : Primrec (isHaltingCfg M) := by
    have hnone : Primrec₂ (fun q c => (M.step q c).isNone) :=
      primrec₂_of_fin (fun q c => (M.step q c).isNone)
    have hh : Primrec (fun u : List (CfgSym mΓ mQ) =>
        Option.casesOn (motive := fun _ => Bool) (splitCfg u) false
          (fun p => (M.step p.2.2.1 p.2.2.2.1).isNone)) := by
      refine Primrec.option_casesOn hsplit (Primrec.const false) ?_
      exact hnone.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    refine hh.of_eq fun u => ?_
    unfold isHaltingCfg
    cases splitCfg u <;> rfl
  have hmain : Primrec (fun p : List (Fin (mΓ + 1)) × ℕ =>
      Option.casesOn (motive := fun _ => Bool) (stepN M p.1 p.2) false (isHaltingCfg M)) :=
    Primrec.option_casesOn hstepN (Primrec.const false) (hisHalt.comp Primrec.snd)
  refine hmain.of_eq fun ⟨x, t⟩ => ?_
  unfold haltsAtBool
  cases stepN M x t <;> rfl

/-- Reindexing a finitely supported Mathlib `TM0.Machine` onto `Fin (mΓ + 1)` and `Fin (mQ + 1)`
preserves halting on all inputs. -/
theorem exists_finTM0_of_supports {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
    [DecidableEq Λ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ) (hS : Turing.TM0.Supports M (S : Set Λ)) :
    ∃ (mΓ mQ : ℕ) (M' : FinTM0 mΓ mQ) (eΓ : Γ ≃ Fin (mΓ + 1)),
      eΓ default = 0 ∧
      ∀ l : List Γ, halts M' (l.map eΓ) ↔ (Turing.TM0.eval M l).Dom := by
  classical
  have hΓpos : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨default⟩
  let mΓ := Fintype.card Γ - 1
  have hmΓ : Fintype.card Γ = mΓ + 1 := by omega
  let eΓ0 : Γ ≃ Fin (mΓ + 1) := (Fintype.equivFin Γ).trans (finCongr hmΓ)
  let eΓ : Γ ≃ Fin (mΓ + 1) := eΓ0.trans (Equiv.swap (eΓ0 default) 0)
  have heΓ0 : eΓ default = 0 := by simp [eΓ]
  have hSpos : 0 < Fintype.card {q : Λ // q ∈ S} :=
    Fintype.card_pos_iff.mpr ⟨⟨default, hS.1⟩⟩
  let mQ := Fintype.card {q : Λ // q ∈ S} - 1
  have hmQ : Fintype.card {q : Λ // q ∈ S} = mQ + 1 := by omega
  let eQ0 : {q : Λ // q ∈ S} ≃ Fin (mQ + 1) :=
    (Fintype.equivFin {q : Λ // q ∈ S}).trans (finCongr hmQ)
  let eQ : {q : Λ // q ∈ S} ≃ Fin (mQ + 1) :=
    eQ0.trans (Equiv.swap (eQ0 ⟨default, hS.1⟩) 0)
  have heQ0 : eQ ⟨default, hS.1⟩ = 0 := by simp [eQ]
  let mapStmt : Turing.TM0.Stmt Γ → Turing.TM0.Stmt (Fin (mΓ + 1)) := fun
    | .move d => .move d
    | .write a => .write (eΓ a)
  let M' : FinTM0 mΓ mQ :=
    { step := fun q a =>
        match h : M (eQ.symm q).1 (eΓ.symm a) with
        | none => none
        | some (q', st) =>
            some (eQ ⟨q', hS.2 (Option.mem_def.mpr h) (eQ.symm q).2⟩, mapStmt st) }
  refine ⟨mΓ, mQ, M', eΓ, heΓ0, fun l => ?_⟩
  rw [halts_iff_tm0_eval_dom]
  let fΓ : Turing.PointedMap Γ (Fin (mΓ + 1)) := Turing.PointedMap.mk eΓ heΓ0
  let mapTape : Turing.Tape Γ → Turing.Tape (Fin (mΓ + 1)) := Turing.Tape.map fΓ
  let Rel : Turing.TM0.Cfg Γ Λ → Turing.TM0.Cfg (Fin (mΓ + 1)) (Fin (mQ + 1)) → Prop :=
    fun c₁ c₂ => ∃ hq : c₁.q ∈ S, c₂.q = eQ ⟨c₁.q, hq⟩ ∧ c₂.Tape = mapTape c₁.Tape
  have hresp : StateTransition.Respects (Turing.TM0.step M)
      (Turing.TM0.step (M'.step : Turing.TM0.Machine (Fin (mΓ + 1)) (Fin (mQ + 1)))) Rel := by
    intro c₁ c₂ ⟨hq, hq2, hT2⟩
    rcases c₁ with ⟨q₁, T₁⟩
    rcases c₂ with ⟨q₂, T₂⟩
    dsimp only at hq hq2 hT2
    subst hq2 hT2
    have hhead : (mapTape T₁).head = eΓ T₁.head := rfl
    have hsym : (eQ.symm (eQ ⟨q₁, hq⟩)).1 = q₁ := by simp
    have hasym : eΓ.symm (eΓ T₁.head) = T₁.head := by simp
    cases hstep : M q₁ T₁.head with
    | none =>
      have hM' : M'.step (eQ ⟨q₁, hq⟩) (eΓ T₁.head) = none := by
        dsimp only [M']
        split
        · rfl
        · rename_i q' st heq
          rw [hsym, hasym, hstep] at heq; cases heq
      simp only [Turing.TM0.step, hstep, Option.map_none, hhead, hM']
    | some qs =>
      rcases qs with ⟨q₁', st⟩
      have hM' : M'.step (eQ ⟨q₁, hq⟩) (eΓ T₁.head) =
          some (eQ ⟨q₁', hS.2 (Option.mem_def.mpr hstep) hq⟩, mapStmt st) := by
        dsimp only [M']
        split
        · rename_i heq
          rw [hsym, hasym, hstep] at heq; cases heq
        · rename_i q' st' heq
          rw [hsym, hasym, hstep] at heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          rfl
      simp only [Turing.TM0.step, hstep, Option.map_some]
      refine ⟨⟨eQ ⟨q₁', hS.2 (Option.mem_def.mpr hstep) hq⟩, match mapStmt st with
          | .move d => (mapTape T₁).move d
          | .write a => (mapTape T₁).write a⟩, ?_, ?_⟩
      · refine ⟨hS.2 (Option.mem_def.mpr hstep) hq, rfl, ?_⟩
        cases st with
        | move d =>
          cases d <;> simp [mapStmt, mapTape, Turing.Tape.map_move]
        | write a =>
          simp [mapStmt, mapTape, fΓ, Turing.Tape.map_write]
      · refine Relation.TransGen.single ?_
        change Option.map _ (M'.step (eQ ⟨q₁, hq⟩) (mapTape T₁).head) = some _
        rw [hhead, hM']
        simp only [Option.map_some]
        cases st <;> rfl
  have hinitRel : Rel (Turing.TM0.init l) (Turing.TM0.init (l.map eΓ)) := by
    refine ⟨hS.1, heQ0.symm, ?_⟩
    simp only [Turing.TM0.init, mapTape, fΓ, Turing.Tape.map_mk₁]
  simpa [Turing.TM0.eval] using StateTransition.tr_eval_dom hresp hinitRel

/-- Binary-list representation of `PartrecToTM2.trNat n` satisfies the simple binary recurrence:
`trNat 0 = []` and for `n > 0`, `trNat n = (if n % 2 = 0 then bit0 else bit1) :: trNat (n / 2)`. -/
theorem trNat_eq_binary_rec (n : ℕ) :
    Turing.PartrecToTM2.trNat n =
      if n = 0 then []
      else (if n % 2 = 0 then Turing.PartrecToTM2.Γ'.bit0 else Turing.PartrecToTM2.Γ'.bit1) ::
        Turing.PartrecToTM2.trNat (n / 2) := by
  have hnum : ∀ m : Num,
      Turing.PartrecToTM2.trNum m =
        if (m : ℕ) = 0 then []
        else (if (m : ℕ) % 2 = 0 then Turing.PartrecToTM2.Γ'.bit0 else Turing.PartrecToTM2.Γ'.bit1) ::
          Turing.PartrecToTM2.trNat ((m : ℕ) / 2) := by
    intro m
    cases m with
    | zero => simp [Turing.PartrecToTM2.trNum]
    | pos p =>
      cases p with
      | one =>
        simp [Turing.PartrecToTM2.trNum, Turing.PartrecToTM2.trPosNum,
          Turing.PartrecToTM2.trNat_zero]
      | bit0 q =>
        have hval : ((Num.pos (PosNum.bit0 q) : Num) : ℕ) = 2 * (q : ℕ) := by
          simp [Num.cast_pos, PosNum.cast_bit0]; omega
        have hqpos : 0 < (q : ℕ) := PosNum.cast_pos q
        have hne : 2 * (q : ℕ) ≠ 0 := by omega
        have hmod : (2 * (q : ℕ)) % 2 = 0 := Nat.mul_mod_right 2 (q : ℕ)
        have hdiv : (2 * (q : ℕ)) / 2 = (q : ℕ) := Nat.mul_div_right (q : ℕ) (by omega)
        have htr : Turing.PartrecToTM2.trNat (q : ℕ) = Turing.PartrecToTM2.trPosNum q := by
          unfold Turing.PartrecToTM2.trNat
          have hqcast : ((q : ℕ) : Num) = Num.pos q := by
            apply (Num.cast_inj (α := ℕ)).mp; simp
          rw [hqcast]; rfl
        simp only [hval, hne, ↓reduceIte, hmod, hdiv, htr]
        rfl
      | bit1 q =>
        have hval : ((Num.pos (PosNum.bit1 q) : Num) : ℕ) = 2 * (q : ℕ) + 1 := by
          simp [Num.cast_pos, PosNum.cast_bit1]; omega
        have hne : 2 * (q : ℕ) + 1 ≠ 0 := by omega
        have hmod : (2 * (q : ℕ) + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * (q : ℕ) + 1) / 2 = (q : ℕ) := by omega
        have htr : Turing.PartrecToTM2.trNat (q : ℕ) = Turing.PartrecToTM2.trPosNum q := by
          unfold Turing.PartrecToTM2.trNat
          have hqcast : ((q : ℕ) : Num) = Num.pos q := by
            apply (Num.cast_inj (α := ℕ)).mp; simp
          rw [hqcast]; rfl
        simp only [hval, hne, ↓reduceIte, hmod, hdiv, htr]
        rfl
  simpa [Turing.PartrecToTM2.trNat] using hnum (n : Num)

-- Finite enumeration of the four stack labels `PartrecToTM2.K'`.
local instance instFintypePartrecToTM2K' : Fintype Turing.PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | ⟨0, _⟩ => .main
        | ⟨1, _⟩ => .rev
        | ⟨2, _⟩ => .aux
        | ⟨3, _⟩ => .stack
      invFun := fun
        | .main => ⟨0, by omega⟩
        | .rev => ⟨1, by omega⟩
        | .aux => ⟨2, by omega⟩
        | .stack => ⟨3, by omega⟩
      left_inv := fun i => by
        rcases i with ⟨v, hv⟩
        match v with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | n + 4 => omega
      right_inv := fun k => by cases k <;> rfl }

/-- **Universal Finite Single-Tape Turing Machine Theorem:** there exist fixed finite parameters
`mΓ_U, mQ_U : ℕ`, a fixed finite single-tape machine `U : FinTM0 mΓ_U mQ_U`, and a primitive
recursive input encoder `enc : ℕ → List (Fin (mΓ_U + 1))` such that for every `e : ℕ`,
`halts U (enc e) ↔ ((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom`. -/
theorem exists_universal_finTM0 :
    ∃ (mΓ mQ : ℕ) (U : FinTM0 mΓ mQ) (enc : ℕ → List (Fin (mΓ + 1))),
      Primrec enc ∧
      ∀ e : ℕ, halts U (enc e) ↔ ((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom := by
  classical
  let Ufn : ℕ →. ℕ := fun e => (Denumerable.ofNat Nat.Partrec.Code e).eval 0
  have hUpart : Partrec Ufn :=
    Nat.Partrec.Code.eval_part.comp
      (Primrec.ofNat Nat.Partrec.Code).to_comp (Computable.const 0)
  have hUvec : @Nat.Partrec' 1 (fun v => Ufn v.head) :=
    Nat.Partrec'.part_iff₁.mpr hUpart
  obtain ⟨cU, hcU⟩ := Turing.ToPartrec.Code.exists_code hUvec
  let _instΛ' : Inhabited Turing.PartrecToTM2.Λ' := ⟨Turing.PartrecToTM2.trNormal cU .halt⟩
  have hsupp2 : Turing.TM2.Supports Turing.PartrecToTM2.tr
      (Turing.PartrecToTM2.codeSupp cU .halt) :=
    Turing.PartrecToTM2.tr_supports cU .halt
  have hsupp1 : Turing.TM1.Supports (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
      (Turing.TM2to1.trSupp Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp cU .halt)) :=
    Turing.TM2to1.tr_supports (M := Turing.PartrecToTM2.tr) hsupp2
  have hsupp0 : Turing.TM0.Supports
      (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
      ↑(Turing.TM1to0.trStmts (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
        (Turing.TM2to1.trSupp Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp cU .halt))) :=
    Turing.TM1to0.tr_supports (M := Turing.TM2to1.tr Turing.PartrecToTM2.tr) hsupp1
  obtain ⟨mΓ, mQ, U, eΓ, _, hUhalts⟩ :=
    exists_finTM0_of_supports
      (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
      (Turing.TM1to0.trStmts (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
        (Turing.TM2to1.trSupp Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp cU .halt)))
      hsupp0
  let symHead : Fin (mΓ + 1) :=
    eΓ (true, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main
      (some Turing.PartrecToTM2.Γ'.cons))
  let symBit0 : Fin (mΓ + 1) :=
    eΓ (false, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main
      (some Turing.PartrecToTM2.Γ'.bit0))
  let symBit1 : Fin (mΓ + 1) :=
    eΓ (false, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main
      (some Turing.PartrecToTM2.Γ'.bit1))
  let encBits : ℕ → List (Fin (mΓ + 1)) := fun e =>
    (Turing.PartrecToTM2.trNat e).map (fun
      | Turing.PartrecToTM2.Γ'.bit0 => symBit0
      | Turing.PartrecToTM2.Γ'.bit1 => symBit1
      | _ => symHead)
  let enc : ℕ → List (Fin (mΓ + 1)) := fun e => symHead :: (encBits e).reverse
  have henc_eq : ∀ e : ℕ,
      enc e = (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList [e])).map eΓ := by
    intro e
    let toSym : Turing.PartrecToTM2.Γ' →
        Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ') :=
      fun a => (false, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main (some a))
    simp only [Turing.PartrecToTM2.trList, Turing.TM2to1.trInit, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      enc, encBits]
    change symHead :: (List.map _ (Turing.PartrecToTM2.trNat e)).reverse =
      symHead :: List.map eΓ (List.map toSym (Turing.PartrecToTM2.trNat e).reverse)
    congr 1
    rw [← List.map_reverse, List.map_map]
    apply List.map_congr_left
    intro g hg
    have hbit : g = Turing.PartrecToTM2.Γ'.bit0 ∨ g = Turing.PartrecToTM2.Γ'.bit1 := by
      have hpos : ∀ p : PosNum, ∀ x ∈ Turing.PartrecToTM2.trPosNum p,
          x = Turing.PartrecToTM2.Γ'.bit0 ∨ x = Turing.PartrecToTM2.Γ'.bit1 := by
        intro p
        induction p with
        | one => intro x hx; simp [Turing.PartrecToTM2.trPosNum] at hx; exact Or.inr hx
        | bit0 p ih =>
          intro x hx
          simp only [Turing.PartrecToTM2.trPosNum, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · exact ih x hx
        | bit1 p ih =>
          intro x hx
          simp only [Turing.PartrecToTM2.trPosNum, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inr rfl
          · exact ih x hx
      have hmem : g ∈ Turing.PartrecToTM2.trNat e := List.mem_reverse.mp hg
      unfold Turing.PartrecToTM2.trNat Turing.PartrecToTM2.trNum at hmem
      cases hnum : (e : Num) with
      | zero => rw [hnum] at hmem; simp at hmem
      | pos p => rw [hnum] at hmem; exact hpos p g hmem
    rcases hbit with rfl | rfl <;> rfl
  have hencBits_prim : Primrec encBits := by
    have hstep : Primrec₂ (fun (_ : Unit) (l : List (List (Fin (mΓ + 1)))) =>
        if l.length = 0 then some ([] : List (Fin (mΓ + 1)))
        else
          Option.casesOn (motive := fun _ => Option (List (Fin (mΓ + 1))))
            (l[l.length / 2]?) none (fun tl =>
            some ((if l.length % 2 = 0 then symBit0 else symBit1) :: tl))) := by
      refine Primrec.ite
        (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
        (Primrec.const (some [])) ?_
      have hdiv : Primrec (fun p : Unit × List (List (Fin (mΓ + 1))) => p.2.length / 2) :=
        Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2)
      have hget : Primrec (fun p : Unit × List (List (Fin (mΓ + 1))) =>
          p.2[p.2.length / 2]?) :=
        Primrec.list_getElem?.comp Primrec.snd hdiv
      have hbit : Primrec (fun p : Unit × List (List (Fin (mΓ + 1))) =>
          if p.2.length % 2 = 0 then symBit0 else symBit1) :=
        Primrec.ite
          (Primrec.eq.comp
            (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
            (Primrec.const 0))
          (Primrec.const symBit0) (Primrec.const symBit1)
      exact Primrec.option_casesOn hget (Primrec.const none)
        (Primrec.option_some.comp (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd))
    have hsr : Primrec (fun p : Unit × ℕ => encBits p.2) := by
      refine Primrec.nat_strong_rec (fun (_ : Unit) n => encBits n) hstep ?_
      intro _ n
      by_cases hn0 : n = 0
      · subst hn0
        simp [encBits, Turing.PartrecToTM2.trNat_zero]
      · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
        simp only [List.length_map, List.length_range, hn0, ↓reduceIte,
          List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq]
        conv_rhs => dsimp only [encBits]; rw [trNat_eq_binary_rec n]
        simp only [hn0, ↓reduceIte]
        by_cases hmod : n % 2 = 0 <;> simp only [hmod, ↓reduceIte, List.map_cons] <;> rfl
    exact hsr.comp ((Primrec.const ()).pair Primrec.id)
  have henc_prim : Primrec enc :=
    Primrec.list_cons.comp (Primrec.const symHead) (Primrec.list_reverse.comp hencBits_prim)
  refine ⟨mΓ, mQ, U, enc, henc_prim, fun e => ?_⟩
  rw [henc_eq e, hUhalts, Turing.TM1to0.tr_eval]
  have h21 : (Turing.TM1.eval (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
        (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList [e]))).Dom ↔
      (Turing.TM2.eval Turing.PartrecToTM2.tr Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList [e])).Dom :=
    Turing.TM2to1.tr_eval_dom (M := Turing.PartrecToTM2.tr)
      (k := Turing.PartrecToTM2.K'.main) (L := Turing.PartrecToTM2.trList [e])
  rw [h21]
  have htm2 : (Turing.TM2.eval Turing.PartrecToTM2.tr Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList [e])).Dom =
      (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.PartrecToTM2.init cU [e])).Dom := by
    change (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.TM2.init Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [e]))).Dom = _
    congr 2
    unfold Turing.TM2.init Turing.PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  rw [htm2]
  have htr : (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.PartrecToTM2.init cU [e])).Dom = (cU.eval [e]).Dom := by
    have h1 := Turing.PartrecToTM2.tr_eval cU [e]
    exact congrArg Part.Dom h1
  rw [htr]
  have hv := hcU ⟨[e], rfl⟩
  dsimp only [List.Vector.head] at hv
  have hvdom : (cU.eval [e]).Dom = (Ufn e).Dom := congrArg Part.Dom hv
  rw [hvdom]

/-! ## Section 3: Computation-History Encoding and Non-Valid-Computation CFG -/

/-- Boundary blank invariant for buffered configurations: starts and ends with `.inl 0`. -/
def HasZeroEnds {mΓ mQ : ℕ} (u : List (CfgSym mΓ mQ)) : Prop :=
  ∃ core : List (CfgSym mΓ mQ), u = [.inl 0] ++ core ++ [.inl 0]

/-- `initCfg x` always satisfies `HasZeroEnds`. -/
theorem initCfg_hasZeroEnds {mΓ mQ : ℕ} (x : List (Fin (mΓ + 1))) :
    HasZeroEnds (mQ := mQ) (initCfg x) := by
  cases x with
  | nil => exact ⟨[.inr 0, .inl 0], by simp [initCfg]⟩
  | cons c rest => exact ⟨.inr 0 :: .inl c :: rest.map Sum.inl, by simp [initCfg]⟩

/-- Any configuration produced by `nextCfg M u = some v` satisfies `HasZeroEnds`. -/
theorem nextCfg_hasZeroEnds {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) {u v : List (CfgSym mΓ mQ)}
    (h : nextCfg M u = some v) : HasZeroEnds v := by
  unfold nextCfg at h
  cases hs : splitCfg u with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨L, d, q, c, R⟩
    simp only [hs] at h
    cases ht : stepTriple M d q c with
    | none => simp [ht] at h
    | some t =>
      rcases t with ⟨t₀, t₁, t₂⟩
      simp only [ht, Option.some.injEq] at h
      subst h
      exact ⟨L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl, by simp [List.append_assoc]⟩

/-- Reversing a list preserves `HasZeroEnds`. -/
theorem hasZeroEnds_reverse {mΓ mQ : ℕ} {u : List (CfgSym mΓ mQ)} (h : HasZeroEnds u) :
    HasZeroEnds u.reverse := by
  obtain ⟨core, rfl⟩ := h
  exact ⟨core.reverse, by simp⟩

/-- Alternating separator symbol indexed by parity flag (`false ↦ sep0`, `true ↦ sep1`). -/
def sepOf {mΓ mQ : ℕ} (odd : Bool) : HistSym mΓ mQ :=
  if odd then .sep1 else .sep0

/-- Parity-oriented configuration: forward when `odd = false`, reversed when `odd = true`. -/
def orientCfg {mΓ mQ : ℕ} (odd : Bool) (u : List (CfgSym mΓ mQ)) : List (CfgSym mΓ mQ) :=
  if odd then u.reverse else u

/-- Render a list of configurations with alternating separators starting at parity `odd`. -/
def renderBlocksAux {mΓ mQ : ℕ} (odd : Bool) :
    List (List (CfgSym mΓ mQ)) → List (HistSym mΓ mQ)
  | [] => [sepOf odd]
  | c :: rest => [sepOf odd] ++ (orientCfg odd c).map .sym ++ renderBlocksAux (!odd) rest

/-- Render a block sequence starting with `.sep0` (forward even block 0). -/
def renderBlocks {mΓ mQ : ℕ} (cs : List (List (CfgSym mΓ mQ))) : List (HistSym mΓ mQ) :=
  renderBlocksAux false cs

/-- List of the `t + 1` configurations `C₀, C₁, ..., C_t` along a run of `M` on `x`. -/
def validHistBlocks {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) :
    ℕ → List (List (CfgSym mΓ mQ))
  | 0 => [initCfg x]
  | t + 1 => validHistBlocks M x t ++ [(stepN M x (t + 1)).getD []]

/-- Rendered alternating computation-history word for `t` steps of `M` on `x`. -/
def validHistOf {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) (t : ℕ) :
    List (HistSym mΓ mQ) :=
  renderBlocks (validHistBlocks M x t)

/-- `validHistBlocks M x t` has length `t + 1`. -/
theorem validHistBlocks_length {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) (t : ℕ) :
    (validHistBlocks M x t).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [validHistBlocks, ih]

/-- Entry `k ≤ t` of `validHistBlocks M x t` is `(stepN M x k).getD []`. -/
theorem validHistBlocks_getElem {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) :
    ∀ t k (hk : k < (validHistBlocks M x t).length),
      (validHistBlocks M x t)[k] = (stepN M x k).getD [] := by
  intro t
  induction t with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp [validHistBlocks] at hk; omega
    subst hk0
    rfl
  | succ t ih =>
    intro k hk
    have hlen : (validHistBlocks M x t).length = t + 1 := validHistBlocks_length M x t
    by_cases hlt : k < (validHistBlocks M x t).length
    · simp only [validHistBlocks, List.getElem_append_left hlt]
      exact ih k hlt
    · have hkeq : k = t + 1 := by
        simp only [validHistBlocks, List.length_append, List.length_singleton, hlen] at hk
        omega
      subst hkeq
      simp only [validHistBlocks, List.getElem_append_right (by omega : (validHistBlocks M x t).length ≤ t + 1),
        hlen, Nat.sub_self, List.getElem_cons_zero]

/-- `renderBlocksAux` always produces a word strictly longer than the number of blocks. -/
theorem renderBlocksAux_length_gt {mΓ mQ : ℕ} :
    ∀ (odd : Bool) (cs : List (List (CfgSym mΓ mQ))), cs.length < (renderBlocksAux odd cs).length
  | _, [] => by simp [renderBlocksAux]
  | odd, c :: rest => by
    have ih := renderBlocksAux_length_gt (!odd) rest
    simp only [renderBlocksAux, List.length_cons, List.length_append, List.length_map]
    omega

/-- Key length bound: `t < (validHistOf M x t).length`. -/
theorem validHistOf_length_gt {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) (t : ℕ) :
    t < (validHistOf M x t).length := by
  have h1 := renderBlocksAux_length_gt false (validHistBlocks M x t)
  rw [validHistBlocks_length] at h1
  exact Nat.lt_of_succ_lt h1

/-- First symbol of `renderBlocksAux odd cs` is always `sepOf odd`. -/
theorem renderBlocksAux_head {mΓ mQ : ℕ} (odd : Bool) (cs : List (List (CfgSym mΓ mQ))) :
    ∃ tail, renderBlocksAux odd cs = sepOf odd :: tail := by
  cases cs with
  | nil => exact ⟨[], rfl⟩
  | cons c rest =>
    exact ⟨(orientCfg odd c).map .sym ++ renderBlocksAux (!odd) rest, rfl⟩

/-- Unique first-separator splitting for `.sym`-mapped lists followed by a non-`.sym` separator. -/
theorem sym_list_sep_unique {mΓ mQ : ℕ} {u v : List (CfgSym mΓ mQ)}
    {sep₁ sep₂ : HistSym mΓ mQ} (hsep₁ : ∀ s, sep₁ ≠ .sym s) (hsep₂ : ∀ s, sep₂ ≠ .sym s)
    {r₁ r₂ : List (HistSym mΓ mQ)}
    (h : u.map .sym ++ sep₁ :: r₁ = v.map .sym ++ sep₂ :: r₂) :
    u = v ∧ sep₁ = sep₂ ∧ r₁ = r₂ := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons b v' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (hsep₁ b)
  | cons a u' ih =>
    cases v with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (hsep₂ a)
    | cons b v' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      have hab : a = b := HistSym.sym.inj h.1
      subst hab
      obtain ⟨hu, hs, hr⟩ := ih h.2
      exact ⟨congrArg (a :: ·) hu, hs, hr⟩

/-- Any nonempty `renderBlocks (c₀ :: rest)` has prefix `[.sep0] ++ c₀.map .sym ++ [.sep1]`. -/
theorem renderBlocks_prefix_head {mΓ mQ : ℕ} (c₀ : List (CfgSym mΓ mQ))
    (rest : List (List (CfgSym mΓ mQ))) :
    ([HistSym.sep0] ++ c₀.map HistSym.sym ++ [HistSym.sep1]).IsPrefix (renderBlocks (c₀ :: rest)) := by
  obtain ⟨tail, htail⟩ := renderBlocksAux_head true rest
  refine ⟨tail, ?_⟩
  simp only [renderBlocks, renderBlocksAux, sepOf, orientCfg, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, htail]
  simp [List.append_assoc]

/-- Matching the initial prefix `[.sep0] ++ c₀.map .sym ++ [.sep1]` forces the first block to equal
`c₀`. -/
theorem renderBlocks_prefix_eq {mΓ mQ : ℕ} (c₀ c₁ : List (CfgSym mΓ mQ))
    (rest : List (List (CfgSym mΓ mQ)))
    (hpre : ([HistSym.sep0] ++ c₀.map HistSym.sym ++ [HistSym.sep1]).IsPrefix
      (renderBlocks (c₁ :: rest))) :
    c₁ = c₀ := by
  obtain ⟨q, hq⟩ := hpre
  obtain ⟨tail, htail⟩ := renderBlocksAux_head true rest
  simp only [renderBlocks, renderBlocksAux, sepOf, orientCfg, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, htail, List.append_assoc, List.cons_append, List.cons.injEq, true_and] at hq
  have hsep : ∀ s : CfgSym mΓ mQ, (HistSym.sep1 : HistSym mΓ mQ) ≠ .sym s := fun _ h => by cases h
  exact (sym_list_sep_unique hsep hsep hq).1.symm

/-- Every adjacent pair `(i, i + 1)` in `renderBlocksAux odd cs` appears as a delimited substring
between matching outer separators `sepOf b` with inner separator `sepOf (!b)`. -/
theorem renderBlocksAux_mem_pair {mΓ mQ : ℕ} :
    ∀ (odd : Bool) (cs : List (List (CfgSym mΓ mQ))) (i : ℕ) (hi : i + 1 < cs.length),
      let b := Bool.xor odd (decide (i % 2 = 1))
      ∃ p q : List (HistSym mΓ mQ),
        renderBlocksAux odd cs =
          p ++ [sepOf b] ++ (orientCfg b cs[i]).map .sym ++ [sepOf (!b)] ++
            (orientCfg (!b) cs[i + 1]).map .sym ++ [sepOf b] ++ q := by
  intro odd cs
  induction cs generalizing odd with
  | nil => intro i hi; simp at hi
  | cons c rest ih =>
    intro i hi
    cases i with
    | zero =>
      cases rest with
      | nil => simp at hi
      | cons c' rest' =>
        obtain ⟨tail, htail⟩ := renderBlocksAux_head odd rest'
        refine ⟨[], tail, ?_⟩
        simp only [Nat.zero_mod, zero_ne_one, decide_false, Bool.xor_false, renderBlocksAux,
          Bool.not_not, List.getElem_cons_zero, List.getElem_cons_succ, htail]
        simp [List.append_assoc]
    | succ i' =>
      have hi' : i' + 1 < rest.length := by simp at hi; omega
      obtain ⟨p, q, hpq⟩ := ih (!odd) i' hi'
      have hxor : Bool.xor (!odd) (decide (i' % 2 = 1)) =
          Bool.xor odd (decide ((i' + 1) % 2 = 1)) := by
        cases odd <;> by_cases hm : i' % 2 = 1
        · have h2 : (i' + 1) % 2 ≠ 1 := by omega
          simp [hm, h2]
        · have h2 : (i' + 1) % 2 = 1 := by omega
          simp [hm, h2]
        · have h2 : (i' + 1) % 2 ≠ 1 := by omega
          simp [hm, h2]
        · have h2 : (i' + 1) % 2 = 1 := by omega
          simp [hm, h2]
      refine ⟨[sepOf odd] ++ (orientCfg odd c).map .sym ++ p, q, ?_⟩
      simp only [renderBlocksAux, hpq, hxor, List.getElem_cons_succ, List.append_assoc]

/-- Conversely, any substring `[sepOf b] ++ u.map .sym ++ [sepOf (!b)] ++ v.map .sym ++ [sepOf b]`
inside `renderBlocksAux odd cs` must come from an exact adjacent pair `(cs[i], cs[i + 1])`. -/
theorem renderBlocksAux_split_pair {mΓ mQ : ℕ} :
    ∀ (odd b : Bool) (cs : List (List (CfgSym mΓ mQ))) (p q : List (HistSym mΓ mQ))
      (u v : List (CfgSym mΓ mQ)),
      renderBlocksAux odd cs =
        p ++ [sepOf b] ++ u.map .sym ++ [sepOf (!b)] ++ v.map .sym ++ [sepOf b] ++ q →
      ∃ (i : ℕ) (hi : i + 1 < cs.length),
        Bool.xor odd (decide (i % 2 = 1)) = b ∧
        u = orientCfg b cs[i] ∧ v = orientCfg (!b) cs[i + 1] := by
  have hsep_ne_sym : ∀ (x : Bool) (s : CfgSym mΓ mQ), sepOf x ≠ .sym s := by
    intro x s; cases x <;> intro h <;> cases h
  intro odd b cs; induction cs generalizing odd with
  | nil => intro p q u v h; have hlen := congrArg List.length h; simp [renderBlocksAux] at hlen; omega
  | cons c rest ih =>
    intro p q u v h; cases p with
    | nil =>
      simp only [renderBlocksAux, List.nil_append, List.append_assoc, List.cons_append, List.cons.injEq] at h
      have hbo : odd = b := by cases odd <;> cases b <;> simp [sepOf] at h ⊢
      subst hbo; obtain ⟨tail, htail⟩ := renderBlocksAux_head (!odd) rest; rw [htail] at h
      obtain ⟨hu, _, hrest1⟩ := sym_list_sep_unique (hsep_ne_sym (!odd)) (hsep_ne_sym (!odd)) h.2
      cases rest with
      | nil =>
        simp only [renderBlocksAux, List.cons.injEq] at htail
        have hlen := congrArg List.length hrest1; simp [htail.2.symm] at hlen
      | cons c' rest' =>
        simp only [renderBlocksAux, List.append_assoc, List.cons_append, List.cons.injEq] at htail
        obtain ⟨tail2, htail2⟩ := renderBlocksAux_head odd rest'
        rw [← htail.2, Bool.not_not, htail2] at hrest1
        obtain ⟨hv, _, _⟩ := sym_list_sep_unique (hsep_ne_sym odd) (hsep_ne_sym odd) hrest1
        exact ⟨0, by simp, by simp, hu.symm, hv.symm⟩
    | cons s₀ p' =>
      simp only [renderBlocksAux, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at h
      have hp_ge : (orientCfg odd c).length ≤ p'.length := by
        by_contra hlt; have hlt' : p'.length < (orientCfg odd c).length := Nat.lt_of_not_ge hlt
        have hget := congrArg (fun l => l[p'.length]?) h.2
        rw [List.getElem?_append_left (l₁ := (orientCfg odd c).map HistSym.sym) (by simp [hlt']),
          List.getElem?_map, List.getElem?_eq_getElem hlt',
          List.getElem?_append_right (l₁ := p') (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
        exact hsep_ne_sym b _ (Option.some.inj hget).symm
      let p'' := p'.drop (orientCfg odd c).length
      have hrest_eq : renderBlocksAux (!odd) rest =
          p'' ++ [sepOf b] ++ u.map .sym ++ [sepOf (!b)] ++ v.map .sym ++ [sepOf b] ++ q := by
        have h1 := congrArg (List.drop (orientCfg odd c).length) h.2
        rw [List.drop_left' (l₁ := (orientCfg odd c).map HistSym.sym) (by simp),
          List.drop_append_of_le_length (l₁ := p') hp_ge] at h1
        simpa [p'', List.append_assoc] using h1
      obtain ⟨i', hi', hxor, hu, hv⟩ := ih (!odd) p'' q u v hrest_eq
      have hxor' : Bool.xor odd (decide ((i' + 1) % 2 = 1)) = b := by
        rw [← hxor]; cases odd <;> by_cases hm : i' % 2 = 1 <;> simp [hm, show (i' + 1) % 2 = 1 ↔ i' % 2 ≠ 1 by omega]
      exact ⟨i' + 1, by simp; omega, hxor', hu, hv⟩

/-- States of the finite structural DFA `histStructDFA M` verifying alternating separators,
boundary blanks, single-state block syntax, non-halting intermediate blocks, and a unique halting
final block. -/
inductive HistStructState (mΓ mQ : ℕ) : Type
  | init
  | startEven
  | preQEven
  | afterQEven : Fin (mQ + 1) → HistStructState mΓ mQ
  | tailEven : Bool → Bool → HistStructState mΓ mQ
  | startOdd
  | preQOdd : Fin (mΓ + 1) → HistStructState mΓ mQ
  | needTapeOdd : Bool → HistStructState mΓ mQ
  | tailOdd : Bool → Bool → HistStructState mΓ mQ
  | acceptDone
  | dead
deriving DecidableEq

/-- `Fintype` instance for `HistStructState mΓ mQ`. -/
instance instFintypeHistStructState (mΓ mQ : ℕ) : Fintype (HistStructState mΓ mQ) :=
  Fintype.ofEquiv (Fin 16 ⊕ Fin (mQ + 1) ⊕ Fin (mΓ + 1))
    { toFun := fun
        | .inl ⟨0, _⟩ => .init
        | .inl ⟨1, _⟩ => .startEven
        | .inl ⟨2, _⟩ => .preQEven
        | .inl ⟨3, _⟩ => .tailEven false false
        | .inl ⟨4, _⟩ => .tailEven false true
        | .inl ⟨5, _⟩ => .tailEven true false
        | .inl ⟨6, _⟩ => .tailEven true true
        | .inl ⟨7, _⟩ => .startOdd
        | .inl ⟨8, _⟩ => .needTapeOdd false
        | .inl ⟨9, _⟩ => .needTapeOdd true
        | .inl ⟨10, _⟩ => .tailOdd false false
        | .inl ⟨11, _⟩ => .tailOdd false true
        | .inl ⟨12, _⟩ => .tailOdd true false
        | .inl ⟨13, _⟩ => .tailOdd true true
        | .inl ⟨14, _⟩ => .acceptDone
        | .inl ⟨15, _⟩ => .dead
        | .inl ⟨_ + 16, h⟩ => absurd h (by omega)
        | .inr (.inl q) => .afterQEven q
        | .inr (.inr a) => .preQOdd a
      invFun := fun
        | .init => .inl ⟨0, by omega⟩
        | .startEven => .inl ⟨1, by omega⟩
        | .preQEven => .inl ⟨2, by omega⟩
        | .tailEven false false => .inl ⟨3, by omega⟩
        | .tailEven false true => .inl ⟨4, by omega⟩
        | .tailEven true false => .inl ⟨5, by omega⟩
        | .tailEven true true => .inl ⟨6, by omega⟩
        | .startOdd => .inl ⟨7, by omega⟩
        | .needTapeOdd false => .inl ⟨8, by omega⟩
        | .needTapeOdd true => .inl ⟨9, by omega⟩
        | .tailOdd false false => .inl ⟨10, by omega⟩
        | .tailOdd false true => .inl ⟨11, by omega⟩
        | .tailOdd true false => .inl ⟨12, by omega⟩
        | .tailOdd true true => .inl ⟨13, by omega⟩
        | .acceptDone => .inl ⟨14, by omega⟩
        | .dead => .inl ⟨15, by omega⟩
        | .afterQEven q => .inr (.inl q)
        | .preQOdd a => .inr (.inr a)
      left_inv := by
        intro x
        cases x with
        | inl i =>
          rcases i with ⟨v, hv⟩
          match v with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
          | _ + 16 => omega
        | inr y => cases y <;> rfl
      right_inv := by
        intro s
        cases s with
        | init | startEven | preQEven | startOdd | acceptDone | dead
          | afterQEven _ | preQOdd _ => rfl
        | tailEven h z => cases h <;> cases z <;> rfl
        | needTapeOdd h => cases h <;> rfl
        | tailOdd h z => cases h <;> cases z <;> rfl }

/-- Structural history DFA checking alternating `.sep0`/`.sep1` blocks, boundary blanks `.inl 0`,
single-state configuration syntax, non-halting intermediate blocks, and a unique halting final
block. -/
def histStructDFA {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) :
    DFA (HistSym mΓ mQ) (HistStructState mΓ mQ) where
  step s a :=
    match s, a with
    | .init, .sep0 => .startEven
    | .startEven, .sym (.inl c) => if c = 0 then .preQEven else .dead
    | .preQEven, .sym (.inl _) => .preQEven
    | .preQEven, .sym (.inr q) => .afterQEven q
    | .afterQEven q, .sym (.inl c) => .tailEven (M.step q c).isNone (decide (c = 0))
    | .tailEven h _, .sym (.inl c) => .tailEven h (decide (c = 0))
    | .tailEven false true, .sep1 => .startOdd
    | .tailEven true true, .sep1 => .acceptDone
    | .startOdd, .sym (.inl c) => if c = 0 then .preQOdd 0 else .dead
    | .preQOdd _, .sym (.inl c) => .preQOdd c
    | .preQOdd prev, .sym (.inr q) => .needTapeOdd (M.step q prev).isNone
    | .needTapeOdd h, .sym (.inl c) => .tailOdd h (decide (c = 0))
    | .tailOdd h _, .sym (.inl c) => .tailOdd h (decide (c = 0))
    | .tailOdd false true, .sep0 => .startEven
    | .tailOdd true true, .sep0 => .acceptDone
    | _, _ => .dead
  start := .init
  accept := {.acceptDone}

/-- `.dead` is an absorbing state of `histStructDFA M`. -/
theorem histStructDFA_evalFrom_dead {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (w : List (HistSym mΓ mQ)) :
    (histStructDFA M).evalFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- `.acceptDone` accepts only the empty suffix. -/
theorem histStructDFA_evalFrom_acceptDone {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ)
    (w : List (HistSym mΓ mQ)) :
    (histStructDFA M).evalFrom .acceptDone w = .acceptDone ↔ w = [] := by
  cases w with
  | nil => simp
  | cons a w =>
    rw [DFA.evalFrom_cons]
    have hst : (histStructDFA M).step .acceptDone a = .dead := by cases a <;> rfl
    rw [hst, histStructDFA_evalFrom_dead]
    simp

/-- Forward evaluation of a single even (forward) block in `histStructDFA M`. -/
theorem histStructDFA_eval_evenBlock {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) {u : List (CfgSym mΓ mQ)}
    (hfwd : IsForwardCfg u) (hz : HasZeroEnds u) :
    (histStructDFA M).evalFrom .startEven (u.map .sym ++ [.sep1]) =
      if isHaltingCfg M u then .acceptDone else .startOdd := by
  obtain ⟨L, R, d, c, q, rfl⟩ := hfwd
  have hsu : splitCfg (L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl) =
      some (L, d, q, c, R) := (splitCfg_eq_some _ L R d c q).mpr rfl
  have hhalt : isHaltingCfg M (L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl) =
      (M.step q c).isNone := by unfold isHaltingCfg; rw [hsu]
  rw [hhalt]; obtain ⟨core, hcore⟩ := hz
  have hfirst : (L ++ [d]).head? = some 0 := by
    have h1 := congrArg List.head? hcore
    cases L with
    | nil => simp at h1; exact congrArg some h1
    | cons a L' => simp at h1; exact congrArg some h1
  have hlast : (c :: R).getLast? = some 0 := by
    have h1 := congrArg List.getLast? hcore
    have h2 : (L.map Sum.inl ++ [Sum.inl d, Sum.inr q, Sum.inl c] ++ R.map Sum.inl).getLast? =
        ((c :: R).map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1)))).getLast? := by
      rw [show L.map Sum.inl ++ [Sum.inl d, Sum.inr q, Sum.inl c] ++ R.map Sum.inl =
          (L.map Sum.inl ++ [Sum.inl d, Sum.inr q]) ++ (c :: R).map Sum.inl by simp [List.append_assoc],
        List.getLast?_append_of_ne_nil _ (by simp)]
    rw [h2, List.getLast?_map, List.getLast?_concat] at h1
    cases hgl : (c :: R).getLast? with
    | none => rw [hgl] at h1; cases h1
    | some z => rw [hgl] at h1; exact congrArg some (Sum.inl.inj (Option.some.inj h1))
  have hpre : ∀ (t : List (Fin (mΓ + 1))),
      (histStructDFA M).evalFrom .preQEven (t.map (fun a => HistSym.sym (.inl a))) = .preQEven := by
    intro t; induction t with | nil => rfl | cons _ _ ih => exact ih
  have htail : ∀ (h z : Bool) (t : List (Fin (mΓ + 1))),
      (histStructDFA M).evalFrom (.tailEven h z) (t.map (fun a => HistSym.sym (.inl a))) =
        .tailEven h (match t.getLast? with | none => z | some a => decide (a = 0)) := by
    intro h z t; induction t generalizing z with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons, DFA.evalFrom_cons]
      change (histStructDFA M).evalFrom (.tailEven h (decide (a = 0))) _ = _; rw [ih]
      cases t with
      | nil => rfl
      | cons b t' =>
        rw [List.getLast?_cons_cons]
        cases hgl : (b :: t').getLast? with | none => simp at hgl | some _ => rfl
  obtain ⟨Ltail, hLtail⟩ : ∃ Ltail : List (Fin (mΓ + 1)), L ++ [d] = 0 :: Ltail := by
    cases h : L ++ [d] with
    | nil => simp at h
    | cons a Ltail =>
      rw [h] at hfirst; simp only [List.head?_cons, Option.some.injEq] at hfirst
      exact ⟨Ltail, by rw [hfirst]⟩
  have hsplit_u : (L.map Sum.inl ++ [Sum.inl d, Sum.inr q, Sum.inl c] ++ R.map Sum.inl).map HistSym.sym =
      [.sym (.inl 0)] ++ Ltail.map (fun a => HistSym.sym (.inl a)) ++
        [.sym (.inr q), .sym (.inl c)] ++ R.map (fun a => HistSym.sym (.inl a)) := by
    rw [show L.map Sum.inl ++ [Sum.inl d, Sum.inr q, Sum.inl c] ++ R.map Sum.inl =
        (L ++ [d]).map Sum.inl ++ [Sum.inr q, Sum.inl c] ++ R.map Sum.inl by simp [List.append_assoc], hLtail]
    simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  rw [hsplit_u, DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append,
    DFA.evalFrom_of_append, show (histStructDFA M).evalFrom .startEven [.sym (.inl 0)] = .preQEven by
      simp [histStructDFA], hpre Ltail,
    show (histStructDFA M).evalFrom .preQEven [.sym (.inr q), .sym (.inl c)] =
      .tailEven (M.step q c).isNone (decide (c = 0)) from rfl, htail]
  have hlast_z : (match R.getLast? with | none => decide (c = 0) | some a => decide (a = 0)) = true := by
    cases hR : R with
    | nil => rw [hR] at hlast; simp only [List.getLast?_singleton, Option.some.injEq] at hlast; simp [hlast]
    | cons b R' => rw [hR, List.getLast?_cons_cons] at hlast; rw [hlast]; simp
  rw [hlast_z]; cases (M.step q c).isNone <;> rfl

/-- Forward evaluation of a single odd (reversed) block in `histStructDFA M`. -/
theorem histStructDFA_eval_oddBlock {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) {u : List (CfgSym mΓ mQ)}
    (hfwd : IsForwardCfg u) (hz : HasZeroEnds u) :
    (histStructDFA M).evalFrom .startOdd (u.reverse.map .sym ++ [.sep0]) =
      if isHaltingCfg M u then .acceptDone else .startEven := by
  obtain ⟨L, R, d, c, q, rfl⟩ := hfwd
  have hsu : splitCfg (L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl) =
      some (L, d, q, c, R) := (splitCfg_eq_some _ L R d c q).mpr rfl
  have hhalt : isHaltingCfg M (L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl) =
      (M.step q c).isNone := by unfold isHaltingCfg; rw [hsu]
  rw [hhalt]; obtain ⟨core, hcore⟩ := hasZeroEnds_reverse hz
  have hrev_eq : (L.map Sum.inl ++ [Sum.inl d, Sum.inr q, Sum.inl c] ++ R.map Sum.inl).reverse =
      (R.reverse ++ [c]).map Sum.inl ++ [Sum.inr q, Sum.inl d] ++ L.reverse.map Sum.inl := by
    simp [List.map_reverse, List.append_assoc]
  rw [hrev_eq] at hcore ⊢
  have hfirst : (R.reverse ++ [c]).head? = some 0 := by
    have h1 := congrArg List.head? hcore
    cases hR : R.reverse ++ [c] with
    | nil => simp at hR
    | cons a _ =>
      rw [hR] at h1; simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq] at h1
      exact congrArg some (Sum.inl.inj h1)
  have hlast : (d :: L.reverse).getLast? = some 0 := by
    have h1 := congrArg List.getLast? hcore
    have h2 : ((R.reverse ++ [c]).map Sum.inl ++ [Sum.inr q, Sum.inl d] ++ L.reverse.map Sum.inl).getLast? =
        ((d :: L.reverse).map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1)))).getLast? := by
      rw [show (R.reverse ++ [c]).map Sum.inl ++ [Sum.inr q, Sum.inl d] ++ L.reverse.map Sum.inl =
          ((R.reverse ++ [c]).map Sum.inl ++ [Sum.inr q]) ++ (d :: L.reverse).map Sum.inl by
            simp [List.append_assoc], List.getLast?_append_of_ne_nil _ (by simp)]
    rw [h2, List.getLast?_map, List.getLast?_concat] at h1
    cases hgl : (d :: L.reverse).getLast? with
    | none => rw [hgl] at h1; cases h1
    | some z => rw [hgl] at h1; exact congrArg some (Sum.inl.inj (Option.some.inj h1))
  have hpre : ∀ (prev : Fin (mΓ + 1)) (t : List (Fin (mΓ + 1))),
      (histStructDFA M).evalFrom (.preQOdd prev) (t.map (fun a => HistSym.sym (.inl a))) =
        .preQOdd (match t.getLast? with | none => prev | some a => a) := by
    intro prev t; induction t generalizing prev with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons, DFA.evalFrom_cons]; change (histStructDFA M).evalFrom (.preQOdd a) _ = _; rw [ih]
      cases t with
      | nil => rfl
      | cons b t' =>
        rw [List.getLast?_cons_cons]
        cases hgl : (b :: t').getLast? with | none => simp at hgl | some _ => rfl
  have htail : ∀ (h z : Bool) (t : List (Fin (mΓ + 1))),
      (histStructDFA M).evalFrom (.tailOdd h z) (t.map (fun a => HistSym.sym (.inl a))) =
        .tailOdd h (match t.getLast? with | none => z | some a => decide (a = 0)) := by
    intro h z t; induction t generalizing z with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons, DFA.evalFrom_cons]
      change (histStructDFA M).evalFrom (.tailOdd h (decide (a = 0))) _ = _; rw [ih]
      cases t with
      | nil => rfl
      | cons b t' =>
        rw [List.getLast?_cons_cons]
        cases hgl : (b :: t').getLast? with | none => simp at hgl | some _ => rfl
  obtain ⟨Rtail, hRtail⟩ : ∃ Rtail : List (Fin (mΓ + 1)), R.reverse ++ [c] = 0 :: Rtail := by
    cases h : R.reverse ++ [c] with
    | nil => simp at h
    | cons a Rtail =>
      rw [h] at hfirst; simp only [List.head?_cons, Option.some.injEq] at hfirst
      exact ⟨Rtail, by rw [hfirst]⟩
  have hRtail_last : (match Rtail.getLast? with | none => (0 : Fin (mΓ + 1)) | some a => a) = c := by
    have hgl := congrArg List.getLast? hRtail; rw [List.getLast?_concat] at hgl
    cases Rtail with
    | nil => simp at hgl; exact hgl.symm
    | cons b Rtail' => rw [List.getLast?_cons_cons] at hgl; rw [← hgl]
  have hsplit_u : ((R.reverse ++ [c]).map Sum.inl ++ [Sum.inr q, Sum.inl d] ++
      L.reverse.map Sum.inl).map HistSym.sym =
      [.sym (.inl 0)] ++ Rtail.map (fun a => HistSym.sym (.inl a)) ++
        [.sym (.inr q), .sym (.inl d)] ++ L.reverse.map (fun a => HistSym.sym (.inl a)) := by
    rw [hRtail]; simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  rw [hsplit_u, DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append,
    DFA.evalFrom_of_append, show (histStructDFA M).evalFrom .startOdd [.sym (.inl 0)] = .preQOdd 0 by
      simp [histStructDFA], hpre 0 Rtail, hRtail_last,
    show (histStructDFA M).evalFrom (.preQOdd c) [.sym (.inr q), .sym (.inl d)] =
      .tailOdd (M.step q c).isNone (decide (d = 0)) from rfl, htail]
  have hlast_z : (match L.reverse.getLast? with | none => decide (d = 0) | some a => decide (a = 0)) = true := by
    cases hL : L.reverse with
    | nil => rw [hL] at hlast; simp only [List.getLast?_singleton, Option.some.injEq] at hlast; simp [hlast]
    | cons b L' => rw [hL, List.getLast?_cons_cons] at hlast; rw [hlast]; simp
  rw [hlast_z]; cases (M.step q c).isNone <;> rfl

/-- Backward extraction of one even block from `histStructDFA M` starting at `.startEven`. -/
theorem histStructDFA_extract_evenBlock {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (w : List (HistSym mΓ mQ))
    (hacc : (histStructDFA M).evalFrom .startEven w = .acceptDone) :
    ∃ (u : List (CfgSym mΓ mQ)) (rest : List (HistSym mΓ mQ)),
      w = u.map .sym ++ [.sep1] ++ rest ∧
      IsForwardCfg u ∧ HasZeroEnds u ∧
      ((isHaltingCfg M u = true ∧ rest = []) ∨
       (isHaltingCfg M u = false ∧ (histStructDFA M).evalFrom .startOdd rest = .acceptDone)) := by
  have hdead : ∀ s', (histStructDFA M).evalFrom .dead s' = .acceptDone → False := fun s' h => by
    rw [histStructDFA_evalFrom_dead] at h; cases h
  have htail : ∀ (h z : Bool) (w' : List (HistSym mΓ mQ)),
      (histStructDFA M).evalFrom (.tailEven h z) w' = .acceptDone →
      ∃ (R : List (Fin (mΓ + 1))) (rest : List (HistSym mΓ mQ)),
        w' = R.map (fun a => HistSym.sym (.inl a)) ++ [.sep1] ++ rest ∧
        (match R.getLast? with | none => z = true | some a => a = 0) ∧
        ((h = true ∧ rest = []) ∨ (h = false ∧ (histStructDFA M).evalFrom .startOdd rest = .acceptDone)) := by
    intro h z w'; induction w' generalizing z with
    | nil => intro hc; simp at hc
    | cons s w' ih =>
      intro hc; rw [DFA.evalFrom_cons] at hc
      cases s with
      | sym x => cases x with
        | inl a =>
          obtain ⟨R, rest, hw', hzR, hbr⟩ := ih (decide (a = 0)) hc
          refine ⟨a :: R, rest, by simp [hw'], ?_, hbr⟩
          cases R with
          | nil => simpa using hzR
          | cons b R' =>
            rw [List.getLast?_cons_cons]
            cases hgl : (b :: R').getLast? with
            | none => exact absurd hgl (by simp)
            | some _ => rw [hgl] at hzR; exact hzR
        | inr _ => exact (hdead _ hc).elim
      | sep0 => exact (hdead _ hc).elim
      | sep1 => cases z with
        | false =>
          have hd : (histStructDFA M).step (.tailEven h false) .sep1 = .dead := by cases h <;> rfl
          rw [hd] at hc; exact (hdead _ hc).elim
        | true => cases h with
          | true =>
            change (histStructDFA M).evalFrom .acceptDone w' = .acceptDone at hc
            rw [histStructDFA_evalFrom_acceptDone] at hc
            exact ⟨[], [], by simp [hc], rfl, Or.inl ⟨rfl, rfl⟩⟩
          | false => exact ⟨[], w', by simp, rfl, Or.inr ⟨rfl, hc⟩⟩
  have hpre : ∀ (w' : List (HistSym mΓ mQ)),
      (histStructDFA M).evalFrom .preQEven w' = .acceptDone →
      ∃ (T : List (Fin (mΓ + 1))) (q : Fin (mQ + 1)) (c : Fin (mΓ + 1))
        (R : List (Fin (mΓ + 1))) (rest : List (HistSym mΓ mQ)),
        w' = T.map (fun a => HistSym.sym (.inl a)) ++ [.sym (.inr q), .sym (.inl c)] ++
          R.map (fun a => HistSym.sym (.inl a)) ++ [.sep1] ++ rest ∧
        (match R.getLast? with | none => c = 0 | some a => a = 0) ∧
        (((M.step q c).isNone = true ∧ rest = []) ∨
         ((M.step q c).isNone = false ∧ (histStructDFA M).evalFrom .startOdd rest = .acceptDone)) := by
    intro w'; induction w' with
    | nil => intro hc; simp at hc
    | cons s w' ih =>
      intro hc; rw [DFA.evalFrom_cons] at hc
      cases s with
      | sym x => cases x with
        | inl a =>
          obtain ⟨T, q, c, R, rest, hw', hzR, hbr⟩ := ih hc
          exact ⟨a :: T, q, c, R, rest, by simp [hw'], hzR, hbr⟩
        | inr q => cases w' with
          | nil => simp [histStructDFA] at hc
          | cons s₂ w'' =>
            rw [DFA.evalFrom_cons] at hc
            cases s₂ with
            | sym x₂ => cases x₂ with
              | inl c =>
                obtain ⟨R, rest, hw'', hzR, hbr⟩ := htail (M.step q c).isNone (decide (c = 0)) w'' hc
                refine ⟨[], q, c, R, rest, by simp [hw''], ?_, hbr⟩
                cases R with | nil => simpa using hzR | cons _ _ => exact hzR
              | inr _ => exact (hdead _ hc).elim
            | sep0 => exact (hdead _ hc).elim
            | sep1 => exact (hdead _ hc).elim
      | sep0 => exact (hdead _ hc).elim
      | sep1 => exact (hdead _ hc).elim
  cases w with
  | nil => simp at hacc
  | cons s w' =>
    rw [DFA.evalFrom_cons] at hacc
    cases s with
    | sym x => cases x with
      | inl a =>
        by_cases ha : a = 0
        · subst ha
          have hst : (histStructDFA M).step .startEven (.sym (.inl 0)) = .preQEven := by simp [histStructDFA]
          rw [hst] at hacc
          obtain ⟨T, q, c, R, rest, hw', hzR, hbr⟩ := hpre w' hacc
          obtain ⟨L, d, hLd⟩ : ∃ (L : List (Fin (mΓ + 1))) (d : Fin (mΓ + 1)), 0 :: T = L ++ [d] :=
            ⟨(0 :: T).dropLast, (0 :: T).getLast (List.cons_ne_nil _ _),
              (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
          let u : List (CfgSym mΓ mQ) := L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl
          have hu_eq : u = .inl 0 :: T.map Sum.inl ++ [.inr q, .inl c] ++ R.map Sum.inl := by
            have h1 : L.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) ++ [.inl d] = (0 :: T).map Sum.inl := by
              rw [hLd, List.map_append]; rfl
            simp only [u]
            rw [show L.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) ++ [.inl d, .inr q, .inl c] =
                (L.map Sum.inl ++ [.inl d]) ++ [.inr q, .inl c] by simp, h1]; simp
          have hsu : splitCfg u = some (L, d, q, c, R) := (splitCfg_eq_some u L R d c q).mpr rfl
          have hhalt : isHaltingCfg M u = (M.step q c).isNone := by unfold isHaltingCfg; rw [hsu]
          have hz : HasZeroEnds u := by
            cases R using List.reverseRecOn with
            | nil =>
              simp only [List.getLast?_nil] at hzR; subst hzR
              exact ⟨T.map Sum.inl ++ [.inr q], by rw [hu_eq]; simp [List.append_assoc]⟩
            | append_singleton R' e =>
              rw [List.getLast?_concat] at hzR; subst hzR
              exact ⟨T.map Sum.inl ++ [.inr q, .inl c] ++ R'.map Sum.inl, by
                rw [hu_eq]; simp [List.map_append, List.append_assoc]⟩
          refine ⟨u, rest, ?_, ⟨L, R, d, c, q, rfl⟩, hz, ?_⟩
          · rw [hw', hu_eq]; simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
          · rwa [hhalt]
        · have hst : (histStructDFA M).step .startEven (.sym (.inl a)) = .dead := by simp [histStructDFA, ha]
          rw [hst] at hacc; exact (hdead _ hacc).elim
      | inr _ => exact (hdead _ hacc).elim
    | sep0 => exact (hdead _ hacc).elim
    | sep1 => exact (hdead _ hacc).elim

/-- Backward extraction of one odd (reversed) block from `histStructDFA M` starting at `.startOdd`. -/
theorem histStructDFA_extract_oddBlock {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (w : List (HistSym mΓ mQ))
    (hacc : (histStructDFA M).evalFrom .startOdd w = .acceptDone) :
    ∃ (u : List (CfgSym mΓ mQ)) (rest : List (HistSym mΓ mQ)),
      w = u.reverse.map .sym ++ [.sep0] ++ rest ∧
      IsForwardCfg u ∧ HasZeroEnds u ∧
      ((isHaltingCfg M u = true ∧ rest = []) ∨
       (isHaltingCfg M u = false ∧ (histStructDFA M).evalFrom .startEven rest = .acceptDone)) := by
  have hdead : ∀ s', (histStructDFA M).evalFrom .dead s' = .acceptDone → False := fun s' h => by
    rw [histStructDFA_evalFrom_dead] at h; cases h
  have htail : ∀ (h z : Bool) (w' : List (HistSym mΓ mQ)),
      (histStructDFA M).evalFrom (.tailOdd h z) w' = .acceptDone →
      ∃ (L' : List (Fin (mΓ + 1))) (rest : List (HistSym mΓ mQ)),
        w' = L'.map (fun a => HistSym.sym (.inl a)) ++ [.sep0] ++ rest ∧
        (match L'.getLast? with | none => z = true | some a => a = 0) ∧
        ((h = true ∧ rest = []) ∨ (h = false ∧ (histStructDFA M).evalFrom .startEven rest = .acceptDone)) := by
    intro h z w'; induction w' generalizing z with
    | nil => intro hc; simp at hc
    | cons s w' ih =>
      intro hc; rw [DFA.evalFrom_cons] at hc
      cases s with
      | sym x => cases x with
        | inl a =>
          obtain ⟨L', rest, hw', hzL, hbr⟩ := ih (decide (a = 0)) hc
          refine ⟨a :: L', rest, by simp [hw'], ?_, hbr⟩
          cases L' with
          | nil => simpa using hzL
          | cons b L'' =>
            rw [List.getLast?_cons_cons]
            cases hgl : (b :: L'').getLast? with
            | none => exact absurd hgl (by simp)
            | some _ => rw [hgl] at hzL; exact hzL
        | inr _ => exact (hdead _ hc).elim
      | sep1 => exact (hdead _ hc).elim
      | sep0 => cases z with
        | false =>
          have hd : (histStructDFA M).step (.tailOdd h false) .sep0 = .dead := by cases h <;> rfl
          rw [hd] at hc; exact (hdead _ hc).elim
        | true => cases h with
          | true =>
            change (histStructDFA M).evalFrom .acceptDone w' = .acceptDone at hc
            rw [histStructDFA_evalFrom_acceptDone] at hc
            exact ⟨[], [], by simp [hc], rfl, Or.inl ⟨rfl, rfl⟩⟩
          | false => exact ⟨[], w', by simp, rfl, Or.inr ⟨rfl, hc⟩⟩
  have hpre : ∀ (prev : Fin (mΓ + 1)) (w' : List (HistSym mΓ mQ)),
      (histStructDFA M).evalFrom (.preQOdd prev) w' = .acceptDone →
      ∃ (T : List (Fin (mΓ + 1))) (c : Fin (mΓ + 1)) (q : Fin (mQ + 1)) (d : Fin (mΓ + 1))
        (L' : List (Fin (mΓ + 1))) (rest : List (HistSym mΓ mQ)),
        prev :: T = (prev :: T).dropLast ++ [c] ∧
        w' = T.map (fun a => HistSym.sym (.inl a)) ++ [.sym (.inr q), .sym (.inl d)] ++
          L'.map (fun a => HistSym.sym (.inl a)) ++ [.sep0] ++ rest ∧
        (match L'.getLast? with | none => d = 0 | some a => a = 0) ∧
        (((M.step q c).isNone = true ∧ rest = []) ∨
         ((M.step q c).isNone = false ∧ (histStructDFA M).evalFrom .startEven rest = .acceptDone)) := by
    intro prev w'; induction w' generalizing prev with
    | nil => intro hc; simp at hc
    | cons s w' ih =>
      intro hc; rw [DFA.evalFrom_cons] at hc
      cases s with
      | sym x => cases x with
        | inl a =>
          obtain ⟨T, c, q, d, L', rest, hprev, hw', hzL, hbr⟩ := ih a hc
          refine ⟨a :: T, c, q, d, L', rest, ?_, by simp [hw'], hzL, hbr⟩
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil a T), List.cons_append]
          exact congrArg (prev :: ·) hprev
        | inr q => cases w' with
          | nil => simp [histStructDFA] at hc
          | cons s₂ w'' =>
            rw [DFA.evalFrom_cons] at hc
            cases s₂ with
            | sym x₂ => cases x₂ with
              | inl d =>
                obtain ⟨L', rest, hw'', hzL, hbr⟩ := htail (M.step q prev).isNone (decide (d = 0)) w'' hc
                refine ⟨[], prev, q, d, L', rest, rfl, by simp [hw''], ?_, hbr⟩
                cases L' with | nil => simpa using hzL | cons _ _ => exact hzL
              | inr _ => exact (hdead _ hc).elim
            | sep0 => exact (hdead _ hc).elim
            | sep1 => exact (hdead _ hc).elim
      | sep0 => exact (hdead _ hc).elim
      | sep1 => exact (hdead _ hc).elim
  cases w with
  | nil => simp at hacc
  | cons s w' =>
    rw [DFA.evalFrom_cons] at hacc
    cases s with
    | sym x => cases x with
      | inl a =>
        by_cases ha : a = 0
        · subst ha
          have hst : (histStructDFA M).step .startOdd (.sym (.inl 0)) = .preQOdd 0 := by simp [histStructDFA]
          rw [hst] at hacc
          obtain ⟨T, c, q, d, L', rest, h0T, hw', hzL, hbr⟩ := hpre 0 w' hacc
          let Rrev := (0 :: T).dropLast
          let u : List (CfgSym mΓ mQ) :=
            L'.reverse.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ Rrev.reverse.map Sum.inl
          have hu_rev : u.reverse = .inl 0 :: T.map Sum.inl ++ [.inr q, .inl d] ++ L'.map Sum.inl := by
            have h1 : Rrev.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) ++ [.inl c] = (0 :: T).map Sum.inl := by
              rw [← List.map_singleton, ← List.map_append, ← h0T]
            simp only [u, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.map_reverse, List.reverse_reverse]
            have h2 : Rrev.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) ++
                ([.inl c] ++ [.inr q] ++ [.inl d] ++ L'.map Sum.inl) =
                (Rrev.map Sum.inl ++ [.inl c]) ++ [.inr q, .inl d] ++ L'.map Sum.inl := by simp [List.append_assoc]
            simpa [List.append_assoc, h1] using h2
          have hsu : splitCfg u = some (L'.reverse, d, q, c, Rrev.reverse) :=
            (splitCfg_eq_some u L'.reverse Rrev.reverse d c q).mpr rfl
          have hhalt : isHaltingCfg M u = (M.step q c).isNone := by unfold isHaltingCfg; rw [hsu]
          have hz_rev : HasZeroEnds u.reverse := by
            cases L' using List.reverseRecOn with
            | nil =>
              simp only [List.getLast?_nil] at hzL; subst hzL
              exact ⟨T.map Sum.inl ++ [.inr q], by rw [hu_rev]; simp [List.append_assoc]⟩
            | append_singleton L'' e =>
              rw [List.getLast?_concat] at hzL; subst hzL
              exact ⟨T.map Sum.inl ++ [.inr q, .inl d] ++ L''.map Sum.inl, by
                rw [hu_rev]; simp [List.map_append, List.append_assoc]⟩
          have hz : HasZeroEnds u := by simpa [List.reverse_reverse] using hasZeroEnds_reverse hz_rev
          refine ⟨u, rest, ?_, ⟨L'.reverse, Rrev.reverse, d, c, q, rfl⟩, hz, ?_⟩
          · rw [hw', hu_rev]; simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
          · rwa [hhalt]
        · have hst : (histStructDFA M).step .startOdd (.sym (.inl a)) = .dead := by simp [histStructDFA, ha]
          rw [hst] at hacc; exact (hdead _ hacc).elim
      | inr _ => exact (hdead _ hacc).elim
    | sep0 => exact (hdead _ hacc).elim
    | sep1 => exact (hdead _ hacc).elim

/-- Exact language characterization of `histStructDFA M`: a word `w` is accepted iff it is the
alternating rendering `renderBlocks cs` of a nonempty list `cs` of well-formed zero-ended
configurations whose non-last entries are non-halting and whose last entry is halting. -/
theorem histStructDFA_accepts {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (w : List (HistSym mΓ mQ)) :
    w ∈ (histStructDFA M).accepts ↔
      ∃ cs : List (List (CfgSym mΓ mQ)),
        cs ≠ [] ∧ w = renderBlocks cs ∧
        (∀ i (hi : i < cs.length), IsForwardCfg cs[i] ∧ HasZeroEnds cs[i]) ∧
        (∀ i (hi : i + 1 < cs.length), isHaltingCfg M cs[i] = false) ∧
        (∀ hne : 0 < cs.length, isHaltingCfg M cs[cs.length - 1] = true) := by
  let startOf : Bool → HistStructState mΓ mQ := fun b => if b then .startOdd else .startEven
  have hfwd_aux : ∀ (odd : Bool) (cs : List (List (CfgSym mΓ mQ))),
      cs ≠ [] →
      (∀ i (hi : i < cs.length), IsForwardCfg cs[i] ∧ HasZeroEnds cs[i]) →
      (∀ i (hi : i + 1 < cs.length), isHaltingCfg M cs[i] = false) →
      (∀ hne : 0 < cs.length, isHaltingCfg M cs[cs.length - 1] = true) →
      (histStructDFA M).evalFrom (startOf odd) (renderBlocksAux odd cs).tail = .acceptDone := by
    intro odd cs
    induction cs generalizing odd with
    | nil => intro hne; exact absurd rfl hne
    | cons c rest ih =>
      intro _ hall hnonh hlast
      have hc_ok := hall 0 (by simp)
      cases rest with
      | nil =>
        have hch : isHaltingCfg M c = true := hlast (by simp)
        cases odd with
        | false =>
          simpa [startOf, renderBlocksAux, orientCfg, sepOf, hch] using
            histStructDFA_eval_evenBlock M hc_ok.1 hc_ok.2
        | true =>
          simpa [startOf, renderBlocksAux, orientCfg, sepOf, hch] using
            histStructDFA_eval_oddBlock M hc_ok.1 hc_ok.2
      | cons c' rest' =>
        have hcn : isHaltingCfg M c = false := hnonh 0 (by simp)
        have hhead_tail : (renderBlocksAux odd (c :: c' :: rest')).tail =
            ((orientCfg odd c).map .sym ++ [sepOf (!odd)]) ++ (renderBlocksAux (!odd) (c' :: rest')).tail := by
          simp only [renderBlocksAux, List.cons_append, List.tail_cons]; simp [List.append_assoc]
        rw [hhead_tail, DFA.evalFrom_of_append]
        have hstep1 : (histStructDFA M).evalFrom (startOf odd) ((orientCfg odd c).map .sym ++ [sepOf (!odd)]) =
            startOf (!odd) := by
          cases odd with
          | false => simpa [startOf, orientCfg, sepOf, hcn] using histStructDFA_eval_evenBlock M hc_ok.1 hc_ok.2
          | true => simpa [startOf, orientCfg, sepOf, hcn] using histStructDFA_eval_oddBlock M hc_ok.1 hc_ok.2
        rw [hstep1]
        exact ih (!odd) (by simp) (fun i hi => hall (i + 1) (by simp at hi ⊢; omega))
          (fun i hi => hnonh (i + 1) (by simp at hi ⊢; omega)) (fun _ => by simpa using hlast (by simp))
  have hbwd_aux : ∀ (n : ℕ) (odd : Bool) (w' : List (HistSym mΓ mQ)),
      w'.length ≤ n → (histStructDFA M).evalFrom (startOf odd) w' = .acceptDone →
      ∃ cs : List (List (CfgSym mΓ mQ)),
        cs ≠ [] ∧ (sepOf odd :: w') = renderBlocksAux odd cs ∧
        (∀ i (hi : i < cs.length), IsForwardCfg cs[i] ∧ HasZeroEnds cs[i]) ∧
        (∀ i (hi : i + 1 < cs.length), isHaltingCfg M cs[i] = false) ∧
        (∀ hne : 0 < cs.length, isHaltingCfg M cs[cs.length - 1] = true) := by
    intro n; induction n with
    | zero =>
      intro odd w' hlen hacc
      have hw : w' = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hw; cases odd <;> simp [startOf] at hacc
    | succ n ih =>
      intro odd w' hlen hacc
      have hex : ∃ (u : List (CfgSym mΓ mQ)) (rest : List (HistSym mΓ mQ)),
          w' = (orientCfg odd u).map .sym ++ [sepOf (!odd)] ++ rest ∧
          IsForwardCfg u ∧ HasZeroEnds u ∧
          ((isHaltingCfg M u = true ∧ rest = []) ∨
           (isHaltingCfg M u = false ∧ (histStructDFA M).evalFrom (startOf (!odd)) rest = .acceptDone)) := by
        cases odd with
        | false => simpa [startOf, orientCfg, sepOf] using histStructDFA_extract_evenBlock M w' hacc
        | true => simpa [startOf, orientCfg, sepOf] using histStructDFA_extract_oddBlock M w' hacc
      obtain ⟨u, rest, hw', hfwd, hz, hbr⟩ := hex
      rcases hbr with ⟨hhalt, rfl⟩ | ⟨hnonh, hrest⟩
      · refine ⟨[u], by simp, by simp [hw', renderBlocksAux], fun i hi => ?_, fun i hi => by simp at hi,
          fun _ => by simpa using hhalt⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact ⟨hfwd, hz⟩
      · have hrest_len : rest.length ≤ n := by
          have h1 := congrArg List.length hw'
          simp only [List.length_append, List.length_singleton, List.length_map] at h1; omega
        obtain ⟨cs', hcs'_ne, hcs'_eq, hall', hnonh', hlast'⟩ := ih (!odd) rest hrest_len hrest
        refine ⟨u :: cs', by simp, ?_, ?_, ?_, ?_⟩
        · simp only [renderBlocksAux, List.singleton_append, hw', List.append_assoc]; congr 1; rw [← hcs'_eq]; simp
        · intro i hi; cases i with | zero => exact ⟨hfwd, hz⟩ | succ i' => exact hall' i' (by simp at hi; omega)
        · intro i hi; cases i with | zero => exact hnonh | succ i' => exact hnonh' i' (by simp at hi; omega)
        · intro _
          have hsub : (u :: cs').length - 1 = (cs'.length - 1) + 1 := by
            have := List.length_pos_iff_ne_nil.mpr hcs'_ne; simp; omega
          simp only [hsub, List.getElem_cons_succ]
          exact hlast' (List.length_pos_iff_ne_nil.mpr hcs'_ne)
  change (histStructDFA M).evalFrom .init w = .acceptDone ↔ _
  constructor
  · intro hacc; cases w with
    | nil => simp at hacc
    | cons s w' =>
      rw [DFA.evalFrom_cons] at hacc
      cases s with
      | sep0 => exact hbwd_aux w'.length false w' (le_refl _) hacc
      | sep1 =>
        change (histStructDFA M).evalFrom .dead w' = .acceptDone at hacc
        rw [histStructDFA_evalFrom_dead] at hacc; cases hacc
      | sym _ =>
        change (histStructDFA M).evalFrom .dead w' = .acceptDone at hacc
        rw [histStructDFA_evalFrom_dead] at hacc; cases hacc
  · rintro ⟨cs, hne, rfl, hall, hnonh, hlast⟩
    obtain ⟨tl, htl⟩ := renderBlocksAux_head false cs
    change (histStructDFA M).evalFrom .init (renderBlocksAux false cs) = .acceptDone
    rw [htl, DFA.evalFrom_cons, show (histStructDFA M).step .init (sepOf false) = startOf false from rfl,
      show tl = (renderBlocksAux false cs).tail by rw [htl]; rfl]
    exact hfwd_aux false cs hne hall hnonh hlast

/-- Twelve-nonterminal linear grammar alphabet for detecting any adjacent configuration mismatch. -/
inductive BadPairNT : Type
  | start | lenEq | lenLeft | lenRight
  | preWait | preNeedTape | preSeekQ
  | postSeekQ | postSkipB | postReady
  | winWait | anyMid
  deriving DecidableEq

/-- Parity-oriented 3-symbol rewrite table matching `orientCfg odd u` against
`orientCfg odd w_core`. -/
def tripleTable {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (odd : Bool)
    (a : Fin (mΓ + 1)) (q : Fin (mQ + 1)) (b : Fin (mΓ + 1)) :
    Option (CfgSym mΓ mQ × CfgSym mΓ mQ × CfgSym mΓ mQ) :=
  if odd then (stepTriple M b q a).map (fun t => (t.2.2, t.2.1, t.1))
  else stepTriple M a q b

/-- Linear context-free grammar generating every parity-`odd` delimited pair
`U.map .sym ++ [sepOf (!odd)] ++ ([.inl 0] ++ V.reverse ++ [.inl 0]).map .sym` that fails the
one-step transition relation of `M`. -/
noncomputable def badPairLinCFG {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (odd : Bool) :
    LinearCFG (HistSym mΓ mQ) BadPairNT := by
  classical
  let sepMid : HistSym mΓ mQ := sepOf (!odd)
  let z0 : HistSym mΓ mQ := .sym (.inl 0)
  let U : Finset (CfgSym mΓ mQ) := Finset.univ
  let G : Finset (Fin (mΓ + 1)) := Finset.univ
  let Q : Finset (Fin (mQ + 1)) := Finset.univ
  let rStart : Finset (BadPairNT × List (HistSym mΓ mQ) × BadPairNT × List (HistSym mΓ mQ)) :=
    { (.start, [], .lenEq, [z0]), (.start, [], .preWait, [z0]),
      (.start, [], .postSeekQ, [z0]), (.start, [], .winWait, [z0]) }
  let rLenEq :=
    (U ×ˢ U).image (fun p => (BadPairNT.lenEq, [HistSym.sym p.1], BadPairNT.lenEq, [HistSym.sym p.2])) ∪
    U.image (fun x => (BadPairNT.lenEq, [HistSym.sym x], BadPairNT.lenLeft, ([] : List (HistSym mΓ mQ)))) ∪
    U.image (fun y => (BadPairNT.lenEq, ([] : List (HistSym mΓ mQ)), BadPairNT.lenRight, [HistSym.sym y]))
  let rLenLR :=
    U.image (fun x => (BadPairNT.lenLeft, [HistSym.sym x], BadPairNT.lenLeft, ([] : List (HistSym mΓ mQ)))) ∪
    U.image (fun y => (BadPairNT.lenRight, ([] : List (HistSym mΓ mQ)), BadPairNT.lenRight, [HistSym.sym y]))
  let rPre :=
    (U ×ˢ U).image (fun p => (BadPairNT.preWait, [HistSym.sym p.1], BadPairNT.preWait, [HistSym.sym p.2])) ∪
    ((G ×ˢ U).filter (fun p => p.2 ≠ .inl p.1)).image
      (fun p => (BadPairNT.preWait, [HistSym.sym (.inl p.1)], BadPairNT.preNeedTape, [HistSym.sym p.2])) ∪
    G.image (fun a => (BadPairNT.preNeedTape, [HistSym.sym (.inl a)], BadPairNT.preSeekQ, [])) ∪
    G.image (fun a => (BadPairNT.preSeekQ, [HistSym.sym (.inl a)], BadPairNT.preSeekQ, [])) ∪
    Q.image (fun q => (BadPairNT.preSeekQ, [HistSym.sym (.inr q)], BadPairNT.anyMid, []))
  let rPost :=
    (G ×ˢ U).image (fun p => (BadPairNT.postSeekQ, [HistSym.sym (.inl p.1)], BadPairNT.postSeekQ, [HistSym.sym p.2])) ∪
    (Q ×ˢ U).image (fun p => (BadPairNT.postSeekQ, [HistSym.sym (.inr p.1)], BadPairNT.postSkipB, [HistSym.sym p.2])) ∪
    (G ×ˢ U).image (fun p => (BadPairNT.postSkipB, [HistSym.sym (.inl p.1)], BadPairNT.postReady, [HistSym.sym p.2])) ∪
    (U ×ˢ U).image (fun p => (BadPairNT.postReady, [HistSym.sym p.1], BadPairNT.postReady, [HistSym.sym p.2])) ∪
    ((G ×ˢ U).filter (fun p => p.2 ≠ .inl p.1)).image
      (fun p => (BadPairNT.postReady, [HistSym.sym (.inl p.1)], BadPairNT.anyMid, [HistSym.sym p.2]))
  let rWin :=
    (G ×ˢ U).image (fun p => (BadPairNT.winWait, [HistSym.sym (.inl p.1)], BadPairNT.winWait, [HistSym.sym p.2])) ∪
    (((G ×ˢ Q ×ˢ G) ×ˢ (U ×ˢ U ×ˢ U)).filter (fun p =>
      match tripleTable M odd p.1.1 p.1.2.1 p.1.2.2 with
      | some y => p.2 ≠ y
      | none => false)).image
      (fun p => (BadPairNT.winWait,
        [HistSym.sym (.inl p.1.1), HistSym.sym (.inr p.1.2.1), HistSym.sym (.inl p.1.2.2)],
        BadPairNT.anyMid,
        [HistSym.sym p.2.2.2, HistSym.sym p.2.2.1, HistSym.sym p.2.1]))
  let rAny :=
    U.image (fun x => (BadPairNT.anyMid, [HistSym.sym x], BadPairNT.anyMid, ([] : List (HistSym mΓ mQ)))) ∪
    U.image (fun y => (BadPairNT.anyMid, ([] : List (HistSym mΓ mQ)), BadPairNT.anyMid, [HistSym.sym y]))
  exact {
    initial := .start
    stepRules := rStart ∪ rLenEq ∪ rLenLR ∪ rPre ∪ rPost ∪ rWin ∪ rAny
    termRules := { (.lenLeft, [sepMid, z0]), (.lenRight, [sepMid, z0]), (.anyMid, [sepMid, z0]) }
  }

/-- Soundness predicate for the 12 nonterminals of `badPairLinCFG M odd`. -/
def BadPairInv {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (odd : Bool) :
    BadPairNT → List (HistSym mΓ mQ) → Prop
  | .anyMid, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym
  | .lenLeft, m =>
      ∃ U : List (CfgSym mΓ mQ), m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)]
  | .lenRight, m =>
      ∃ V : List (CfgSym mΓ mQ), m = [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym
  | .lenEq, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym ∧ U.length ≠ V.length
  | .preSeekQ, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym ∧
        ∃ q : Fin (mQ + 1), .inr q ∈ U
  | .preNeedTape, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym ∧
        ∃ (a : Fin (mΓ + 1)) (U' : List (CfgSym mΓ mQ)), U = .inl a :: U' ∧ ∃ q, .inr q ∈ U'
  | .preWait, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym ∧
        ∃ (p₁ p₂ : List (CfgSym mΓ mQ)) (x a : Fin (mΓ + 1)) (y : CfgSym mΓ mQ)
          (U' V' : List (CfgSym mΓ mQ)),
          p₁.length = p₂.length ∧ U = p₁ ++ [.inl x, .inl a] ++ U' ∧
          (∃ q, .inr q ∈ U') ∧ V = p₂ ++ [y] ++ V' ∧ y ≠ .inl x
  | .postReady, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym ∧
        ∃ (p₁ p₂ : List (CfgSym mΓ mQ)) (x : Fin (mΓ + 1)) (y : CfgSym mΓ mQ)
          (U' V' : List (CfgSym mΓ mQ)),
          p₁.length = p₂.length ∧ U = p₁ ++ [.inl x] ++ U' ∧ V = p₂ ++ [y] ++ V' ∧ y ≠ .inl x
  | .postSkipB, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym ∧
        ∃ (b₀ : Fin (mΓ + 1)) (v₀ : CfgSym mΓ mQ) (p₁ p₂ : List (CfgSym mΓ mQ))
          (x : Fin (mΓ + 1)) (y : CfgSym mΓ mQ) (U' V' : List (CfgSym mΓ mQ)),
          p₁.length = p₂.length ∧ U = .inl b₀ :: (p₁ ++ [.inl x] ++ U') ∧
          V = v₀ :: (p₂ ++ [y] ++ V') ∧ y ≠ .inl x
  | .postSeekQ, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym ∧
        ∃ (r₁ r₂ : List (CfgSym mΓ mQ)) (q₀ : Fin (mQ + 1)) (vq : CfgSym mΓ mQ)
          (b₀ : Fin (mΓ + 1)) (vb : CfgSym mΓ mQ) (p₁ p₂ : List (CfgSym mΓ mQ))
          (x : Fin (mΓ + 1)) (y : CfgSym mΓ mQ) (U' V' : List (CfgSym mΓ mQ)),
          r₁.length = r₂.length ∧ p₁.length = p₂.length ∧
          U = r₁ ++ [.inr q₀, .inl b₀] ++ p₁ ++ [.inl x] ++ U' ∧
          V = r₂ ++ [vq, vb] ++ p₂ ++ [y] ++ V' ∧ y ≠ .inl x
  | .winWait, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ V.reverse.map .sym ∧
        ∃ (p₁ p₂ : List (CfgSym mΓ mQ)) (a₀ b₀ : Fin (mΓ + 1)) (q₀ : Fin (mQ + 1))
          (v₀ v₁ v₂ y₀ y₁ y₂ : CfgSym mΓ mQ) (U' V' : List (CfgSym mΓ mQ)),
          p₁.length = p₂.length ∧ U = p₁ ++ [.inl a₀, .inr q₀, .inl b₀] ++ U' ∧
          V = p₂ ++ [v₀, v₁, v₂] ++ V' ∧ tripleTable M odd a₀ q₀ b₀ = some (y₀, y₁, y₂) ∧
          (v₀, v₁, v₂) ≠ (y₀, y₁, y₂)
  | .start, m =>
      ∃ U V : List (CfgSym mΓ mQ),
        m = U.map .sym ++ [sepOf (!odd)] ++ ([Sum.inl 0] ++ V.reverse ++ [Sum.inl 0]).map HistSym.sym ∧
        (U.length ≠ V.length ∨
         (∃ (p₁ p₂ : List (CfgSym mΓ mQ)) (x a : Fin (mΓ + 1)) (y : CfgSym mΓ mQ)
            (U' V' : List (CfgSym mΓ mQ)),
            p₁.length = p₂.length ∧ U = p₁ ++ [.inl x, .inl a] ++ U' ∧
            (∃ q, .inr q ∈ U') ∧ V = p₂ ++ [y] ++ V' ∧ y ≠ .inl x) ∨
         (∃ (r₁ r₂ : List (CfgSym mΓ mQ)) (q₀ : Fin (mQ + 1)) (vq : CfgSym mΓ mQ)
            (b₀ : Fin (mΓ + 1)) (vb : CfgSym mΓ mQ) (p₁ p₂ : List (CfgSym mΓ mQ))
            (x : Fin (mΓ + 1)) (y : CfgSym mΓ mQ) (U' V' : List (CfgSym mΓ mQ)),
            r₁.length = r₂.length ∧ p₁.length = p₂.length ∧
            U = r₁ ++ [.inr q₀, .inl b₀] ++ p₁ ++ [.inl x] ++ U' ∧
            V = r₂ ++ [vq, vb] ++ p₂ ++ [y] ++ V' ∧ y ≠ .inl x) ∨
         (∃ (p₁ p₂ : List (CfgSym mΓ mQ)) (a₀ b₀ : Fin (mΓ + 1)) (q₀ : Fin (mQ + 1))
            (v₀ v₁ v₂ y₀ y₁ y₂ : CfgSym mΓ mQ) (U' V' : List (CfgSym mΓ mQ)),
            p₁.length = p₂.length ∧ U = p₁ ++ [.inl a₀, .inr q₀, .inl b₀] ++ U' ∧
            V = p₂ ++ [v₀, v₁, v₂] ++ V' ∧ tripleTable M odd a₀ q₀ b₀ = some (y₀, y₁, y₂) ∧
            (v₀, v₁, v₂) ≠ (y₀, y₁, y₂)))

/-- Every word derived in `badPairLinCFG M odd` satisfies `BadPairInv M odd`. -/
theorem badPairLinCFG_inv {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (odd : Bool)
    {A : BadPairNT} {w : List (HistSym mΓ mQ)}
    (h : (badPairLinCFG M odd).Reaches A w) : BadPairInv M odd A w := by
  induction h with
  | @term A w hmem =>
    simp only [badPairLinCFG, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨[], by simp⟩
    · exact ⟨[], by simp⟩
    · exact ⟨[], [], by simp⟩
  | @step A B l r m hmem _ ih =>
    simp only [badPairLinCFG, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Prod.mk.injEq] at hmem
    rcases hmem with ((((((hS | hLE) | hLR) | hPre) | hPost) | hWin) | hAny)
    · rcases hS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨U, V, rfl, hne⟩ := ih
        exact ⟨U, V, by simp [List.append_assoc], Or.inl hne⟩
      · obtain ⟨U, V, rfl, hpre⟩ := ih
        exact ⟨U, V, by simp [List.append_assoc], Or.inr (Or.inl hpre)⟩
      · obtain ⟨U, V, rfl, hpost⟩ := ih
        exact ⟨U, V, by simp [List.append_assoc], Or.inr (Or.inr (Or.inl hpost))⟩
      · obtain ⟨U, V, rfl, hwin⟩ := ih
        exact ⟨U, V, by simp [List.append_assoc], Or.inr (Or.inr (Or.inr hwin))⟩
    · rcases hLE with (⟨⟨x, y⟩, rfl, rfl, rfl, rfl⟩ | ⟨x, rfl, rfl, rfl, rfl⟩) | ⟨y, rfl, rfl, rfl, rfl⟩
      · obtain ⟨U, V, rfl, hne⟩ := ih
        exact ⟨x :: U, y :: V, by simp [List.append_assoc], by simpa using hne⟩
      · obtain ⟨U, rfl⟩ := ih
        exact ⟨x :: U, [], by simp, by simp⟩
      · obtain ⟨V, rfl⟩ := ih
        exact ⟨[], y :: V, by simp, by simp⟩
    · rcases hLR with ⟨x, rfl, rfl, rfl, rfl⟩ | ⟨y, rfl, rfl, rfl, rfl⟩
      · obtain ⟨U, rfl⟩ := ih
        exact ⟨x :: U, by simp⟩
      · obtain ⟨V, rfl⟩ := ih
        exact ⟨y :: V, by simp⟩
    · rcases hPre with (((⟨⟨x, y⟩, rfl, rfl, rfl, rfl⟩ | ⟨⟨x, y⟩, hne, rfl, rfl, rfl, rfl⟩) |
        ⟨a, rfl, rfl, rfl, rfl⟩) | ⟨a, rfl, rfl, rfl, rfl⟩) | ⟨q, rfl, rfl, rfl, rfl⟩
      · obtain ⟨U, V, rfl, p₁, p₂, x₀, a₀, y₀, U', V', hlen, hU, hq, hV, hne⟩ := ih
        refine ⟨x :: U, y :: V, by simp [List.append_assoc],
          x :: p₁, y :: p₂, x₀, a₀, y₀, U', V', by simp [hlen], by simp [hU], hq, by simp [hV], hne⟩
      · obtain ⟨U, V, rfl, a, U', rfl, hq⟩ := ih
        exact ⟨.inl x :: .inl a :: U', y :: V, by simp [List.append_assoc],
          [], [], x, a, y, U', V, rfl, rfl, hq, rfl, hne⟩
      · obtain ⟨U, V, rfl, hq⟩ := ih
        exact ⟨.inl a :: U, V, by simp [List.append_assoc], a, U, rfl, hq⟩
      · obtain ⟨U, V, rfl, q, hq⟩ := ih
        exact ⟨.inl a :: U, V, by simp [List.append_assoc], q, List.mem_cons_of_mem _ hq⟩
      · obtain ⟨U, V, rfl⟩ := ih
        exact ⟨.inr q :: U, V, by simp [List.append_assoc], q, List.mem_cons_self⟩
    · rcases hPost with (((⟨⟨a, y⟩, rfl, rfl, rfl, rfl⟩ | ⟨⟨q, y⟩, rfl, rfl, rfl, rfl⟩) |
        ⟨⟨b, y⟩, rfl, rfl, rfl, rfl⟩) | ⟨⟨x, y⟩, rfl, rfl, rfl, rfl⟩) |
        ⟨⟨x, y⟩, hne, rfl, rfl, rfl, rfl⟩
      · obtain ⟨U, V, rfl, r₁, r₂, q₀, vq, b₀, vb, p₁, p₂, x₀, y₀, U', V', hr, hp, hU, hV, hne⟩ := ih
        exact ⟨.inl a :: U, y :: V, by simp [List.append_assoc],
          .inl a :: r₁, y :: r₂, q₀, vq, b₀, vb, p₁, p₂, x₀, y₀, U', V', by simp [hr], hp,
          by simp [hU], by simp [hV], hne⟩
      · obtain ⟨U, V, rfl, b₀, v₀, p₁, p₂, x₀, y₀, U', V', hp, hU, hV, hne⟩ := ih
        exact ⟨.inr q :: U, y :: V, by simp [List.append_assoc],
          [], [], q, y, b₀, v₀, p₁, p₂, x₀, y₀, U', V', rfl, hp,
          by simp [hU], by simp [hV], hne⟩
      · obtain ⟨U, V, rfl, p₁, p₂, x₀, y₀, U', V', hp, hU, hV, hne⟩ := ih
        exact ⟨.inl b :: U, y :: V, by simp [List.append_assoc],
          b, y, p₁, p₂, x₀, y₀, U', V', hp, by simp [hU], by simp [hV], hne⟩
      · obtain ⟨U, V, rfl, p₁, p₂, x₀, y₀, U', V', hp, hU, hV, hne⟩ := ih
        exact ⟨x :: U, y :: V, by simp [List.append_assoc],
          x :: p₁, y :: p₂, x₀, y₀, U', V', by simp [hp], by simp [hU], by simp [hV], hne⟩
      · obtain ⟨U, V, rfl⟩ := ih
        exact ⟨.inl x :: U, y :: V, by simp [List.append_assoc],
          [], [], x, y, U, V, rfl, rfl, rfl, hne⟩
    · rcases hWin with ⟨⟨a, y⟩, rfl, rfl, rfl, rfl⟩ |
        ⟨⟨⟨a₀, q₀, b₀⟩, ⟨v₀, v₁, v₂⟩⟩, hfilt, rfl, rfl, rfl, rfl⟩
      · obtain ⟨U, V, rfl, p₁, p₂, a₀, b₀, q₀, v₀, v₁, v₂, y₀, y₁, y₂, U', V',
          hp, hU, hV, htt, hne⟩ := ih
        exact ⟨.inl a :: U, y :: V, by simp [List.append_assoc],
          .inl a :: p₁, y :: p₂, a₀, b₀, q₀, v₀, v₁, v₂, y₀, y₁, y₂, U', V',
          by simp [hp], by simp [hU], by simp [hV], htt, hne⟩
      · obtain ⟨U', V', rfl⟩ := ih
        cases htt : tripleTable M odd a₀ q₀ b₀ with
        | none => simp [htt] at hfilt
        | some yt =>
          rcases yt with ⟨y₀, y₁, y₂⟩
          simp only [htt] at hfilt
          refine ⟨[.inl a₀, .inr q₀, .inl b₀] ++ U', [v₀, v₁, v₂] ++ V', ?_,
            [], [], a₀, b₀, q₀, v₀, v₁, v₂, y₀, y₁, y₂, U', V', rfl, rfl, rfl, htt, hfilt⟩
          simp [List.append_assoc]
    · rcases hAny with ⟨x, rfl, rfl, rfl, rfl⟩ | ⟨y, rfl, rfl, rfl, rfl⟩
      · obtain ⟨U, V, rfl⟩ := ih
        exact ⟨x :: U, V, by simp [List.append_assoc]⟩
      · obtain ⟨U, V, rfl⟩ := ih
        exact ⟨U, y :: V, by simp [List.append_assoc]⟩

/-- Unique state-position lemma (option-indexed): in
`P.map Sum.inl ++ [Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl`, any `.inr q'` at index `k`
forces `k = P.length + 1` and `q' = q`. -/
theorem cfg_unique_state_idx {mΓ mQ : ℕ} (P S : List (Fin (mΓ + 1)))
    (a b : Fin (mΓ + 1)) (q q' : Fin (mQ + 1)) (k : ℕ)
    (hget : (P.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) ++
      [Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl)[k]? = some (.inr q')) :
    k = P.length + 1 ∧ q' = q := by
  let U : List (CfgSym mΓ mQ) := P.map Sum.inl ++ [Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl
  change U[k]? = some (.inr q') at hget
  by_cases h1 : k < P.length
  · rw [show U = P.map Sum.inl ++ ([Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl) by simp [U],
      List.getElem?_append_left (by simp [h1]), List.getElem?_map, List.getElem?_eq_getElem h1] at hget
    cases hget
  · by_cases h2 : k < P.length + 3
    · rw [show U = P.map Sum.inl ++ ([Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl) by simp [U],
        List.getElem?_append_right (by simp; omega), List.length_map] at hget
      have hsub : k - P.length = 0 ∨ k - P.length = 1 ∨ k - P.length = 2 := by omega
      rcases hsub with hs | hs | hs <;> rw [hs] at hget <;> simp at hget
      exact ⟨by omega, hget.symm⟩
    · rw [show U = (P.map Sum.inl ++ [Sum.inl a, Sum.inr q, Sum.inl b]) ++ S.map Sum.inl from rfl,
        List.getElem?_append_right (by simp; omega), List.getElem?_map] at hget
      cases hS : S[k - (P.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) ++
          [Sum.inl a, Sum.inr q, Sum.inl b]).length]? with
      | none => rw [hS] at hget; cases hget
      | some s => rw [hS] at hget; cases hget

/-- Soundness of `badPairLinCFG M odd`: a valid oriented transition pair `(U, W)` is never
generated by `badPairLinCFG M odd`. -/
theorem badPairLinCFG_sound {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (odd : Bool)
    (P S : List (Fin (mΓ + 1))) (a b : Fin (mΓ + 1)) (q : Fin (mQ + 1))
    (y₀ y₁ y₂ : CfgSym mΓ mQ) (htt : tripleTable M odd a q b = some (y₀, y₁, y₂)) :
    let U : List (CfgSym mΓ mQ) := P.map Sum.inl ++ [Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl
    let W : List (CfgSym mΓ mQ) := P.map Sum.inl ++ [y₀, y₁, y₂] ++ S.map Sum.inl
    ¬ (badPairLinCFG M odd).Reaches .start
        (U.map .sym ++ [sepOf (!odd)] ++ ([Sum.inl 0] ++ W.reverse ++ [Sum.inl 0]).map HistSym.sym) := by
  intro U W hreach
  obtain ⟨U₀, V₀, heq, hcases⟩ := badPairLinCFG_inv M odd hreach
  have hsep : ∀ s : CfgSym mΓ mQ, sepOf (!odd) ≠ .sym s := by
    intro s; cases odd <;> intro h <;> cases h
  have hsplit := sym_list_sep_unique hsep hsep (by simpa [List.append_assoc] using heq)
  have hUeq : U = U₀ := hsplit.1
  have hVeq : W = V₀ := by
    have hinj : Function.Injective (@HistSym.sym mΓ mQ) := fun _ _ h => HistSym.sym.inj h
    have h1 : ([Sum.inl 0] ++ W.reverse ++ [Sum.inl 0]).map HistSym.sym =
        ([Sum.inl 0] ++ V₀.reverse ++ [Sum.inl 0]).map HistSym.sym := by
      simpa [List.append_assoc] using hsplit.2.2
    have h2 : ([Sum.inl 0] ++ W.reverse ++ [Sum.inl 0] : List (CfgSym mΓ mQ)) =
        [Sum.inl 0] ++ V₀.reverse ++ [Sum.inl 0] := (List.map_injective_iff.mpr hinj) h1
    simp only [List.cons_append, List.cons.injEq, true_and] at h2
    exact List.reverse_injective (List.append_inj_left' h2 rfl)
  subst hUeq; subst hVeq
  have hUW_pre : ∀ k, k < P.length → U[k]? = W[k]? := fun k hk => by
    have hU' : U[k]? = (P.map Sum.inl)[k]? := by
      rw [show U = P.map Sum.inl ++ ([Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl) by simp [U],
        List.getElem?_append_left (by simp [hk])]
    have hW' : W[k]? = (P.map Sum.inl)[k]? := by
      rw [show W = P.map Sum.inl ++ ([y₀, y₁, y₂] ++ S.map Sum.inl) by simp [W],
        List.getElem?_append_left (by simp [hk])]
    exact hU'.trans hW'.symm
  have hUW_suf : ∀ k, P.length + 3 ≤ k → U[k]? = W[k]? := fun k hk => by
    have hU' : U[k]? = (S.map Sum.inl)[k - (P.length + 3)]? := by
      rw [show U = (P.map Sum.inl ++ [Sum.inl a, Sum.inr q, Sum.inl b]) ++ S.map Sum.inl from rfl,
        List.getElem?_append_right (by simp; omega)]; simp
    have hW' : W[k]? = (S.map Sum.inl)[k - (P.length + 3)]? := by
      rw [show W = (P.map Sum.inl ++ [y₀, y₁, y₂]) ++ S.map Sum.inl from rfl,
        List.getElem?_append_right (by simp; omega)]; simp
    exact hU'.trans hW'.symm
  have hU_win : ∀ j < 3, U[P.length + j]? = ([Sum.inl a, Sum.inr q, Sum.inl b] : List (CfgSym mΓ mQ))[j]? := by
    intro j hj
    rw [show U = P.map Sum.inl ++ ([Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl) by simp [U],
      List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hj])]
  have hW_win : ∀ j < 3, W[P.length + j]? = ([y₀, y₁, y₂] : List (CfgSym mΓ mQ))[j]? := by
    intro j hj
    rw [show W = P.map Sum.inl ++ ([y₀, y₁, y₂] ++ S.map Sum.inl) by simp [W],
      List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hj])]
  rcases hcases with hlen | hpre | hpost | hwin
  · exact hlen (by simp [U, W])
  · obtain ⟨p₁, p₂, x, a', y, U', V', hp, hU, ⟨q', hq'⟩, hW, hne⟩ := hpre
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hq'
    have hgetQ : U[p₁.length + 2 + idx]? = some (.inr q') := by
      rw [hU, List.getElem?_append_right (by simp)]
      simp [List.getElem?_eq_getElem hidx_lt, hidx_eq]
    have hpP : p₁.length < P.length := by
      have := (cfg_unique_state_idx P S a b q q' (p₁.length + 2 + idx) hgetQ).1; omega
    have hUp : U[p₁.length]? = some (.inl x) := by
      rw [hU, List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
    have hWy : W[p₁.length]? = some y := by
      rw [hW, hp, List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
    exact hne (Option.some.inj (hWy.symm.trans ((hUW_pre p₁.length hpP).symm.trans hUp)))
  · obtain ⟨r₁, r₂, q₀, vq, b₀, vb, p₁, p₂, x, y, U', V', hr, hp, hU, hW, hne⟩ := hpost
    have hgetQ : U[r₁.length]? = some (.inr q₀) := by
      rw [hU, List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (le_refl _)]; simp
    have hrP : r₁.length = P.length + 1 := (cfg_unique_state_idx P S a b q q₀ r₁.length hgetQ).1
    have hlen1 : (r₁ ++ [Sum.inr q₀, Sum.inl b₀] ++ p₁).length = r₁.length + 2 + p₁.length := by simp; omega
    have hUk : U[r₁.length + 2 + p₁.length]? = some (.inl x) := by
      rw [hU, show r₁ ++ [Sum.inr q₀, Sum.inl b₀] ++ p₁ ++ [Sum.inl x] ++ U' =
          (r₁ ++ [Sum.inr q₀, Sum.inl b₀] ++ p₁) ++ ([Sum.inl x] ++ U') by simp [List.append_assoc],
        List.getElem?_append_right (le_of_eq hlen1), hlen1, Nat.sub_self]; rfl
    have hlen2 : (r₂ ++ [vq, vb] ++ p₂).length = r₂.length + 2 + p₂.length := by simp; omega
    have hWy : W[r₁.length + 2 + p₁.length]? = some y := by
      rw [hW, hr, hp, show r₂ ++ [vq, vb] ++ p₂ ++ [y] ++ V' =
          (r₂ ++ [vq, vb] ++ p₂) ++ ([y] ++ V') by simp [List.append_assoc],
        List.getElem?_append_right (le_of_eq hlen2), hlen2, Nat.sub_self]; rfl
    exact hne (Option.some.inj (hWy.symm.trans ((hUW_suf _ (by omega)).symm.trans hUk)))
  · obtain ⟨p₁, p₂, a₀, b₀, q₀, v₀, v₁, v₂, y₀', y₁', y₂', U', V', hp, hU, hW, htt', hne⟩ := hwin
    have hgetQ : U[p₁.length + 1]? = some (.inr q₀) := by
      rw [hU, List.append_assoc, List.getElem?_append_right (by omega)]; simp
    have hqeq := cfg_unique_state_idx P S a b q q₀ (p₁.length + 1) hgetQ
    have hpP : p₁.length = P.length := by omega
    have hqq : q₀ = q := hqeq.2
    have hU0 : U[P.length]? = some (.inl a₀) := by
      rw [hU, ← hpP, List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
    have hU2 : U[P.length + 2]? = some (.inl b₀) := by
      rw [hU, ← hpP, List.append_assoc, List.getElem?_append_right (by omega)]; simp
    have ha_eq : a₀ = a := Sum.inl.inj (Option.some.inj (hU0.symm.trans (by simpa using hU_win 0 (by omega))))
    have hb_eq : b₀ = b := Sum.inl.inj (Option.some.inj (hU2.symm.trans (by simpa using hU_win 2 (by omega))))
    subst ha_eq; subst hb_eq; subst hqq
    rw [htt] at htt'; simp only [Option.some.injEq, Prod.mk.injEq] at htt'
    obtain ⟨rfl, rfl, rfl⟩ := htt'
    have hW0 : W[P.length]? = some v₀ := by
      rw [hW, ← hpP, hp, List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
    have hW1 : W[P.length + 1]? = some v₁ := by
      rw [hW, ← hpP, hp, List.append_assoc, List.getElem?_append_right (by omega)]; simp
    have hW2 : W[P.length + 2]? = some v₂ := by
      rw [hW, ← hpP, hp, List.append_assoc, List.getElem?_append_right (by omega)]; simp
    have hv0 : v₀ = y₀ := Option.some.inj (hW0.symm.trans (by simpa using hW_win 0 (by omega)))
    have hv1 : v₁ = y₁ := Option.some.inj (hW1.symm.trans (by simpa using hW_win 1 (by omega)))
    have hv2 : v₂ = y₂ := Option.some.inj (hW2.symm.trans (by simpa using hW_win 2 (by omega)))
    exact hne (by simp [hv0, hv1, hv2])

/-- Completeness of `badPairLinCFG M odd`: whenever `V ≠ W`, the delimited pair `(U, V)` is
generated by `badPairLinCFG M odd`. -/
theorem badPairLinCFG_complete {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (odd : Bool)
    (P S : List (Fin (mΓ + 1))) (a b : Fin (mΓ + 1)) (q : Fin (mQ + 1))
    (y₀ y₁ y₂ : CfgSym mΓ mQ) (htt : tripleTable M odd a q b = some (y₀, y₁, y₂))
    (V : List (CfgSym mΓ mQ)) :
    let U : List (CfgSym mΓ mQ) := P.map Sum.inl ++ [Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl
    let W : List (CfgSym mΓ mQ) := P.map Sum.inl ++ [y₀, y₁, y₂] ++ S.map Sum.inl
    V ≠ W →
    (badPairLinCFG M odd).Reaches .start
      (U.map .sym ++ [sepOf (!odd)] ++ ([Sum.inl 0] ++ V.reverse ++ [Sum.inl 0]).map HistSym.sym) := by
  intro U W hVW
  let G := badPairLinCFG M odd
  have hstep : ∀ {A B l r m}, (A, l, B, r) ∈ G.stepRules → G.Reaches B m →
      G.Reaches A (l ++ m ++ r) := fun h1 h2 => LinearCFG.Reaches.step h1 h2
  have hmemS : ∀ B, B = .lenEq ∨ B = .preWait ∨ B = .postSeekQ ∨ B = .winWait →
      (BadPairNT.start, [], B, [HistSym.sym (.inl 0)]) ∈ G.stepRules := by
    intro B hB
    simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    left; left; left; left; left; left; rcases hB with rfl | rfl | rfl | rfl <;> tauto
  have hmemTerm : ∀ B, B = .lenLeft ∨ B = .lenRight ∨ B = .anyMid →
      (B, [sepOf (!odd), HistSym.sym (.inl 0)]) ∈ G.termRules := by
    intro B hB
    simp only [G, badPairLinCFG, Finset.mem_insert, Finset.mem_singleton]
    rcases hB with rfl | rfl | rfl <;> tauto
  have hmemAnyL : ∀ x : CfgSym mΓ mQ, (BadPairNT.anyMid, [.sym x], .anyMid, []) ∈ G.stepRules := fun x => by
    simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    right; left; exact ⟨x, rfl⟩
  have hmemAnyR : ∀ y : CfgSym mΓ mQ, (BadPairNT.anyMid, [], .anyMid, [.sym y]) ∈ G.stepRules := fun y => by
    simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    right; right; exact ⟨y, rfl⟩
  have hany : ∀ (u v : List (CfgSym mΓ mQ)),
      G.Reaches .anyMid (u.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ v.reverse.map .sym) := by
    intro u; induction u with
    | nil =>
      intro v; induction v with
      | nil => exact LinearCFG.Reaches.term (hmemTerm .anyMid (Or.inr (Or.inr rfl)))
      | cons y v ihv => simpa [List.append_assoc] using hstep (hmemAnyR y) ihv
    | cons x u ihu => intro v; simpa [List.append_assoc] using hstep (hmemAnyL x) (ihu v)
  have hstart : ∀ {B : BadPairNT} {u v : List (CfgSym mΓ mQ)},
      (B = .lenEq ∨ B = .preWait ∨ B = .postSeekQ ∨ B = .winWait) →
      G.Reaches B (u.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ v.reverse.map .sym) →
      G.Reaches .start (u.map .sym ++ [sepOf (!odd)] ++ ([Sum.inl 0] ++ v.reverse ++ [Sum.inl 0]).map HistSym.sym) := by
    intro B u v hB hR; simpa [List.append_assoc] using hstep (hmemS B hB) hR
  have hpairLoop : ∀ (B : BadPairNT) (p₁ p₂ u v : List (CfgSym mΓ mQ)), p₁.length = p₂.length →
      (∀ c₁ ∈ p₁, ∀ c₂ ∈ p₂, (B, [.sym c₁], B, [.sym c₂]) ∈ G.stepRules) →
      G.Reaches B (u.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ v.reverse.map .sym) →
      G.Reaches B ((p₁ ++ u).map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ (p₂ ++ v).reverse.map .sym) := by
    intro B p₁; induction p₁ with
    | nil =>
      intro p₂ u v hp _ hR
      have hp2 : p₂ = [] := List.eq_nil_of_length_eq_zero hp.symm; subst hp2; simpa using hR
    | cons c₁ p₁ ih =>
      intro p₂ u v hp hall hR; cases p₂ with
      | nil => simp at hp
      | cons c₂ p₂ =>
        have hr := hall c₁ List.mem_cons_self c₂ List.mem_cons_self
        have hall' : ∀ x ∈ p₁, ∀ y ∈ p₂, (B, [.sym x], B, [.sym y]) ∈ G.stepRules :=
          fun x hx y hy => hall x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
        simpa [List.append_assoc] using hstep hr (ih p₂ u v (by simpa using hp) hall' hR)
  by_cases hlen : U.length ≠ V.length
  · have hlenL : ∀ u : List (CfgSym mΓ mQ), G.Reaches .lenLeft (u.map .sym ++ [sepOf (!odd), .sym (.inl 0)]) := by
      intro u; induction u with
      | nil => exact LinearCFG.Reaches.term (hmemTerm .lenLeft (Or.inl rfl))
      | cons x u ih =>
        have hr : (BadPairNT.lenLeft, [.sym x], .lenLeft, []) ∈ G.stepRules := by
          simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; right; left; exact ⟨x, rfl⟩
        simpa [List.append_assoc] using hstep hr ih
    have hlenR : ∀ v : List (CfgSym mΓ mQ),
        G.Reaches .lenRight ([sepOf (!odd), .sym (.inl 0)] ++ v.reverse.map .sym) := by
      intro v; induction v with
      | nil => exact LinearCFG.Reaches.term (hmemTerm .lenRight (Or.inr (Or.inl rfl)))
      | cons y v ih =>
        have hr : (BadPairNT.lenRight, [], .lenRight, [.sym y]) ∈ G.stepRules := by
          simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; right; right; exact ⟨y, rfl⟩
        simpa [List.append_assoc] using hstep hr ih
    have hlenEq : ∀ (u v : List (CfgSym mΓ mQ)), u.length ≠ v.length →
        G.Reaches .lenEq (u.map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ v.reverse.map .sym) := by
      intro u; induction u with
      | nil => intro v hne; cases v with
        | nil => exact absurd rfl hne
        | cons y v' =>
          have hr : (BadPairNT.lenEq, [], .lenRight, [.sym y]) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; left; left; left; left; right; right; exact ⟨y, rfl⟩
          simpa [List.append_assoc] using hstep hr (hlenR v')
      | cons x u' ih => intro v hne; cases v with
        | nil =>
          have hr : (BadPairNT.lenEq, [.sym x], .lenLeft, []) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; left; left; left; left; right; left; right; exact ⟨x, rfl⟩
          simpa [List.append_assoc] using hstep hr (hlenL u')
        | cons y v' =>
          have hr : (BadPairNT.lenEq, [.sym x], .lenEq, [.sym y]) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, true_and]
            left; left; left; left; left; right; left; left; exact ⟨(x, y), rfl⟩
          simpa [List.append_assoc] using hstep hr (ih v' (by simpa using hne))
    exact hstart (Or.inl rfl) (hlenEq U V hlen)
  · have hUV : V.length = W.length := by
      have h1 : U.length = V.length := not_ne_iff.mp hlen
      have h2 : U.length = W.length := by simp [U, W]
      omega
    have hex : ∃ i : ℕ, ∃ hi : i < W.length, V[i]'(hUV.symm ▸ hi) ≠ W[i] := by
      by_contra hall; apply hVW; apply List.ext_getElem hUV; intro i _ h2
      by_contra hne; exact hall ⟨i, h2, hne⟩
    obtain ⟨i, hiW, hViW⟩ := hex
    have hiV : i < V.length := hUV.symm ▸ hiW
    by_cases h1 : i < P.length
    · have hseek : ∀ (t : List (Fin (mΓ + 1))) (u v : List (CfgSym mΓ mQ)),
          G.Reaches .preSeekQ
            ((t.map Sum.inl ++ [Sum.inr q] ++ u).map .sym ++ [sepOf (!odd), .sym (.inl 0)] ++ v.reverse.map .sym) := by
        intro t; induction t with
        | nil =>
          intro u v
          have hr : (BadPairNT.preSeekQ, [.sym (.inr q)], .anyMid, []) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; left; left; right; right; exact ⟨q, rfl⟩
          simpa [List.append_assoc] using hstep hr (hany u v)
        | cons d t ih =>
          intro u v
          have hr : (BadPairNT.preSeekQ, [.sym (.inl d)], .preSeekQ, []) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; left; left; right; left; right; exact ⟨d, rfl⟩
          simpa [List.append_assoc] using hstep hr (ih u v)
      let p₁ : List (CfgSym mΓ mQ) := (P.take i).map Sum.inl
      let p₂ : List (CfgSym mΓ mQ) := V.take i
      have hp : p₁.length = p₂.length := by simp [p₁, p₂, Nat.le_of_lt h1, Nat.le_of_lt hiV]
      have hPsplit : P = P.take i ++ [P[i]] ++ P.drop (i + 1) := by
        have h0 := (List.take_append_drop i P).symm
        rw [List.drop_eq_getElem_cons h1] at h0; rw [List.append_assoc]; exact h0
      have hVsplit : V = p₂ ++ [V[i]] ++ V.drop (i + 1) := by
        have h0 := (List.take_append_drop i V).symm
        rw [List.drop_eq_getElem_cons hiV] at h0; rw [List.append_assoc]; exact h0
      have hWget : W[i] = .inl P[i] := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hiW,
          show W = P.map Sum.inl ++ ([y₀, y₁, y₂] ++ S.map Sum.inl) by simp [W],
          List.getElem?_append_left (by simp [h1]), List.getElem?_map, List.getElem?_eq_getElem h1]; rfl
      have hne : V[i] ≠ .inl P[i] := hWget ▸ hViW
      have hrest : ∃ (a' : Fin (mΓ + 1)) (t : List (Fin (mΓ + 1))),
          (P.drop (i + 1)).map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) ++ [.inl a, .inr q, .inl b] ++ S.map Sum.inl =
            .inl a' :: (t.map Sum.inl ++ [.inr q] ++ (.inl b :: S.map Sum.inl)) := by
        cases hdp : P.drop (i + 1) with
        | nil => exact ⟨a, [], by simp⟩
        | cons d t' => exact ⟨d, t' ++ [a], by simp [List.map_append, List.append_assoc]⟩
      obtain ⟨a', t, hrest_eq⟩ := hrest
      have hneed : G.Reaches .preNeedTape
          ((.inl a' :: (t.map Sum.inl ++ [.inr q] ++ (.inl b :: S.map Sum.inl))).map .sym ++
            [sepOf (!odd), .sym (.inl 0)] ++ (V.drop (i + 1)).reverse.map .sym) := by
        have hr : (BadPairNT.preNeedTape, [.sym (.inl a')], .preSeekQ, []) ∈ G.stepRules := by
          simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; right; left; left; right; exact ⟨a', rfl⟩
        simpa [List.append_assoc] using hstep hr (hseek t (.inl b :: S.map Sum.inl) (V.drop (i + 1)))
      have hmis : G.Reaches .preWait
          ((.inl P[i] :: (.inl a' :: (t.map Sum.inl ++ [.inr q] ++ (.inl b :: S.map Sum.inl)))).map .sym ++
            [sepOf (!odd), .sym (.inl 0)] ++ (V[i] :: V.drop (i + 1)).reverse.map .sym) := by
        have hr : (BadPairNT.preWait, [.sym (.inl P[i])], .preNeedTape, [.sym V[i]]) ∈ G.stepRules := by
          simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_product, Finset.mem_univ, true_and]
          left; left; left; right; left; left; left; right; exact ⟨(P[i], V[i]), hne, rfl⟩
        have h1 := hstep hr hneed
        simp only [List.map_cons, List.reverse_cons, List.map_append,
          List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
        exact h1
      have hU_eq : U = p₁ ++ (.inl P[i] :: (.inl a' :: (t.map Sum.inl ++ [.inr q] ++ (.inl b :: S.map Sum.inl)))) := by
        have hPmap : P.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) =
            p₁ ++ [Sum.inl P[i]] ++ (P.drop (i + 1)).map Sum.inl := by
          conv_lhs => rw [hPsplit]
          simp only [p₁, List.map_append, List.map_cons, List.map_nil]
        have hU0 : U = p₁ ++ [.inl P[i]] ++
            ((P.drop (i + 1)).map Sum.inl ++ [.inl a, .inr q, .inl b] ++ S.map Sum.inl) := by
          dsimp [U]; rw [hPmap]; simp [List.append_assoc]
        rw [hU0, hrest_eq]; simp [List.append_assoc]
      have hV_eq : V = p₂ ++ (V[i] :: V.drop (i + 1)) := by simpa [List.append_assoc] using hVsplit
      refine hstart (Or.inr (Or.inl rfl)) ?_
      rw [hU_eq, hV_eq]
      refine hpairLoop .preWait p₁ p₂ _ _ hp (fun c₁ _ c₂ _ => ?_) hmis
      simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and]
      left; left; left; right; left; left; left; left; exact ⟨(c₁, c₂), rfl⟩
    · by_cases h2 : i < P.length + 3
      · have hVlen : P.length + 3 ≤ V.length := by simp [W] at hUV; omega
        let p₂ := V.take P.length
        let v₀ := V[P.length]'(by omega); let v₁ := V[P.length + 1]'(by omega)
        let v₂ := V[P.length + 2]'(by omega); let V₂ := V.drop (P.length + 3)
        have hVeq : V = p₂ ++ ([v₀, v₁, v₂] ++ V₂) := by
          have h0 := (List.take_append_drop P.length V).symm
          rw [List.drop_eq_getElem_cons (show P.length < V.length by omega),
            List.drop_eq_getElem_cons (show P.length + 1 < V.length by omega),
            List.drop_eq_getElem_cons (show P.length + 2 < V.length by omega)] at h0
          exact h0
        have hWwin : ∀ j < 3, W[P.length + j]? = ([y₀, y₁, y₂] : List (CfgSym mΓ mQ))[j]? := by
          intro j hj
          rw [show W = P.map Sum.inl ++ ([y₀, y₁, y₂] ++ S.map Sum.inl) by simp [W],
            List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp [hj])]
        have htrip_ne : (v₀, v₁, v₂) ≠ (y₀, y₁, y₂) := by
          intro heq; simp only [Prod.mk.injEq] at heq
          have hcase : i = P.length ∨ i = P.length + 1 ∨ i = P.length + 2 := by omega
          rcases hcase with rfl | rfl | rfl
          · have hW0 : W[P.length] = y₀ := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hiW]; simpa using hWwin 0 (by omega))
            exact hViW (by rw [hW0]; exact heq.1)
          · have hW1 : W[P.length + 1] = y₁ := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hiW]; simpa using hWwin 1 (by omega))
            exact hViW (by rw [hW1]; exact heq.2.1)
          · have hW2 : W[P.length + 2] = y₂ := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hiW]; simpa using hWwin 2 (by omega))
            exact hViW (by rw [hW2]; exact heq.2.2)
        have hmis : G.Reaches .winWait
            (([Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl).map HistSym.sym ++
              [sepOf (!odd), .sym (.inl 0)] ++ ([v₀, v₁, v₂] ++ V₂).reverse.map .sym) := by
          have hr : (BadPairNT.winWait, [.sym (.inl a), .sym (.inr q), .sym (.inl b)],
              .anyMid, [.sym v₂, .sym v₁, .sym v₀]) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_product, Finset.mem_univ, true_and]
            left; right; right; exact ⟨((a, q, b), (v₀, v₁, v₂)), by simp [htt, htrip_ne], rfl⟩
          simpa [List.append_assoc] using hstep hr (hany (S.map Sum.inl) V₂)
        refine hstart (Or.inr (Or.inr (Or.inr rfl))) ?_
        rw [show U = P.map Sum.inl ++ ([Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl) by
              simp [U, List.append_assoc], hVeq]
        refine hpairLoop .winWait (P.map Sum.inl) p₂ _ _ (by simp [p₂]; omega) (fun c₁ hc₁ c₂ _ => ?_) hmis
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc₁
        simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and]
        left; right; left; exact ⟨(d, c₂), rfl⟩
      · let j := i - (P.length + 3)
        have hj : j < S.length := by simp [W] at hiW; omega
        have hi_eq : P.length + 3 + j = i := by omega
        have hSsplit : S = S.take j ++ [S[j]] ++ S.drop (j + 1) := by
          have h0 := (List.take_append_drop j S).symm
          rw [List.drop_eq_getElem_cons hj] at h0; rw [List.append_assoc]; exact h0
        have hWget : W[i] = .inl S[j] := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hiW,
            show W = (P.map Sum.inl ++ [y₀, y₁, y₂]) ++ S.map Sum.inl from rfl,
            List.getElem?_append_right (by simp; omega), List.getElem?_map]
          have hsub : i - (P.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) ++ [y₀, y₁, y₂]).length = j := by
            simp [j]
          rw [hsub, List.getElem?_eq_getElem hj]; rfl
        have hne : V[i] ≠ .inl S[j] := hWget ▸ hViW
        let r₂ := V.take (P.length + 1); let vq := V[P.length + 1]'(by omega)
        let vb := V[P.length + 2]'(by omega); let p₂ := (V.drop (P.length + 3)).take j
        let Vrest := V.drop (i + 1)
        have hVeq : V = r₂ ++ (vq :: vb :: (p₂ ++ (V[i] :: Vrest))) := by
          have h0 := (List.take_append_drop (P.length + 1) V).symm
          have h03 := (List.take_append_drop j (V.drop (P.length + 3))).symm
          have h04 : (V.drop (P.length + 3)).drop j = V[i] :: Vrest := by
            rw [List.drop_drop, hi_eq, List.drop_eq_getElem_cons hiV]
          rw [List.drop_eq_getElem_cons (show P.length + 1 < V.length by omega),
            List.drop_eq_getElem_cons (show P.length + 2 < V.length by omega)] at h0
          rw [h04] at h03; rw [h03] at h0; simpa [r₂, vq, vb, p₂, Vrest, List.append_assoc] using h0
        have hmis : G.Reaches .postReady
            ((.inl S[j] :: (S.drop (j + 1)).map Sum.inl).map .sym ++
              [sepOf (!odd), .sym (.inl 0)] ++ (V[i] :: Vrest).reverse.map .sym) := by
          have hr : (BadPairNT.postReady, [.sym (.inl S[j])], .anyMid, [.sym V[i]]) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_product, Finset.mem_univ, true_and]
            left; left; right; right; exact ⟨(S[j], V[i]), hne, rfl⟩
          simpa [List.append_assoc] using hstep hr (hany ((S.drop (j + 1)).map Sum.inl) Vrest)
        have hready := hpairLoop .postReady ((S.take j).map Sum.inl) p₂ _ _ (by simp [p₂]; omega)
          (fun c₁ _ c₂ _ => by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, true_and]
            left; left; right; left; right; exact ⟨(c₁, c₂), rfl⟩) hmis
        have hskip : G.Reaches .postSkipB
            ((.inl b :: ((S.take j).map Sum.inl ++ (.inl S[j] :: (S.drop (j + 1)).map Sum.inl))).map .sym ++
              [sepOf (!odd), .sym (.inl 0)] ++ (vb :: (p₂ ++ (V[i] :: Vrest))).reverse.map .sym) := by
          have hr : (BadPairNT.postSkipB, [.sym (.inl b)], .postReady, [.sym vb]) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, true_and]
            left; left; right; left; left; right; exact ⟨(b, vb), rfl⟩
          simpa [List.append_assoc] using hstep hr hready
        have hqstep : G.Reaches .postSeekQ
            ((.inr q :: .inl b :: ((S.take j).map Sum.inl ++ (.inl S[j] :: (S.drop (j + 1)).map Sum.inl))).map .sym ++
              [sepOf (!odd), .sym (.inl 0)] ++ (vq :: vb :: (p₂ ++ (V[i] :: Vrest))).reverse.map .sym) := by
          have hr : (BadPairNT.postSeekQ, [.sym (.inr q)], .postSkipB, [.sym vq]) ∈ G.stepRules := by
            simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, true_and]
            left; left; right; left; left; left; right; exact ⟨(q, vq), rfl⟩
          simpa [List.append_assoc] using hstep hr hskip
        have hU_eq : U = (P ++ [a]).map Sum.inl ++
            (.inr q :: .inl b :: ((S.take j).map Sum.inl ++ (.inl S[j] :: (S.drop (j + 1)).map Sum.inl))) := by
          have hSmap : S.map (@Sum.inl (Fin (mΓ + 1)) (Fin (mQ + 1))) =
              (S.take j).map Sum.inl ++ [Sum.inl S[j]] ++ (S.drop (j + 1)).map Sum.inl := by
            conv_lhs => rw [hSsplit]
            simp only [List.map_append, List.map_cons, List.map_nil]
          dsimp [U]; rw [hSmap]; simp [List.map_append, List.append_assoc]
        refine hstart (Or.inr (Or.inr (Or.inl rfl))) ?_
        rw [hU_eq, hVeq]
        refine hpairLoop .postSeekQ ((P ++ [a]).map Sum.inl) r₂ _ _ (by simp [r₂]; omega)
          (fun c₁ hc₁ c₂ _ => ?_) hqstep
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc₁
        simp only [G, badPairLinCFG, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and]
        left; left; right; left; left; left; left; exact ⟨(d, c₂), rfl⟩

/-- Concrete context-free grammar for the complement of valid halting computation histories of
`M` on input `x`. -/
noncomputable def nonValCompCFG {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) :
    ContextFreeGrammar (HistSym mΓ mQ) :=
  cfgUnion
    (cfgUnion
      (dfaToCFG (dfaCompl (startPrefixDFA ([.sep0] ++ (initCfg x).map .sym ++ [.sep1]))))
      (dfaToCFG (dfaCompl (histStructDFA M))))
    (cfgUnion
      (wrapSubstringCFG .sep0 .sep0 (badPairLinCFG M false).toCFG)
      (wrapSubstringCFG .sep1 .sep1 (badPairLinCFG M true).toCFG))

/-- Exact characterization of words excluded from `(nonValCompCFG M x).language`: a word `w` lies
outside `(nonValCompCFG M x).language` iff `M` halts on `x` at some step `t` and
`w = validHistOf M x t`. -/
theorem not_mem_nonValCompCFG_iff {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1)))
    (w : List (HistSym mΓ mQ)) :
    w ∉ (nonValCompCFG M x).language ↔ ∃ t : ℕ, haltsAt M x t ∧ w = validHistOf M x t := by
  have hmem : w ∈ (nonValCompCFG M x).language ↔
      ¬ ([HistSym.sep0] ++ (initCfg x).map HistSym.sym ++ [HistSym.sep1]).IsPrefix w ∨
      w ∉ (histStructDFA M).accepts ∨
      (∃ p m q, w = p ++ [.sep0] ++ m ++ [.sep0] ++ q ∧ (badPairLinCFG M false).Reaches .start m) ∨
      (∃ p m q, w = p ++ [.sep1] ++ m ++ [.sep1] ++ q ∧ (badPairLinCFG M true).Reaches .start m) := by
    have hi0 : (badPairLinCFG M false).initial = .start := rfl
    have hi1 : (badPairLinCFG M true).initial = .start := rfl
    simp only [nonValCompCFG, cfgUnion_language, Language.mem_add, dfaToCFG_language,
      dfaCompl_accepts, startPrefixDFA_accepts, wrapSubstringCFG_language, LinearCFG.toCFG_language,
      hi0, hi1, or_assoc]
  rw [hmem]
  have horient_decomp : ∀ (odd : Bool) (u : List (CfgSym mΓ mQ))
      (L R : List (Fin (mΓ + 1))) (d c : Fin (mΓ + 1)) (q : Fin (mQ + 1))
      (t₀ t₁ t₂ : CfgSym mΓ mQ),
      u = L.map Sum.inl ++ [.inl d, .inr q, .inl c] ++ R.map Sum.inl →
      stepTriple M d q c = some (t₀, t₁, t₂) →
      ∃ (P S : List (Fin (mΓ + 1))) (a b : Fin (mΓ + 1)) (y₀ y₁ y₂ : CfgSym mΓ mQ),
        tripleTable M odd a q b = some (y₀, y₁, y₂) ∧
        orientCfg odd u = P.map Sum.inl ++ [.inl a, .inr q, .inl b] ++ S.map Sum.inl ∧
        orientCfg odd (L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl) =
          P.map Sum.inl ++ [y₀, y₁, y₂] ++ S.map Sum.inl := by
    intro odd u L R d c q t₀ t₁ t₂ hu hst
    cases odd with
    | false =>
      exact ⟨L, R, d, c, t₀, t₁, t₂, by simp [tripleTable, hst], by simp [orientCfg, hu],
        by simp [orientCfg]⟩
    | true =>
      exact ⟨R.reverse, L.reverse, c, d, t₂, t₁, t₀, by simp [tripleTable, hst],
        by simp [orientCfg, hu, List.append_assoc], by simp [orientCfg, List.append_assoc]⟩
  constructor
  · intro hnot
    have hpre : ([HistSym.sep0] ++ (initCfg x).map HistSym.sym ++ [HistSym.sep1]).IsPrefix w := by
      by_contra h; exact hnot (Or.inl h)
    have hstruct : w ∈ (histStructDFA M).accepts := by
      by_contra h; exact hnot (Or.inr (Or.inl h))
    have hnoEven : ∀ p m q, w = p ++ [.sep0] ++ m ++ [.sep0] ++ q →
        ¬ (badPairLinCFG M false).Reaches .start m :=
      fun p m q hw hm => hnot (Or.inr (Or.inr (Or.inl ⟨p, m, q, hw, hm⟩)))
    have hnoOdd : ∀ p m q, w = p ++ [.sep1] ++ m ++ [.sep1] ++ q →
        ¬ (badPairLinCFG M true).Reaches .start m :=
      fun p m q hw hm => hnot (Or.inr (Or.inr (Or.inr ⟨p, m, q, hw, hm⟩)))
    obtain ⟨cs, hne, rfl, hall, hnonh, hlast⟩ := (histStructDFA_accepts M w).mp hstruct
    have hstep_ok : ∀ i (hi : i + 1 < cs.length), nextCfg M cs[i] = some cs[i + 1] := by
      intro i hi
      obtain ⟨⟨L, R, d, c, q, hu⟩, _⟩ := hall i (by omega)
      have hsp := (splitCfg_eq_some cs[i] L R d c q).mpr hu
      have hnh := hnonh i hi
      unfold isHaltingCfg at hnh
      rw [hsp] at hnh
      cases hms : M.step q c with
      | none => simp [hms] at hnh
      | some qs =>
        rcases qs with ⟨q', st⟩
        have hst_some : ∃ t₀ t₁ t₂, stepTriple M d q c = some (t₀, t₁, t₂) := by
          cases st with
          | write a => exact ⟨.inl d, .inr q', .inl a, by simp [stepTriple, hms]⟩
          | move dir =>
            cases dir with
            | left => exact ⟨.inr q', .inl d, .inl c, by simp [stepTriple, hms]⟩
            | right => exact ⟨.inl d, .inl c, .inr q', by simp [stepTriple, hms]⟩
        obtain ⟨t₀, t₁, t₂, hst⟩ := hst_some
        have hnext : nextCfg M cs[i] =
            some ([.inl 0] ++ L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl ++ [.inl 0]) := by
          unfold nextCfg; simp only [hsp, hst]
        rw [hnext]; congr 1
        by_contra hne_next
        obtain ⟨vcore, hvcore⟩ := (hall (i + 1) hi).2
        let wcore := L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl
        have hcore_ne : vcore ≠ wcore := by
          intro h; apply hne_next; rw [hvcore, h]; simp [wcore, List.append_assoc]
        have hpair := renderBlocksAux_mem_pair false cs i hi
        simp only [Bool.false_xor] at hpair
        obtain ⟨p, q_tail, hpq⟩ := hpair
        generalize hodd : decide (i % 2 = 1) = odd at hpq
        obtain ⟨P, S, a, b, y₀, y₁, y₂, htt, hU, hW⟩ :=
          horient_decomp odd cs[i] L R d c q t₀ t₁ t₂ hu hst
        have hVW : orientCfg odd vcore ≠ orientCfg odd wcore := by
          cases odd <;> simpa [orientCfg] using hcore_ne
        have hreach := badPairLinCFG_complete M odd P S a b q y₀ y₁ y₂ htt (orientCfg odd vcore)
          (hW ▸ hVW)
        have hvblock : orientCfg (!odd) cs[i + 1] =
            [.inl 0] ++ (orientCfg odd vcore).reverse ++ [.inl 0] := by
          cases odd <;> simp [orientCfg, hvcore]
        have hm_eq : (orientCfg odd cs[i]).map .sym ++ [sepOf (!odd)] ++
            (orientCfg (!odd) cs[i + 1]).map .sym =
            (P.map Sum.inl ++ [Sum.inl a, Sum.inr q, Sum.inl b] ++ S.map Sum.inl).map HistSym.sym ++
              [sepOf (!odd)] ++ ([Sum.inl 0] ++ (orientCfg odd vcore).reverse ++ [Sum.inl 0]).map HistSym.sym := by
          rw [hU, hvblock]
        cases odd with
        | false =>
          rw [← hm_eq] at hreach
          exact hnoEven p _ q_tail (by simpa [renderBlocks, sepOf, List.append_assoc] using hpq) hreach
        | true =>
          rw [← hm_eq] at hreach
          exact hnoOdd p _ q_tail (by simpa [renderBlocks, sepOf, List.append_assoc] using hpq) hreach
    have hcs0 : cs[0]'(List.length_pos_iff_ne_nil.mpr hne) = initCfg x := by
      cases cs with
      | nil => exact absurd rfl hne
      | cons c₀ rest => exact renderBlocks_prefix_eq (initCfg x) c₀ rest hpre
    have hstepN : ∀ i (hi : i < cs.length), stepN M x i = some cs[i] := by
      intro i
      induction i with
      | zero => intro _; simp [stepN, hcs0]
      | succ i ih =>
        intro hi
        simp only [stepN, ih (by omega), Option.bind_some]
        exact hstep_ok i hi
    have hpos : 0 < cs.length := List.length_pos_iff_ne_nil.mpr hne
    let t := cs.length - 1
    have ht_lt : t < cs.length := by omega
    have hhalt : haltsAt M x t := ⟨cs[t], hstepN t ht_lt, hlast hpos⟩
    have hcs_eq : cs = validHistBlocks M x t := by
      apply List.ext_getElem (by rw [validHistBlocks_length]; omega)
      intro i hi1 hi2
      rw [validHistBlocks_getElem M x t i hi2, hstepN i hi1]; rfl
    exact ⟨t, hhalt, by rw [hcs_eq]; rfl⟩
  · rintro ⟨t, hhalt, rfl⟩ hmem_or
    have hstep_all : ∀ k ≤ t, ∃ u, stepN M x k = some u ∧ IsForwardCfg u ∧ HasZeroEnds u := by
      intro k hk
      obtain ⟨ut, hut, _⟩ := hhalt
      have hne_none : stepN M x k ≠ none := fun hnone => by
        have h1 : stepN M x t = none := stepN_none_mono hnone hk
        rw [hut] at h1; cases h1
      cases hk_eq : stepN M x k with
      | none => exact absurd hk_eq hne_none
      | some u =>
        refine ⟨u, rfl, stepN_isForwardCfg M x k u hk_eq, ?_⟩
        cases k with
        | zero =>
          simp only [stepN, Option.some.injEq] at hk_eq; subst hk_eq; exact initCfg_hasZeroEnds x
        | succ k' =>
          simp only [stepN] at hk_eq
          cases hprev : stepN M x k' with
          | none => simp [hprev] at hk_eq
          | some u' =>
            simp only [hprev, Option.bind_some] at hk_eq
            exact nextCfg_hasZeroEnds M hk_eq
    have hblocks_eq : ∀ i (hi : i < (validHistBlocks M x t).length),
        stepN M x i = some (validHistBlocks M x t)[i] := by
      intro i hi
      have hlt : i ≤ t := by rw [validHistBlocks_length] at hi; omega
      obtain ⟨u, hu, _, _⟩ := hstep_all i hlt
      rw [validHistBlocks_getElem M x t i hi, hu]; rfl
    rcases hmem_or with hnp | hns | ⟨p, m, q, hw, hreach⟩ | ⟨p, m, q, hw, hreach⟩
    · have hne : validHistBlocks M x t ≠ [] := by
        intro h; have := congrArg List.length h; rw [validHistBlocks_length] at this; simp at this
      cases hvb : validHistBlocks M x t with
      | nil => exact hne hvb
      | cons c₀ rest =>
        have hc0 : c₀ = initCfg x := by
          have h0 := hblocks_eq 0 (by rw [validHistBlocks_length]; omega)
          simp only [hvb, List.getElem_cons_zero, stepN, Option.some.injEq] at h0
          exact h0.symm
        subst hc0
        exact hnp (by simpa [validHistOf, hvb] using renderBlocks_prefix_head (initCfg x) rest)
    · apply hns
      rw [histStructDFA_accepts]
      refine ⟨validHistBlocks M x t, ?_, rfl, ?_, ?_, ?_⟩
      · intro h; have := congrArg List.length h; rw [validHistBlocks_length] at this; simp at this
      · intro i hi
        have hlt : i ≤ t := by rw [validHistBlocks_length] at hi; omega
        obtain ⟨u, hu, hfwd, hz⟩ := hstep_all i hlt
        rw [hblocks_eq i hi] at hu
        cases hu; exact ⟨hfwd, hz⟩
      · intro i hi
        have hlt : i < t := by rw [validHistBlocks_length] at hi; omega
        cases hhh : isHaltingCfg M (validHistBlocks M x t)[i] with
        | false => rfl
        | true =>
          have hi_halt : haltsAt M x i := ⟨_, hblocks_eq i (by omega), hhh⟩
          have heq := haltsAt_unique hi_halt hhalt
          omega
      · intro hne
        obtain ⟨ut, hut, hth⟩ := hhalt
        have hidx : (validHistBlocks M x t).length - 1 = t := by rw [validHistBlocks_length]; omega
        have hst := hblocks_eq t (by rw [validHistBlocks_length]; omega)
        rw [hut] at hst; cases hst
        simpa [hidx] using hth
    · obtain ⟨U, V, hm, _⟩ := badPairLinCFG_inv M false hreach
      have hsp := renderBlocksAux_split_pair false false (validHistBlocks M x t) p q U
        ([.inl 0] ++ V.reverse ++ [.inl 0]) (by
          simpa [validHistOf, renderBlocks, hm, sepOf, List.append_assoc] using hw)
      obtain ⟨i, hi, hpar, hUeq, hVeq⟩ := hsp
      have hst_i := hblocks_eq i (by omega)
      have hst_next := hblocks_eq (i + 1) hi
      have hnext : nextCfg M (validHistBlocks M x t)[i] = some (validHistBlocks M x t)[i + 1] := by
        simpa [stepN, hst_i] using hst_next
      obtain ⟨L, R, d, c, q0, hu⟩ := stepN_isForwardCfg M x i _ hst_i
      have hsp_u := (splitCfg_eq_some _ L R d c q0).mpr hu
      unfold nextCfg at hnext; rw [hsp_u] at hnext
      cases htrip : stepTriple M d q0 c with
      | none => simp [htrip] at hnext
      | some ts =>
        rcases ts with ⟨t₀, t₁, t₂⟩
        simp only [htrip, Option.some.injEq] at hnext
        have hV_eq_W : V = L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl := by
          simp only [orientCfg, Bool.not_false, ↓reduceIte, ← hnext] at hVeq
          have h1 : [.inl 0] ++ V.reverse ++ [.inl 0] =
              [.inl 0] ++ (L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl).reverse ++ [.inl 0] := by
            simpa [List.append_assoc] using hVeq
          simp only [List.cons_append, List.cons.injEq, true_and] at h1
          exact List.reverse_injective (List.append_inj_left' h1 rfl)
        have hbad := badPairLinCFG_sound M false L R d c q0 t₀ t₁ t₂ (by simp [tripleTable, htrip])
        have hU_eq : U = L.map Sum.inl ++ [Sum.inl d, Sum.inr q0, Sum.inl c] ++ R.map Sum.inl := by
          simpa [orientCfg] using hUeq.trans hu
        rw [hm, hU_eq, hV_eq_W] at hreach; exact hbad hreach
    · obtain ⟨U, V, hm, _⟩ := badPairLinCFG_inv M true hreach
      have hsp := renderBlocksAux_split_pair false true (validHistBlocks M x t) p q U
        ([.inl 0] ++ V.reverse ++ [.inl 0]) (by
          simpa [validHistOf, renderBlocks, hm, sepOf, List.append_assoc] using hw)
      obtain ⟨i, hi, hpar, hUeq, hVeq⟩ := hsp
      have hst_i := hblocks_eq i (by omega)
      have hst_next := hblocks_eq (i + 1) hi
      have hnext : nextCfg M (validHistBlocks M x t)[i] = some (validHistBlocks M x t)[i + 1] := by
        simpa [stepN, hst_i] using hst_next
      obtain ⟨L, R, d, c, q0, hu⟩ := stepN_isForwardCfg M x i _ hst_i
      have hsp_u := (splitCfg_eq_some _ L R d c q0).mpr hu
      unfold nextCfg at hnext; rw [hsp_u] at hnext
      cases htrip : stepTriple M d q0 c with
      | none => simp [htrip] at hnext
      | some ts =>
        rcases ts with ⟨t₀, t₁, t₂⟩
        simp only [htrip, Option.some.injEq] at hnext
        have hV_eq_W : V = R.reverse.map Sum.inl ++ [t₂, t₁, t₀] ++ L.reverse.map Sum.inl := by
          simp only [orientCfg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hnext] at hVeq
          have h1 : [.inl 0] ++ V.reverse ++ [.inl 0] =
              [.inl 0] ++ (L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl) ++ [.inl 0] := by
            simpa [List.append_assoc] using hVeq
          simp only [List.cons_append, List.cons.injEq, true_and] at h1
          have h2 : V.reverse = L.map Sum.inl ++ [t₀, t₁, t₂] ++ R.map Sum.inl :=
            List.append_inj_left' h1 rfl
          simpa [List.append_assoc] using congrArg List.reverse h2
        have hU_rev : U = R.reverse.map Sum.inl ++ [Sum.inl c, Sum.inr q0, Sum.inl d] ++ L.reverse.map Sum.inl := by
          simp [hUeq, orientCfg, hu, List.append_assoc]
        have hbad := badPairLinCFG_sound M true R.reverse L.reverse c d q0 t₂ t₁ t₀
          (by simp [tripleTable, htrip])
        rw [hm, hU_rev, hV_eq_W] at hreach; exact hbad hreach

/-- When `M` does not halt on `x`, `(nonValCompCFG M x).language = Set.univ`. -/
theorem nonValCompCFG_language_of_not_halts {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ)
    (x : List (Fin (mΓ + 1))) (hnh : ¬ halts M x) :
    (nonValCompCFG M x).language = Set.univ := by
  ext w
  constructor
  · intro _; trivial
  · intro _
    by_contra hnot
    obtain ⟨t, ht, _⟩ := (not_mem_nonValCompCFG_iff M x w).mp hnot
    exact hnh ⟨t, ht⟩

/-- When `M` halts on `x` at step `t`, `(nonValCompCFG M x).language = Set.univ \ {validHistOf M x t}`. -/
theorem nonValCompCFG_language_of_haltsAt {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ)
    (x : List (Fin (mΓ + 1))) {t : ℕ} (ht : haltsAt M x t) :
    (nonValCompCFG M x).language = ((Set.univ \ {validHistOf M x t} : Set _) : Language _) := by
  ext w
  change w ∈ (nonValCompCFG M x).language ↔ w ∈ (Set.univ \ {validHistOf M x t} : Set _)
  have hrhs : w ∈ (Set.univ \ {validHistOf M x t} : Set _) ↔ w ≠ validHistOf M x t := by
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  rw [hrhs, ← not_iff_not, not_not, not_mem_nonValCompCFG_iff]
  exact ⟨fun ⟨t', ht', hw⟩ => hw.trans (by rw [haltsAt_unique ht' ht]), fun hw => ⟨t, ht, hw⟩⟩

/-- For every `M` and `x`, `(nonValCompCFG M x).language` is regular (either `Σ*` or a
co-singleton). -/
theorem nonValCompCFG_isRegular {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) (x : List (Fin (mΓ + 1))) :
    (nonValCompCFG M x).language.IsRegular := by
  by_cases h : halts M x
  · obtain ⟨t, ht⟩ := h
    refine ⟨Option (Fin ((validHistOf M x t).length + 1)), inferInstance,
      dfaCompl (exactWordDFA (validHistOf M x t)), ?_⟩
    rw [nonValCompCFG_language_of_haltsAt M x ht]
    ext w
    change w ∈ (dfaCompl (exactWordDFA (validHistOf M x t))).accepts ↔
      w ∈ (Set.univ \ {validHistOf M x t} : Set _)
    simp [dfaCompl_accepts, exactWordDFA_accepts, Set.mem_sdiff]
  · refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), Set.univ⟩, ?_⟩
    rw [nonValCompCFG_language_of_not_halts M x h]
    ext w
    change () ∈ (Set.univ : Set Unit) ↔ w ∈ (Set.univ : Set _)
    simp

/-- Linear grammar-size upper bound for `nonValCompCFG M x` in `x.length` for any fixed `M`. -/
theorem nonValCompCFG_size_le {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ) :
    ∃ C₀ C₁ : ℕ, ∀ x : List (Fin (mΓ + 1)), cfgSize (nonValCompCFG M x) ≤ C₀ + C₁ * x.length := by
  let A := Fintype.card (HistSym mΓ mQ)
  let K :=
    cfgSize (dfaToCFG (dfaCompl (histStructDFA M))) +
    cfgSize (wrapSubstringCFG .sep0 .sep0 (badPairLinCFG M false).toCFG) +
    cfgSize (wrapSubstringCFG .sep1 .sep1 (badPairLinCFG M true).toCFG) + 18
  refine ⟨K + (4 * A + 2) * 8, 4 * A + 2, fun x => ?_⟩
  let p : List (HistSym mΓ mQ) := [.sep0] ++ (initCfg x).map .sym ++ [.sep1]
  have hp_len : p.length ≤ x.length + 6 := by
    cases x with
    | nil => simp [p, initCfg]
    | cons _ _ => simp [p, initCfg]
  have h1 := cfgUnion_size_le
    (cfgUnion (dfaToCFG (dfaCompl (startPrefixDFA p))) (dfaToCFG (dfaCompl (histStructDFA M))))
    (cfgUnion (wrapSubstringCFG .sep0 .sep0 (badPairLinCFG M false).toCFG)
      (wrapSubstringCFG .sep1 .sep1 (badPairLinCFG M true).toCFG))
  have h2 := cfgUnion_size_le (dfaToCFG (dfaCompl (startPrefixDFA p)))
    (dfaToCFG (dfaCompl (histStructDFA M)))
  have h3 := cfgUnion_size_le (wrapSubstringCFG .sep0 .sep0 (badPairLinCFG M false).toCFG)
    (wrapSubstringCFG .sep1 .sep1 (badPairLinCFG M true).toCFG)
  have h4 := dfaToCFG_size_le (dfaCompl (startPrefixDFA p))
  have hcard : Fintype.card (Option (Fin (p.length + 1))) = p.length + 2 := by simp
  rw [hcard] at h4
  have h4' : cfgSize (dfaToCFG (dfaCompl (startPrefixDFA p))) ≤ (4 * A + 2) * (x.length + 8) := by
    have hmul : 4 * (p.length + 2) * A + 2 * (p.length + 2) = (4 * A + 2) * (p.length + 2) := by ring
    exact h4.trans (hmul.le.trans (Nat.mul_le_mul_left _ (by omega)))
  have hcalc : (4 * A + 2) * (x.length + 8) = (4 * A + 2) * 8 + (4 * A + 2) * x.length := by ring
  have htot : cfgSize (nonValCompCFG M x) ≤ cfgSize (dfaToCFG (dfaCompl (startPrefixDFA p))) + K := by
    change cfgSize (cfgUnion
      (cfgUnion (dfaToCFG (dfaCompl (startPrefixDFA p))) (dfaToCFG (dfaCompl (histStructDFA M))))
      (cfgUnion (wrapSubstringCFG .sep0 .sep0 (badPairLinCFG M false).toCFG)
        (wrapSubstringCFG .sep1 .sep1 (badPairLinCFG M true).toCFG))) ≤ _
    dsimp only [K]; omega
  omega

/-! ## Section 4: Undecidability of CFG Universality and Flagship Theorem 1 -/

/-- Prefix maximum of `f : ℕ → ℕ` over `{0, 1, ..., n}`: monotone and computable whenever `f` is. -/
def prefixMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (prefixMax f n) (f (n + 1))

/-- Every `k ≤ n` satisfies `f k ≤ prefixMax f n`. -/
theorem le_prefixMax (f : ℕ → ℕ) : ∀ {k n : ℕ}, k ≤ n → f k ≤ prefixMax f n
  | k, 0, hk => by have h0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst h0; exact le_refl _
  | k, n + 1, hk => by
    rcases Nat.le_succ_iff.mp hk with hle | rfl
    · exact le_max_of_le_left (le_prefixMax f hle)
    · exact le_max_right _ _

/-- `prefixMax f` is computable whenever `f : ℕ → ℕ` is computable. -/
theorem computable_prefixMax {f : ℕ → ℕ} (hf : Computable f) : Computable (prefixMax f) := by
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    (Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst).of_eq fun ⟨a, b⟩ => by
      dsimp only; by_cases h : a ≤ b
      · simp [h]
      · simp [h, max_eq_left (le_of_not_ge h)]
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => max p.2 (f (p.1 + 1))) :=
    hmax.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hf.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun y ih => max ih (f (y + 1))) n) :=
    Computable.nat_rec Computable.id (Computable.const (f 0)) hstep
  exact hrec.of_eq fun n => by
    induction n with | zero => rfl | succ n ih => simp [prefixMax, ih]

/-- Undecidability of CFG universality on a fixed finite alphabet (and over the regular family
`nonValCompCFG U (enc e)`). -/
theorem cfg_universality_undecidable :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (fam : ℕ → ContextFreeGrammar α),
      (∀ e, (fam e).language.IsRegular) ∧
      ¬ ComputablePred (fun e : ℕ => (fam e).language = Set.univ) := by
  obtain ⟨mΓ, mQ, U, enc, _, hU⟩ := exists_universal_finTM0
  refine ⟨HistSym mΓ mQ, inferInstance, inferInstance, fun e => nonValCompCFG U (enc e),
    fun e => nonValCompCFG_isRegular U (enc e), fun hdec => ?_⟩
  have hiff : ∀ e : ℕ, (nonValCompCFG U (enc e)).language = Set.univ ↔ ¬ halts U (enc e) := by
    intro e
    constructor
    · intro huniv ⟨t, ht⟩
      have hsub := nonValCompCFG_language_of_haltsAt U (enc e) ht
      rw [huniv] at hsub
      have hmem : validHistOf U (enc e) t ∈ (Set.univ : Language (HistSym mΓ mQ)) := Set.mem_univ _
      rw [hsub] at hmem; exact hmem.2 rfl
    · exact nonValCompCFG_language_of_not_halts U (enc e)
  have hnh : ComputablePred (fun e : ℕ => ¬ halts U (enc e)) := hdec.of_eq hiff
  have hh : ComputablePred (fun e : ℕ => halts U (enc e)) := by
    classical
    obtain ⟨_, hcomp⟩ := hnh
    refine ⟨inferInstance, (Primrec.not.to_comp.comp hcomp).of_eq fun e => ?_⟩
    by_cases h : halts U (enc e) <;> simp [h]
  have hhalt0 : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    classical
    obtain ⟨_, hcomp⟩ := hh
    refine ⟨inferInstance, (hcomp.comp Primrec.encode.to_comp).of_eq fun c => ?_⟩
    have hc : halts U (enc (Encodable.encode c)) ↔ (c.eval 0).Dom := by
      simpa [Denumerable.ofNat_encode] using hU (Encodable.encode c)
    by_cases h : (c.eval 0).Dom <;> simp [hc, h]
  exact ComputablePred.halting_problem 0 hhalt0

/-- **Flagship Theorem 1 (Meyer–Fischer 1971 Non-Recursive CFG-to-DFA Tradeoff):**
There exists a fixed finite alphabet `α` such that for EVERY total computable function `f : ℕ → ℕ`,
there exists a context-free grammar `G` over `α` whose language is regular (`G.language.IsRegular`)
yet EVERY finite DFA recognizing `G.language` has strictly more than `f (cfgSize G)` states. -/
theorem mf71_nonrecursive_cfg_vs_dfa_tradeoff :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α),
      ∀ f : ℕ → ℕ, Computable f →
        ∃ G : ContextFreeGrammar α,
          G.language.IsRegular ∧
          ∀ (Q : Type) [Fintype Q] (D : DFA α Q),
            D.accepts = G.language → f (cfgSize G) < dfaSize D := by
  obtain ⟨mΓ, mQ, U, enc, henc, hU⟩ := exists_universal_finTM0
  obtain ⟨C₀, C₁, hsz⟩ := nonValCompCFG_size_le U
  refine ⟨HistSym mΓ mQ, inferInstance, inferInstance, fun f hf => ?_⟩
  by_contra hno
  have hbound : ∀ G : ContextFreeGrammar (HistSym mΓ mQ), G.language.IsRegular →
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA (HistSym mΓ mQ) Q),
        D.accepts = G.language ∧ dfaSize D ≤ f (cfgSize G) := by
    intro G hreg
    by_contra hgt
    apply hno
    refine ⟨G, hreg, fun Q _ D hD => ?_⟩
    by_contra hle; exact hgt ⟨Q, inferInstance, D, hD, Nat.le_of_not_lt hle⟩
  let B : ℕ → ℕ := fun e => prefixMax f (C₀ + C₁ * (enc e).length) + 1
  have hB : Computable B :=
    Primrec.succ.to_comp.comp ((computable_prefixMax hf).comp
      (Primrec.nat_add.to_comp.comp (Computable.const C₀)
        (Primrec.nat_mul.to_comp.comp (Computable.const C₁)
          (Primrec.list_length.to_comp.comp henc.to_comp))))
  have hhalts_iff : ∀ e : ℕ, halts U (enc e) ↔ ∃ t < B e, haltsAtBool U (enc e) t = true := by
    intro e
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨Q, _, D, hD, hDle⟩ := hbound (nonValCompCFG U (enc e)) (nonValCompCFG_isRegular U (enc e))
      have hacc : D.accepts = ((Set.univ \ {validHistOf U (enc e) t} : Set _) : Language _) :=
        hD.trans (nonValCompCFG_language_of_haltsAt U (enc e) ht)
      have hlb : (validHistOf U (enc e) t).length + 2 ≤ dfaSize D :=
        cosingleton_dfa_lower_bound HistSym.sep0 HistSym.sep1 (fun h => by cases h)
          (validHistOf U (enc e) t) D hacc
      have hlen_gt : t < (validHistOf U (enc e) t).length := validHistOf_length_gt U (enc e) t
      have hfmax : f (cfgSize (nonValCompCFG U (enc e))) ≤ prefixMax f (C₀ + C₁ * (enc e).length) :=
        le_prefixMax f (hsz (enc e))
      exact ⟨t, by dsimp [B]; omega, (haltsAtBool_iff U (enc e) t).mpr ht⟩
    · rintro ⟨t, _, ht⟩; exact ⟨t, (haltsAtBool_iff U (enc e) t).mp ht⟩
  have hpred_pair : ComputablePred (fun p : ℕ × ℕ => haltsAtBool U (enc p.1) p.2 = true) := by
    classical
    have hcomp : Computable (fun p : ℕ × ℕ => haltsAtBool U (enc p.1) p.2) :=
      ((haltsAtBool_primrec U).comp (henc.comp Primrec.fst) Primrec.snd).to_comp
    refine ⟨inferInstance, hcomp.of_eq fun p => ?_⟩
    cases h : haltsAtBool U (enc p.1) p.2 <;> simp [h]
  have hh : ComputablePred (fun e : ℕ => halts U (enc e)) :=
    (computablePred_exists_lt hpred_pair hB).of_eq fun e => (hhalts_iff e).symm
  have hhalt0 : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    classical
    obtain ⟨_, hcomp⟩ := hh
    refine ⟨inferInstance, (hcomp.comp Primrec.encode.to_comp).of_eq fun c => ?_⟩
    have hc : halts U (enc (Encodable.encode c)) ↔ (c.eval 0).Dom := by
      simpa [Denumerable.ofNat_encode] using hU (Encodable.encode c)
    by_cases h : (c.eval 0).Dom <;> simp [hc, h]
  exact ComputablePred.halting_problem 0 hhalt0

end PNP.MF71GrammarAndNonRecursiveCore
