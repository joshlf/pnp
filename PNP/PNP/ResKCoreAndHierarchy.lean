/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize
import PNP.ParisWilkieAC0FregeCore
import PNP.TC0FregeSimulations

/-!
# Krajíček `k`-DNF Resolution `Res(k)` Calculus, Soundness, Base Equivalence, & `AC⁰`-Frege Embedding

This module formalizes Krajíček's (*Archive for Mathematical Logic*, 2001) `k`-DNF Resolution
proof system `Res(k)` (`ResKProof k cnf`) together with its foundational soundness theorem,
exact bidirectional polynomial equivalence with general DAG Resolution at `k = 1`, monotone
simulation hierarchy `Res(k) ≤_p Res(k + 1)`, and uniform constant-depth `d = 1` polynomial
simulation by pure `AC⁰`-Frege (`ac0PKFregeSystem d` for every `d ≥ 1`). All definitions are
computable and all theorems are proved strictly within `[propext, Quot.sound]` without
`Classical.choice`.

## Main Components

1. **Section 1 (`k`-DNF Syntax, Semantics, Calculus `ResKProof k`, & Soundness):**
   - Defines terms `ResKTerm n`, `k`-DNF lines `ResKDNF n`, width predicate `isKDNF k`, clause
     injection `clauseToDNF`, and symbol-size accounting `termSize` / `dnfSize`.
   - Defines the four standard `Res(k)` rules (`ResKStep`: `axiomClause`, `weaken` with term
     subsumption / `∧`-elimination, `andIntro`, and `k`-DNF `cut`), validity checker
     `resKStepsValid`, refutation structure `ResKProof k cnf`, line count `ResKProof.lineCount`,
     total symbol size `ResKProof.symbolSize`, and `CNFProofSystem` package `resKSystem k`.
   - Proves unconditional semantic soundness (`resK_sound`) and provides the composable
     `ResKBuilder` trace abstraction for constructive `Res(k)` proof assembly.

2. **Section 2 (Exact Base Equivalence `Res(1) ≡_p DAGRes` & Monotone Hierarchy `Res(k) ≤_p Res(k+1)`):**
   - Compiles general `DAGResProof` into `ResKProof 1` both with exact line-count preservation
     (`dagRes_to_res1_exact`, `π'.lineCount = δ.size`) and with deduplicated polynomial symbol
     size (`dagRes_to_res1_poly`), proving `res1_p_simulates_dagRes`.
   - Compiles every `ResKProof 1` back into a `DAGResProof` by filtering tautological lines
     containing the empty term (`res1_to_dagRes`, `δ.size ≤ π.lineCount`), proving
     `dagRes_p_simulates_res1` and the combined equivalence `res1_p_equiv_dagRes`.
   - Establishes monotone inclusion `resK_embed_le` and `resK_p_simulates_in_succ`
     (`Res(k) ≤_p Res(k + 1)`).

3. **Section 3 (Uniform Depth-`1` Embedding `Res(k) ≤_p AC⁰`-Frege, `TC⁰`-Frege, & Frege):**
   - Compiles every `ResKProof k cnf` uniformly (with polynomial bound independent of `k`) into a
     depth-`1` pure `AC⁰`-Frege sequent refutation `AC0FregeRefutation cnf d` for every `d ≥ 1`
     (`resK_to_ac0Frege`), using right-sided sequents over depth-`1` term conjunctions
     `termToAC02`.
   - Packages `resK_p_simulates_in_ac0Frege`, `resK_p_simulates_in_tc0Frege`, and
     `resK_p_simulates_in_frege`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResKCoreAndHierarchy

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.TC0Frege

/-! ## Section 1: `k`-DNF Syntax, Semantics, `Res(k)` Proof Calculus, & Soundness -/

/-- A conjunction of Boolean literals (a term) over `n` variables. -/
abbrev ResKTerm (n : Nat) := List (Lit n)

/-- A disjunction of terms (a `k`-DNF proof line) over `n` variables. -/
abbrev ResKDNF (n : Nat) := List (ResKTerm n)

/-- Evaluate a conjunctive term `t` under Boolean assignment `a`: `true` iff every literal holds. -/
def ResKTerm.eval {n : Nat} (t : ResKTerm n) (a : Assignment n) : Bool :=
  t.all (fun l => l.eval a)

/-- Evaluate a DNF line `F` under Boolean assignment `a`: `true` iff some term holds. -/
def ResKDNF.eval {n : Nat} (F : ResKDNF n) (a : Assignment n) : Bool :=
  F.any (fun t => t.eval a)

/-- Semantic characterization of `ResKTerm.eval t a = true`. -/
theorem ResKTerm.eval_eq_true_iff {n : Nat} (t : ResKTerm n) (a : Assignment n) :
    t.eval a = true ↔ ∀ l ∈ t, l.eval a = true :=
  List.all_eq_true

/-- Semantic characterization of `ResKDNF.eval F a = true`. -/
theorem ResKDNF.eval_eq_true_iff {n : Nat} (F : ResKDNF n) (a : Assignment n) :
    F.eval a = true ↔ ∃ t ∈ F, t.eval a = true :=
  List.any_eq_true

/-- The empty term evaluates to `true` under every assignment. -/
@[simp] theorem ResKTerm.eval_nil {n : Nat} (a : Assignment n) :
    ResKTerm.eval ([] : ResKTerm n) a = true := rfl

/-- A singleton term `[l]` evaluates identically to literal `l`. -/
@[simp] theorem ResKTerm.eval_singleton {n : Nat} (l : Lit n) (a : Assignment n) :
    ResKTerm.eval [l] a = l.eval a := by
  simp [ResKTerm.eval]

/-- The empty DNF evaluates to `false` under every assignment. -/
@[simp] theorem ResKDNF.eval_nil {n : Nat} (a : Assignment n) :
    ResKDNF.eval ([] : ResKDNF n) a = false := rfl

/-- Evaluating the negated literal `negLit l` negates `l.eval a`. -/
@[simp] theorem Lit.eval_negLit {n : Nat} (l : Lit n) (a : Assignment n) :
    (negLit l).eval a = !(l.eval a) := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [negLit, Lit.eval]

/-- Predicate checking that every term of `F` has length at most `k`. -/
def isKDNF {n : Nat} (k : Nat) (F : ResKDNF n) : Bool :=
  F.all (fun t => decide (t.length ≤ k))

/-- Characterization of `isKDNF k F = true`. -/
theorem isKDNF_eq_true_iff {n : Nat} {k : Nat} {F : ResKDNF n} :
    isKDNF k F = true ↔ ∀ t ∈ F, t.length ≤ k := by
  dsimp only [isKDNF]
  rw [List.all_eq_true]
  exact ⟨fun h t ht => of_decide_eq_true (h t ht), fun h t ht => decide_eq_true (h t ht)⟩

/-- Monotonicity of `isKDNF` in the width bound `k`. -/
theorem isKDNF_mono {n : Nat} {k₁ k₂ : Nat} {F : ResKDNF n} (hle : k₁ ≤ k₂)
    (h : isKDNF k₁ F = true) : isKDNF k₂ F = true :=
  isKDNF_eq_true_iff.mpr fun t ht => Nat.le_trans (isKDNF_eq_true_iff.mp h t ht) hle

/-- The empty DNF is a `k`-DNF for every `k`. -/
@[simp] theorem isKDNF_nil {n : Nat} (k : Nat) : isKDNF k ([] : ResKDNF n) = true := rfl

/-- Inject a CNF clause `c` as the 1-DNF `⋁_{l ∈ c} [l]`. -/
def clauseToDNF {n : Nat} (c : Clause n) : ResKDNF n :=
  c.map (fun l => [l])

/-- `clauseToDNF c` evaluates identically to `Clause.eval c`. -/
@[simp] theorem clauseToDNF_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToDNF c).eval a = c.eval a := by
  dsimp only [clauseToDNF, ResKDNF.eval, Clause.eval]
  rw [List.any_map]
  congr 1
  funext l
  simp [ResKTerm.eval]

/-- `clauseToDNF c` is a `k`-DNF whenever `1 ≤ k`. -/
theorem isKDNF_clauseToDNF {n : Nat} {k : Nat} (hk : 1 ≤ k) (c : Clause n) :
    isKDNF k (clauseToDNF c) = true := by
  refine isKDNF_eq_true_iff.mpr fun t ht => ?_
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
  exact hk

/-- Symbol size of a term `t`: literal occurrences plus `1`. -/
def termSize {n : Nat} (t : ResKTerm n) : Nat :=
  t.length + 1

/-- Symbol size of a DNF line `F`: sum of term sizes plus `1`. -/
def dnfSize {n : Nat} : ResKDNF n → Nat
  | [] => 1
  | t :: ts => termSize t + dnfSize ts

/-- Every DNF line has symbol size at least `1`. -/
theorem one_le_dnfSize {n : Nat} : ∀ F : ResKDNF n, 1 ≤ dnfSize F
  | [] => Nat.le_refl 1
  | t :: ts => by
      dsimp only [dnfSize]
      have := one_le_dnfSize ts
      omega

/-- Every term occurring in `F` has `termSize t < dnfSize F`. -/
theorem termSize_lt_dnfSize {n : Nat} {t : ResKTerm n} :
    ∀ {F : ResKDNF n}, t ∈ F → termSize t < dnfSize F
  | [], h => by cases h
  | s :: ss, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · dsimp only [dnfSize]; have := one_le_dnfSize ss; omega
      · have ih := termSize_lt_dnfSize h'
        dsimp only [dnfSize]; omega

/-- Number of terms in `F` is strictly less than `dnfSize F`. -/
theorem length_lt_dnfSize {n : Nat} : ∀ F : ResKDNF n, F.length < dnfSize F
  | [] => Nat.zero_lt_one
  | t :: ts => by
      have ih := length_lt_dnfSize ts
      dsimp only [dnfSize, termSize, List.length_cons]
      omega

/-- Symbol size of `clauseToDNF c` equals `2 * c.length + 1`. -/
theorem dnfSize_clauseToDNF {n : Nat} : ∀ c : Clause n, dnfSize (clauseToDNF c) = 2 * c.length + 1
  | [] => rfl
  | l :: cs => by
      change termSize [l] + dnfSize (clauseToDNF cs) = 2 * (cs.length + 1) + 1
      rw [dnfSize_clauseToDNF cs]
      dsimp only [termSize, List.length_singleton]
      omega

/-- Decidable subterm inclusion check `s ⊆ t` (`∀ l ∈ s, l ∈ t`). -/
def termSubBool {n : Nat} (s t : ResKTerm n) : Bool :=
  s.all (fun l => decide (l ∈ t))

/-- Characterization of `termSubBool s t = true`. -/
theorem termSubBool_eq_true_iff {n : Nat} {s t : ResKTerm n} :
    termSubBool s t = true ↔ ∀ l ∈ s, l ∈ t := by
  dsimp only [termSubBool]
  rw [List.all_eq_true]
  exact ⟨fun h l hl => of_decide_eq_true (h l hl), fun h l hl => decide_eq_true (h l hl)⟩

/-- Subterm inclusion implies semantic entailment `t → s` (stronger term entails weaker subterm). -/
theorem ResKTerm.eval_of_sub {n : Nat} {s t : ResKTerm n} {a : Assignment n}
    (hsub : ∀ l ∈ s, l ∈ t) (ht : t.eval a = true) : s.eval a = true := by
  rw [ResKTerm.eval_eq_true_iff] at ht ⊢
  exact fun l hl => ht l (hsub l hl)

/-- A single inference step in Krajíček's `k`-DNF Resolution calculus `Res(k)`. -/
inductive ResKStep (n : Nat) where
  | axiomClause (c : Clause n)
  | weaken (idx : Nat) (F : ResKDNF n)
  | andIntro (i₁ i₂ : Nat) (t₁ t₂ t : ResKTerm n) (F : ResKDNF n)
  | cut (i₁ i₂ : Nat) (t : ResKTerm n) (F : ResKDNF n)
  deriving DecidableEq, Repr

/-- Extract the DNF line derived by a single `ResKStep n`. -/
def ResKStep.dnf {n : Nat} : ResKStep n → ResKDNF n
  | .axiomClause c => clauseToDNF c
  | .weaken _ F => F
  | .andIntro _ _ _ _ _ F => F
  | .cut _ _ _ F => F

/-- Decidable local validity of a `ResKStep n` at width bound `k` relative to `cnf` and prior
derived lines `prev`. -/
def ResKStep.isValid {n : Nat} (k : Nat) (cnf : CNF n) (prev : List (ResKDNF n)) :
    ResKStep n → Bool
  | .axiomClause c => decide (1 ≤ k) && decide (c ∈ cnf)
  | .weaken idx F =>
      match prev[idx]? with
      | none => false
      | some G => isKDNF k F && G.all (fun t => F.any (fun s => termSubBool s t))
  | .andIntro i₁ i₂ t₁ t₂ t F =>
      match prev[i₁]?, prev[i₂]? with
      | some G₁, some G₂ =>
          isKDNF k F &&
          decide (t₁ ∈ G₁) && decide (t₂ ∈ G₂) && decide (t ∈ F) &&
          t.all (fun l => decide (l ∈ t₁) || decide (l ∈ t₂)) &&
          G₁.all (fun s => decide (s = t₁) || decide (s ∈ F)) &&
          G₂.all (fun s => decide (s = t₂) || decide (s ∈ F))
      | _, _ => false
  | .cut i₁ i₂ t F =>
      match prev[i₁]?, prev[i₂]? with
      | some G₁, some G₂ =>
          isKDNF k F && decide (t.length ≤ k) &&
          G₁.all (fun s => decide (s = t) || decide (s ∈ F)) &&
          G₂.all (fun s => t.any (fun l => decide (s = [negLit l])) || decide (s ∈ F))
      | _, _ => false

/-- Check validity of a sequence of `ResKStep n`s accumulating previously derived DNF lines. -/
def resKStepsValid {n : Nat} (k : Nat) (cnf : CNF n) :
    List (ResKDNF n) → List (ResKStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid k cnf prev && resKStepsValid k cnf (prev ++ [s.dnf]) ss

/-- Total symbol size of a list of `ResKStep n`s. -/
def resKStepsSymbolSize {n : Nat} : List (ResKStep n) → Nat
  | [] => 0
  | s :: ss => dnfSize s.dnf + resKStepsSymbolSize ss

/-- `resKStepsSymbolSize` is additive over list concatenation. -/
theorem resKStepsSymbolSize_append {n : Nat} :
    ∀ s₁ s₂ : List (ResKStep n),
      resKStepsSymbolSize (s₁ ++ s₂) = resKStepsSymbolSize s₁ + resKStepsSymbolSize s₂
  | [], _ => by simp only [List.nil_append, resKStepsSymbolSize, Nat.zero_add]
  | s :: ss, s₂ => by
      simp only [List.cons_append, resKStepsSymbolSize, resKStepsSymbolSize_append ss s₂,
        Nat.add_assoc]

/-- The number of steps is at most `resKStepsSymbolSize`. -/
theorem length_le_resKStepsSymbolSize {n : Nat} :
    ∀ ss : List (ResKStep n), ss.length ≤ resKStepsSymbolSize ss
  | [] => Nat.le_refl 0
  | s :: ss => by
      have ih := length_le_resKStepsSymbolSize ss
      have h1 := one_le_dnfSize s.dnf
      dsimp only [resKStepsSymbolSize, List.length_cons]
      omega

/-- Every step in `ss` has `dnfSize s.dnf ≤ resKStepsSymbolSize ss`. -/
theorem dnfSize_le_resKStepsSymbolSize {n : Nat} {s : ResKStep n} :
    ∀ {ss : List (ResKStep n)}, s ∈ ss → dnfSize s.dnf ≤ resKStepsSymbolSize ss
  | [], h => by cases h
  | x :: xs, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · dsimp only [resKStepsSymbolSize]; omega
      · have ih := dnfSize_le_resKStepsSymbolSize h'
        dsimp only [resKStepsSymbolSize]; omega

/-- Append law for `resKStepsValid`. -/
theorem resKStepsValid_append {n : Nat} (k : Nat) (cnf : CNF n)
    (prev : List (ResKDNF n)) (s₁ s₂ : List (ResKStep n)) :
    resKStepsValid k cnf prev (s₁ ++ s₂) =
      (resKStepsValid k cnf prev s₁ &&
        resKStepsValid k cnf (prev ++ s₁.map ResKStep.dnf) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, List.map_nil, List.append_nil, resKStepsValid, Bool.true_and]
  | cons s ss ih =>
      simp only [List.cons_append, List.map_cons, resKStepsValid, ih, Bool.and_assoc]
      congr 2
      rw [List.append_assoc, List.singleton_append]

/-- Every valid `ResKStep n` produces a `k`-DNF (`isKDNF k s.dnf = true`). -/
theorem ResKStep.isKDNF_of_valid {n : Nat} {k : Nat} {cnf : CNF n}
    {prev : List (ResKDNF n)} {s : ResKStep n}
    (hv : s.isValid k cnf prev = true) : isKDNF k s.dnf = true := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      exact isKDNF_clauseToDNF (of_decide_eq_true hv.1) c
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          exact ((Bool.and_eq_true _ _).mp hv).1
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true] at hv
              exact hv.1.1.1.1.1.1
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true] at hv
              exact hv.1.1.1

/-- Local semantic soundness of a single valid `ResKStep n`. -/
theorem ResKStep.sound {n : Nat} {k : Nat} {cnf : CNF n}
    {prev : List (ResKDNF n)} {s : ResKStep n} {a : Assignment n}
    (ha : cnf.eval a = true)
    (hprev : ∀ F ∈ prev, F.eval a = true)
    (hv : s.isValid k cnf prev = true) : s.dnf.eval a = true := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hc : c ∈ cnf := of_decide_eq_true hv.2
      dsimp only [ResKStep.dnf]
      rw [clauseToDNF_eval]
      exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          have hall := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hv).2
          have hG := hprev G (List.mem_of_getElem? hget)
          obtain ⟨t, htG, htev⟩ := (ResKDNF.eval_eq_true_iff G a).mp hG
          obtain ⟨s, hsF, hsub⟩ := List.any_eq_true.mp (hall t htG)
          exact (ResKDNF.eval_eq_true_iff F a).mpr
            ⟨s, hsF, ResKTerm.eval_of_sub (termSubBool_eq_true_iff.mp hsub) htev⟩
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htF⟩, htl⟩, hG₁sub⟩, hG₂sub⟩ := hv
              obtain ⟨s₁, hs₁, hs₁ev⟩ :=
                (ResKDNF.eval_eq_true_iff G₁ a).mp (hprev G₁ (List.mem_of_getElem? h1))
              rcases hG₁sub s₁ hs₁ with rfl | hs₁F
              · obtain ⟨s₂, hs₂, hs₂ev⟩ :=
                  (ResKDNF.eval_eq_true_iff G₂ a).mp (hprev G₂ (List.mem_of_getElem? h2))
                rcases hG₂sub s₂ hs₂ with rfl | hs₂F
                · refine (ResKDNF.eval_eq_true_iff F a).mpr ⟨t, htF, ?_⟩
                  rw [ResKTerm.eval_eq_true_iff] at hs₁ev hs₂ev ⊢
                  intro l hl
                  rcases htl l hl with hl₁ | hl₂
                  · exact hs₁ev l hl₁
                  · exact hs₂ev l hl₂
                · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₂, hs₂F, hs₂ev⟩
              · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₁, hs₁F, hs₁ev⟩
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨_, _⟩, hG₁sub⟩, hG₂sub⟩ := hv
              obtain ⟨s₁, hs₁, hs₁ev⟩ :=
                (ResKDNF.eval_eq_true_iff G₁ a).mp (hprev G₁ (List.mem_of_getElem? h1))
              rcases hG₁sub s₁ hs₁ with rfl | hs₁F
              · obtain ⟨s₂, hs₂, hs₂ev⟩ :=
                  (ResKDNF.eval_eq_true_iff G₂ a).mp (hprev G₂ (List.mem_of_getElem? h2))
                rcases hG₂sub s₂ hs₂ with ⟨l, hlt, rfl⟩ | hs₂F
                · exfalso
                  have hl_true : l.eval a = true := (ResKTerm.eval_eq_true_iff s₁ a).mp hs₁ev l hlt
                  simp only [ResKTerm.eval_singleton, Lit.eval_negLit, hl_true] at hs₂ev
                  cases hs₂ev
                · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₂, hs₂F, hs₂ev⟩
              · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₁, hs₁F, hs₁ev⟩

/-- Soundness invariant along a valid sequence of `ResKStep n`s. -/
theorem resKStepsValid_sound_inv {n : Nat} (k : Nat) (cnf : CNF n) (steps : List (ResKStep n)) :
    ∀ (prev : List (ResKDNF n)) (a : Assignment n),
      cnf.eval a = true →
      resKStepsValid k cnf prev steps = true →
      (∀ F ∈ prev, F.eval a = true) →
      ∀ s ∈ steps, s.dnf.eval a = true := by
  induction steps with
  | nil => intro _ _ _ _ _ _ h; cases h
  | cons x xs ih =>
      intro prev a ha hv hprev s hs
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      have hx : x.dnf.eval a = true := ResKStep.sound ha hprev hv.1
      rcases List.mem_cons.mp hs with rfl | hxs
      · exact hx
      · refine ih (prev ++ [x.dnf]) a ha hv.2 (fun F hF => ?_) s hxs
        rcases List.mem_append.mp hF with h1 | h2
        · exact hprev F h1
        · obtain rfl := List.mem_singleton.mp h2; exact hx

/-- Width invariant along a valid sequence of `ResKStep n`s: every step derives a `k`-DNF. -/
theorem resKStepsValid_isKDNF_inv {n : Nat} (k : Nat) (cnf : CNF n) (steps : List (ResKStep n)) :
    ∀ (prev : List (ResKDNF n)),
      resKStepsValid k cnf prev steps = true →
      ∀ s ∈ steps, isKDNF k s.dnf = true := by
  induction steps with
  | nil => intro _ _ _ h; cases h
  | cons x xs ih =>
      intro prev hv s hs
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hs with rfl | hxs
      · exact ResKStep.isKDNF_of_valid hv.1
      · exact ih (prev ++ [x.dnf]) hv.2 s hxs

/-- Valid `k`-DNF Resolution (`Res(k)`) refutation deriving the empty DNF `[]` from `cnf`. -/
structure ResKProof (k : Nat) {n : Nat} (cnf : CNF n) where
  steps : List (ResKStep n)
  valid : resKStepsValid k cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).dnf = []

/-- Number of lines (inference steps) in a `ResKProof`. -/
def ResKProof.lineCount {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) : Nat :=
  π.steps.length

/-- Total symbol size of a `ResKProof`: sum of `dnfSize` across all lines, plus `1`. -/
def ResKProof.symbolSize {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) : Nat :=
  resKStepsSymbolSize π.steps + 1

/-- Every `ResKProof` has at least `1` line. -/
theorem ResKProof.one_le_lineCount {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) :
    1 ≤ π.lineCount :=
  List.length_pos_of_ne_nil π.nonempty

/-- Line count is strictly less than symbol size for every `ResKProof`. -/
theorem ResKProof.lineCount_lt_symbolSize {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) :
    π.lineCount < π.symbolSize := by
  dsimp only [ResKProof.lineCount, ResKProof.symbolSize]
  have h := length_le_resKStepsSymbolSize π.steps
  omega

/-- Every `ResKProof` has symbol size at least `2`. -/
theorem ResKProof.two_le_symbolSize {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) :
    2 ≤ π.symbolSize := by
  have h1 := π.one_le_lineCount
  have h2 := π.lineCount_lt_symbolSize
  omega

/-- Every line in a `ResKProof k cnf` is a valid `k`-DNF. -/
theorem ResKProof.step_isKDNF {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf)
    {s : ResKStep n} (hs : s ∈ π.steps) : isKDNF k s.dnf = true :=
  resKStepsValid_isKDNF_inv k cnf π.steps [] π.valid s hs

/-- **Unconditional Soundness of `Res(k)` (`[propext, Quot.sound]`):**
Every `ResKProof k cnf` refutation certifies that `cnf` is unsatisfiable. -/
theorem resK_sound {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hlast_mem : π.steps.getLast π.nonempty ∈ π.steps := List.getLast_mem π.nonempty
      have hev := resKStepsValid_sound_inv k cnf π.steps [] a ha π.valid
        (fun _ h => by cases h) _ hlast_mem
      rw [π.last_nil] at hev
      cases hev

/-- Krajíček's `k`-DNF Resolution (`Res(k)`) packaged as a `CNFProofSystem` (sized by
`ResKProof.symbolSize`). -/
def resKSystem (k : Nat) : CNFProofSystem where
  Proof := fun cnf => ResKProof k cnf
  size := fun π => π.symbolSize
  sound := fun π => resK_sound π

/-! ### Incremental `ResKBuilder` Abstraction for Composable `Res(k)` Derivations -/

/-- Incremental builder accumulating valid `ResKStep n` steps for `cnf` at width bound `k`. -/
structure ResKBuilder (k : Nat) {n : Nat} (cnf : CNF n) where
  steps : List (ResKStep n)
  valid : resKStepsValid k cnf [] steps = true

/-- Empty `ResKBuilder`. -/
def ResKBuilder.empty (k : Nat) {n : Nat} (cnf : CNF n) : ResKBuilder k cnf where
  steps := []
  valid := rfl

/-- List of DNF lines derived so far in a `ResKBuilder`. -/
def ResKBuilder.derived {k n : Nat} {cnf : CNF n} (b : ResKBuilder k cnf) : List (ResKDNF n) :=
  b.steps.map ResKStep.dnf

/-- Push a single valid step onto a `ResKBuilder`, returning the updated builder and new index. -/
def ResKBuilder.push {k n : Nat} {cnf : CNF n} (b : ResKBuilder k cnf) (s : ResKStep n)
    (hv : s.isValid k cnf b.derived = true) :
    { p : ResKBuilder k cnf × Nat //
      p.1.steps = b.steps ++ [s] ∧
      p.2 = b.steps.length ∧
      p.1.derived[p.2]? = some s.dnf } := by
  let b' : ResKBuilder k cnf :=
    { steps := b.steps ++ [s]
      valid := by
        rw [resKStepsValid_append, b.valid, Bool.true_and, List.nil_append]
        dsimp only [resKStepsValid]
        dsimp only [ResKBuilder.derived] at hv
        rw [hv]; rfl }
  refine ⟨(b', b.steps.length), rfl, rfl, ?_⟩
  dsimp only [ResKBuilder.derived, b']
  rw [List.map_append, List.map_singleton,
    List.getElem?_append_right (by rw [List.length_map]),
    List.length_map, Nat.sub_self, List.getElem?_cons_zero]

/-- Appending steps preserves every previously derived DNF line at its original index. -/
theorem ResKBuilder.get_mono {k n : Nat} {cnf : CNF n} {b₁ b₂ : ResKBuilder k cnf}
    {ext : List (ResKStep n)} (hext : b₂.steps = b₁.steps ++ ext)
    {i : Nat} {F : ResKDNF n} (h : b₁.derived[i]? = some F) :
    b₂.derived[i]? = some F := by
  dsimp only [ResKBuilder.derived] at h ⊢
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [hext, List.map_append, List.getElem?_append_left hi, h]

/-- Finalize a `ResKBuilder` whose last step derives `[]` into a `ResKProof k cnf`. -/
def ResKBuilder.toProof {k n : Nat} {cnf : CNF n} (b : ResKBuilder k cnf)
    (hne : b.steps ≠ []) (hlast : (b.steps.getLast hne).dnf = []) : ResKProof k cnf where
  steps := b.steps
  valid := b.valid
  nonempty := hne
  last_nil := hlast

/-! ## Section 2: Base Equivalence `Res(1) ≡_p DAGRes` & Monotone Hierarchy `Res(k) ≤_p Res(k + 1)` -/

/-! ### Part 2A: Monotone Inclusion `Res(k) ≤_p Res(k + 1)` -/

/-- Monotonicity of single-step validity under increasing `k`. -/
theorem ResKStep.isValid_mono {n : Nat} {k₁ k₂ : Nat} {cnf : CNF n}
    {prev : List (ResKDNF n)} {s : ResKStep n} (hle : k₁ ≤ k₂)
    (hv : s.isValid k₁ cnf prev = true) : s.isValid k₂ cnf prev = true := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨Nat.le_trans hv.1 hle, hv.2⟩
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv ⊢
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true] at hv ⊢
          exact ⟨isKDNF_mono hle hv.1, hv.2⟩
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv ⊢
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true] at hv ⊢
              exact ⟨⟨⟨⟨⟨⟨isKDNF_mono hle hv.1.1.1.1.1.1, hv.1.1.1.1.1.2⟩,
                hv.1.1.1.1.2⟩, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv ⊢
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
              exact ⟨⟨⟨isKDNF_mono hle hv.1.1.1, Nat.le_trans hv.1.1.2 hle⟩, hv.1.2⟩, hv.2⟩

/-- Monotonicity of `resKStepsValid` under increasing `k`. -/
theorem resKStepsValid_mono {n : Nat} {k₁ k₂ : Nat} {cnf : CNF n} (hle : k₁ ≤ k₂)
    (steps : List (ResKStep n)) :
    ∀ prev : List (ResKDNF n),
      resKStepsValid k₁ cnf prev steps = true → resKStepsValid k₂ cnf prev steps = true := by
  induction steps with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [resKStepsValid, Bool.and_eq_true] at hv ⊢
      exact ⟨ResKStep.isValid_mono hle hv.1, ih (prev ++ [s.dnf]) hv.2⟩

/-- Zero-overhead embedding of `ResKProof k₁ cnf` into `ResKProof k₂ cnf` for `k₁ ≤ k₂`. -/
def resK_embed_le {k₁ k₂ n : Nat} {cnf : CNF n} (hle : k₁ ≤ k₂) (π : ResKProof k₁ cnf) :
    ResKProof k₂ cnf where
  steps := π.steps
  valid := resKStepsValid_mono hle π.steps [] π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `resK_embed_le` preserves both `lineCount` and `symbolSize` identically. -/
theorem resK_embed_le_size {k₁ k₂ n : Nat} {cnf : CNF n} (hle : k₁ ≤ k₂) (π : ResKProof k₁ cnf) :
    (resK_embed_le hle π).lineCount = π.lineCount ∧
    (resK_embed_le hle π).symbolSize = π.symbolSize :=
  ⟨rfl, rfl⟩

/-- **Monotone `p`-Simulation `Res(k₁) ≤_p Res(k₂)` for all `k₁ ≤ k₂`.** -/
theorem resK_p_simulates_le {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    PSimulates (resKSystem k₂) (resKSystem k₁) := by
  refine ⟨1, 1, fun {n cnf} π => ⟨resK_embed_le hle π, ?_⟩⟩
  show π.symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- **`Res(k) ≤_p Res(k + 1)` for every `k`.** -/
theorem resK_p_simulates_in_succ (k : Nat) :
    PSimulates (resKSystem (k + 1)) (resKSystem k) :=
  resK_p_simulates_le (Nat.le_succ k)

/-! ### Part 2B: `DAGRes → Res(1)` (Exact Line-Count & Deduplicated Polynomial Symbol Size) -/

/-- Translate a single `DAGResStep n` directly into a `ResKStep n` at width `1`. -/
def dagStepToRes1Exact {n : Nat} : DAGResStep n → ResKStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken idx (clauseToDNF c)
  | .resolve v iL iR c => .cut iL iR [⟨v, true⟩] (clauseToDNF c)

/-- `dagStepToRes1Exact` maps the derived clause directly via `clauseToDNF`. -/
@[simp] theorem dagStepToRes1Exact_dnf {n : Nat} (s : DAGResStep n) :
    (dagStepToRes1Exact s).dnf = clauseToDNF s.clause := by
  cases s <;> rfl

private theorem dagStepToRes1Exact_valid {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : DAGResStep n} (hv : s.isValid cnf prev = true) :
    (dagStepToRes1Exact s).isValid 1 cnf (prev.map clauseToDNF) = true := by
  cases s with
  | axiomClause c =>
      dsimp only [DAGResStep.isValid] at hv
      dsimp only [dagStepToRes1Exact, ResKStep.isValid]
      simp [hv]
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some c₀ =>
          rw [hget] at hv
          dsimp only [dagStepToRes1Exact, ResKStep.isValid]
          rw [List.getElem?_map, hget]
          simp only [Option.map_some, Bool.and_eq_true]
          refine ⟨isKDNF_clauseToDNF (Nat.le_refl 1) c, ?_⟩
          rw [List.all_eq_true]
          intro t ht
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
          have hlc : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hv l hl)
          refine List.any_eq_true.mpr ⟨[l], List.mem_map_of_mem hlc, ?_⟩
          exact termSubBool_eq_true_iff.mpr fun _ h => h
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hL : prev[iL]? with
      | none => rw [hL] at hv; cases hv
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hv; cases hv
          | some cR =>
              rw [hL, hR] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hv
              dsimp only [dagStepToRes1Exact, ResKStep.isValid]
              rw [List.getElem?_map, hL, List.getElem?_map, hR]
              simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true, List.any_eq_true]
              refine ⟨⟨⟨isKDNF_clauseToDNF (Nat.le_refl 1) c, Nat.le_refl 1⟩, ?_⟩, ?_⟩
              · intro t ht
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
                rcases hsubL l hl with rfl | hlc
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map_of_mem hlc)
              · intro t ht
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
                rcases hsubR l hl with rfl | hlc
                · exact Or.inl ⟨⟨v, true⟩, List.mem_cons_self, rfl⟩
                · exact Or.inr (List.mem_map_of_mem hlc)

private theorem dagStepsToRes1Exact_valid {n : Nat} (cnf : CNF n) (ss : List (DAGResStep n)) :
    ∀ prev : List (Clause n),
      dagStepsValid cnf prev ss = true →
      resKStepsValid 1 cnf (prev.map clauseToDNF) (ss.map dagStepToRes1Exact) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, resKStepsValid, Bool.and_eq_true]
      refine ⟨dagStepToRes1Exact_valid hv.1, ?_⟩
      have h := ih (prev ++ [s.clause]) hv.2
      rwa [List.map_append, List.map_singleton, ← dagStepToRes1Exact_dnf] at h

/-- Exact line-for-line translation of `DAGResProof cnf` into `ResKProof 1 cnf`, preserving
line count identically (`(dagRes_to_res1_exact δ).lineCount = δ.size`). -/
def dagRes_to_res1_exact {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) : ResKProof 1 cnf where
  steps := δ.steps.map dagStepToRes1Exact
  valid := dagStepsToRes1Exact_valid cnf δ.steps [] δ.valid
  nonempty := fun h => δ.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    rw [List.getLast_map, dagStepToRes1Exact_dnf, δ.last_nil]
    rfl

/-- `dagRes_to_res1_exact` preserves line count exactly. -/
theorem dagRes_to_res1_exact_lineCount {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) :
    (dagRes_to_res1_exact δ).lineCount = δ.size :=
  List.length_map _

/-- Build a deduplicated `Res(1)` derivation from a `DAGResProof` so every derived line has
length at most `2 * n` (except fresh axiom introductions, which have length `< cnfSize cnf`).
Each `DAGResStep` maps to `2` `ResKStep`s (at even indices `2*i`, with its deduplicated clause
sitting at odd index `2*i + 1`). -/
def dagStepToRes1Pair {n : Nat} (baseIdx : Nat) : DAGResStep n → List (ResKStep n)
  | .axiomClause c =>
      [.axiomClause c, .weaken baseIdx (clauseToDNF (dedupLits c))]
  | .weaken idx c =>
      [.weaken (2 * idx + 1) (clauseToDNF (dedupLits c)),
       .weaken baseIdx (clauseToDNF (dedupLits c))]
  | .resolve v iL iR c =>
      [.cut (2 * iL + 1) (2 * iR + 1) [⟨v, true⟩] (clauseToDNF (dedupLits c)),
       .weaken baseIdx (clauseToDNF (dedupLits c))]

private def dagStepsToRes1DedupAux {n : Nat} (baseIdx : Nat) :
    List (DAGResStep n) → List (ResKStep n)
  | [] => []
  | s :: ss => dagStepToRes1Pair baseIdx s ++ dagStepsToRes1DedupAux (baseIdx + 2) ss

private theorem dagStepToRes1Pair_length {n : Nat} (baseIdx : Nat) (s : DAGResStep n) :
    (dagStepToRes1Pair baseIdx s).length = 2 := by
  cases s <;> rfl

private theorem dagStepsToRes1DedupAux_length {n : Nat} :
    ∀ (baseIdx : Nat) (ss : List (DAGResStep n)),
      (dagStepsToRes1DedupAux baseIdx ss).length = 2 * ss.length
  | _, [] => rfl
  | baseIdx, s :: ss => by
      dsimp only [dagStepsToRes1DedupAux]
      rw [List.length_append, dagStepToRes1Pair_length, dagStepsToRes1DedupAux_length,
        List.length_cons]
      omega

private theorem dagStepToRes1Pair_second_dnf {n : Nat} (baseIdx : Nat) (s : DAGResStep n) :
    GetElem?.getElem? ((dagStepToRes1Pair baseIdx s).map ResKStep.dnf) 1 =
      some (clauseToDNF (dedupLits s.clause)) := by
  cases s <;> rfl

private theorem getLast_congr_local {α : Type} {l₁ l₂ : List α}
    (h : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) : l₁.getLast h1 = l₂.getLast h2 := by
  subst h; rfl

private theorem dagStepsToRes1DedupAux_last_dnf {n : Nat} :
    ∀ (baseIdx : Nat) (ss : List (DAGResStep n)) (hne : ss ≠ [])
      (haux : dagStepsToRes1DedupAux baseIdx ss ≠ []),
      ((dagStepsToRes1DedupAux baseIdx ss).getLast haux).dnf =
        clauseToDNF (dedupLits (ss.getLast hne).clause)
  | _, [], hne, _ => False.elim (hne rfl)
  | baseIdx, [s], _, haux => by
      have heq : dagStepsToRes1DedupAux baseIdx [s] = dagStepToRes1Pair baseIdx s := by
        dsimp only [dagStepsToRes1DedupAux]; rw [List.append_nil]
      have hneP : dagStepToRes1Pair baseIdx s ≠ [] := by rw [← heq]; exact haux
      rw [getLast_congr_local heq haux hneP]
      cases s <;> rfl
  | baseIdx, s :: s' :: ss, _, haux => by
      have hne' : s' :: ss ≠ [] := List.cons_ne_nil _ _
      have hne_tail : dagStepsToRes1DedupAux (baseIdx + 2) (s' :: ss) ≠ [] := by
        intro h
        have hl := congrArg List.length h
        rw [dagStepsToRes1DedupAux_length, List.length_nil, List.length_cons] at hl
        omega
      have hgl : (dagStepsToRes1DedupAux baseIdx (s :: s' :: ss)).getLast haux =
          (dagStepsToRes1DedupAux (baseIdx + 2) (s' :: ss)).getLast hne_tail := by
        change (dagStepToRes1Pair baseIdx s ++
          dagStepsToRes1DedupAux (baseIdx + 2) (s' :: ss)).getLast _ = _
        exact List.getLast_append_of_ne_nil _ hne_tail
      rw [hgl]
      simpa [List.getLast_cons hne'] using
        dagStepsToRes1DedupAux_last_dnf (baseIdx + 2) (s' :: ss) hne' hne_tail

private theorem dagStepsToRes1DedupAux_valid {n : Nat} (cnf : CNF n) (ss : List (DAGResStep n)) :
    ∀ (prevC : List (Clause n)) (prevD : List (ResKDNF n)),
      prevD.length = 2 * prevC.length →
      (∀ (i : Nat) (c : Clause n), prevC[i]? = some c →
        prevD[2 * i + 1]? = some (clauseToDNF (dedupLits c))) →
      dagStepsValid cnf prevC ss = true →
      resKStepsValid 1 cnf prevD (dagStepsToRes1DedupAux prevD.length ss) = true := by
  induction ss with
  | nil => intro _ _ _ _ _; rfl
  | cons s ss ih =>
      intro prevC prevD hlen hinv hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      dsimp only [dagStepsToRes1DedupAux]
      rw [resKStepsValid_append]
      have hpair : resKStepsValid 1 cnf prevD (dagStepToRes1Pair prevD.length s) = true := by
        cases s with
        | axiomClause c =>
            dsimp only [DAGResStep.isValid] at hv
            dsimp only [dagStepToRes1Pair, resKStepsValid, ResKStep.isValid]
            simp only [hv.1, decide_eq_true (Nat.le_refl 1), Bool.and_true, Bool.true_and]
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            simp only [Bool.and_eq_true]
            refine ⟨isKDNF_clauseToDNF (Nat.le_refl 1) _, List.all_eq_true.mpr fun t ht => ?_⟩
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
            exact List.any_eq_true.mpr ⟨[l], List.mem_map_of_mem (mem_dedupLits.mpr hl),
              termSubBool_eq_true_iff.mpr fun _ h => h⟩
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hv
            cases hget : prevC[idx]? with
            | none => rw [hget] at hv; cases hv.1
            | some c₀ =>
                rw [hget] at hv
                have hgetD := hinv idx c₀ hget
                dsimp only [dagStepToRes1Pair, resKStepsValid, ResKStep.isValid]
                rw [hgetD]
                simp only [Bool.and_true, Bool.and_eq_true]
                refine ⟨⟨isKDNF_clauseToDNF (Nat.le_refl 1) _, List.all_eq_true.mpr fun t ht => ?_⟩, ?_⟩
                · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
                  have hlc : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hv.1 l (mem_dedupLits.mp hl))
                  exact List.any_eq_true.mpr ⟨[l], List.mem_map_of_mem (mem_dedupLits.mpr hlc),
                    termSubBool_eq_true_iff.mpr fun _ h => h⟩
                · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
                  rw [Bool.and_eq_true]
                  refine ⟨isKDNF_clauseToDNF (Nat.le_refl 1) _, List.all_eq_true.mpr fun t ht => ?_⟩
                  exact List.any_eq_true.mpr ⟨t, ht, termSubBool_eq_true_iff.mpr fun _ h => h⟩
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hv
            cases hL : prevC[iL]? with
            | none => rw [hL] at hv; cases hv.1
            | some cL =>
                cases hR : prevC[iR]? with
                | none => rw [hL, hR] at hv; cases hv.1
                | some cR =>
                    rw [hL, hR] at hv
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hv
                    obtain ⟨⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩, _⟩ := hv
                    have hLD := hinv iL cL hL
                    have hRD := hinv iR cR hR
                    dsimp only [dagStepToRes1Pair, resKStepsValid, ResKStep.isValid]
                    rw [hLD, hRD]
                    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
                      List.all_eq_true, Bool.or_eq_true, List.any_eq_true]
                    refine ⟨⟨⟨⟨isKDNF_clauseToDNF (Nat.le_refl 1) _, Nat.le_refl 1⟩, ?_⟩, ?_⟩, ?_⟩
                    · intro t ht
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
                      rcases hsubL l (mem_dedupLits.mp hl) with rfl | hlc
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_map_of_mem (mem_dedupLits.mpr hlc))
                    · intro t ht
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
                      rcases hsubR l (mem_dedupLits.mp hl) with rfl | hlc
                      · exact Or.inl ⟨⟨v, true⟩, List.mem_cons_self, rfl⟩
                      · exact Or.inr (List.mem_map_of_mem (mem_dedupLits.mpr hlc))
                    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
                      rw [Bool.and_eq_true]
                      refine ⟨isKDNF_clauseToDNF (Nat.le_refl 1) _, List.all_eq_true.mpr fun t ht => ?_⟩
                      exact List.any_eq_true.mpr ⟨t, ht, termSubBool_eq_true_iff.mpr fun _ h => h⟩
      rw [hpair, Bool.true_and]
      have hlen' : (prevD ++ (dagStepToRes1Pair prevD.length s).map ResKStep.dnf).length =
          prevD.length + 2 := by
        rw [List.length_append, List.length_map, dagStepToRes1Pair_length]
      rw [← hlen']
      refine ih (prevC ++ [s.clause]) (prevD ++ (dagStepToRes1Pair prevD.length s).map ResKStep.dnf)
        (by rw [hlen', List.length_append, List.length_singleton]; omega) ?_ hv.2
      intro i c hi
      by_cases hlt : i < prevC.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (by omega)]
        exact hinv i c hi
      · have heq : i = prevC.length := by
          obtain ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hi
          rw [List.length_append, List.length_singleton] at hlt'
          omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
        injection hi with hceq
        subst hceq
        rw [List.getElem?_append_right (by omega)]
        have hsub : 2 * prevC.length + 1 - prevD.length = 1 := by omega
        rw [hsub]
        exact dagStepToRes1Pair_second_dnf prevD.length s

private theorem dagStepsToRes1DedupAux_symbolSize_le {n : Nat} (cnf : CNF n)
    (ss : List (DAGResStep n)) :
    ∀ (baseIdx : Nat) (prev : List (Clause n)),
      dagStepsValid cnf prev ss = true →
      resKStepsSymbolSize (dagStepsToRes1DedupAux baseIdx ss) ≤
        ss.length * (2 * cnfSize cnf + 8 * n + 2) := by
  induction ss with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons s ss ih =>
      intro baseIdx prev hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      dsimp only [dagStepsToRes1DedupAux]
      rw [resKStepsSymbolSize_append]
      have htail := ih (baseIdx + 2) (prev ++ [s.clause]) hv.2
      have hdedup : dnfSize (clauseToDNF (dedupLits s.clause)) ≤ 4 * n + 1 := by
        rw [dnfSize_clauseToDNF]
        have hw : (dedupLits s.clause).length ≤ 2 * n := clauseWidth_le_two_mul s.clause
        omega
      have hpair_sz : resKStepsSymbolSize (dagStepToRes1Pair baseIdx s) ≤
          2 * cnfSize cnf + 8 * n + 2 := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hv.1
            have hcl : c.length + 1 ≤ cnfSize cnf := length_lt_cnfSize hc
            dsimp only [dagStepToRes1Pair, resKStepsSymbolSize, ResKStep.dnf]
            rw [dnfSize_clauseToDNF]
            dsimp only [DAGResStep.clause] at hdedup
            omega
        | weaken _ c | resolve _ _ _ c =>
            dsimp only [dagStepToRes1Pair, resKStepsSymbolSize, ResKStep.dnf]
            dsimp only [DAGResStep.clause] at hdedup
            omega
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Deduplicated translation of `DAGResProof cnf` into `ResKProof 1 cnf` with polynomial
`symbolSize ≤ δ.size * (2 * cnfSize cnf + 8 * n + 2) + 1`. -/
def dagRes_to_res1_poly {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) : ResKProof 1 cnf where
  steps := dagStepsToRes1DedupAux 0 δ.steps
  valid := dagStepsToRes1DedupAux_valid cnf δ.steps [] [] rfl
    (fun _ _ h => by simp at h) δ.valid
  nonempty := fun h => by
    have hl := congrArg List.length h
    rw [dagStepsToRes1DedupAux_length, List.length_nil] at hl
    have hpos := List.length_pos_of_ne_nil δ.nonempty
    omega
  last_nil := by
    rw [dagStepsToRes1DedupAux_last_dnf 0 δ.steps δ.nonempty _, δ.last_nil]
    rfl

/-- Explicit polynomial symbol-size bound for `dagRes_to_res1_poly`. -/
theorem dagRes_to_res1_poly_symbolSize {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) :
    (dagRes_to_res1_poly δ).symbolSize ≤ δ.size * (2 * cnfSize cnf + 8 * n + 2) + 1 := by
  dsimp only [dagRes_to_res1_poly, ResKProof.symbolSize, DAGResProof.size]
  have h := dagStepsToRes1DedupAux_symbolSize_le cnf δ.steps 0 [] δ.valid
  omega

/-- **`Res(1)` polynomially `p`-simulates general DAG Resolution (`DAGRes ≤_p Res(1)`).** -/
theorem res1_p_simulates_dagRes : PSimulates (resKSystem 1) dagResSystem := by
  refine ⟨10, 2, fun {n cnf} δ => ⟨dagRes_to_res1_poly δ, ?_⟩⟩
  have h := dagRes_to_res1_poly_symbolSize δ
  let Z := δ.size + cnfSize cnf + n + 2
  have h1 : δ.size ≤ Z := by dsimp only [Z]; omega
  have h2 : 2 * cnfSize cnf + 8 * n + 2 ≤ 8 * Z := by dsimp only [Z]; omega
  have h3 : δ.size * (2 * cnfSize cnf + 8 * n + 2) ≤ Z * (8 * Z) := Nat.mul_le_mul h1 h2
  have h4 : Z * (8 * Z) = 8 * Z ^ 2 := by rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have h5 : 1 ≤ Z ^ 2 := by
    have hZ : 1 ≤ Z := by dsimp only [Z]; omega
    rw [Nat.pow_two]; exact Nat.mul_le_mul hZ hZ
  show (dagRes_to_res1_poly δ).symbolSize ≤ 10 * Z ^ 2
  omega

/-! ### Part 2C: `Res(1) → DAGRes` (Linear Line-Count Preservation) -/

/-- Extract the clause corresponding to a 1-DNF line by collecting every singleton term `[l]`. -/
def dnfToClause {n : Nat} : ResKDNF n → Clause n
  | [] => []
  | [l] :: ts => l :: dnfToClause ts
  | _ :: ts => dnfToClause ts

/-- Membership in `dnfToClause F`: `l ∈ dnfToClause F ↔ [l] ∈ F`. -/
theorem mem_dnfToClause_iff {n : Nat} {l : Lit n} :
    ∀ {F : ResKDNF n}, l ∈ dnfToClause F ↔ [l] ∈ F
  | [] => by simp [dnfToClause]
  | t :: ts => by
      cases t with
      | nil =>
          dsimp only [dnfToClause]
          rw [List.mem_cons, mem_dnfToClause_iff]
          exact ⟨Or.inr, fun h => h.elim (fun he => by cases he) id⟩
      | cons a as =>
          cases as with
          | nil =>
              dsimp only [dnfToClause]
              rw [List.mem_cons, List.mem_cons, mem_dnfToClause_iff]
              constructor
              · rintro (rfl | h)
                · exact Or.inl rfl
                · exact Or.inr h
              · rintro (he | h)
                · injection he with h1; exact Or.inl h1
                · exact Or.inr h
          | cons b bs =>
              dsimp only [dnfToClause]
              rw [List.mem_cons, mem_dnfToClause_iff]
              exact ⟨Or.inr, fun h => h.elim (fun he => by cases he) id⟩

/-- `dnfToClause (clauseToDNF c) = c`. -/
@[simp] theorem dnfToClause_clauseToDNF {n : Nat} :
    ∀ c : Clause n, dnfToClause (clauseToDNF c) = c
  | [] => rfl
  | l :: ls => by
      change l :: dnfToClause (clauseToDNF ls) = l :: ls
      rw [dnfToClause_clauseToDNF ls]

/-- `dnfToClause [] = []`. -/
@[simp] theorem dnfToClause_nil {n : Nat} : dnfToClause ([] : ResKDNF n) = [] := rfl

private theorem term_eq_singleton_of_isKDNF1 {n : Nat} {F : ResKDNF n} {t : ResKTerm n}
    (hk : isKDNF 1 F = true) (hnt : [] ∉ F) (ht : t ∈ F) :
    ∃ l : Lit n, t = [l] := by
  have hlen : t.length ≤ 1 := isKDNF_eq_true_iff.mp hk t ht
  cases t with
  | nil => exact False.elim (hnt ht)
  | cons l ls =>
      cases ls with
      | nil => exact ⟨l, rfl⟩
      | cons _ _ => simp at hlen

private theorem res1_step_to_dagStep {n : Nat} {cnf : CNF n}
    {prevR : List (ResKDNF n)} {prevD : List (Clause n)} {idxMap : List (Option Nat)}
    {s : ResKStep n}
    (hprevK : ∀ F ∈ prevR, isKDNF 1 F = true)
    (_hmapLen : idxMap.length = prevR.length)
    (hmapOk : ∀ (i : Nat) (F : ResKDNF n), prevR[i]? = some F →
      [] ∉ F → ∃ j : Nat, idxMap[i]? = some (some j) ∧ prevD[j]? = some (dnfToClause F))
    (hv : s.isValid 1 cnf prevR = true)
    (hnt : [] ∉ s.dnf) :
    ∃ d : DAGResStep n, d.clause = dnfToClause s.dnf ∧ d.isValid cnf prevD = true := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      have hc : c ∈ cnf := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).2
      refine ⟨.axiomClause c, ?_, decide_eq_true hc⟩
      simp [DAGResStep.clause, ResKStep.dnf]
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prevR[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true] at hv
          have hsub := List.all_eq_true.mp hv.2
          have hGnt : [] ∉ G := by
            intro hnil
            obtain ⟨t, htF, htsub⟩ := List.any_eq_true.mp (hsub [] hnil)
            have htnil : t = [] := by
              cases t with
              | nil => rfl
              | cons l _ =>
                  have := termSubBool_eq_true_iff.mp htsub l List.mem_cons_self
                  cases this
            subst htnil
            exact hnt htF
          obtain ⟨j, _, hjD⟩ := hmapOk idx G hget hGnt
          refine ⟨.weaken j (dnfToClause F), rfl, ?_⟩
          dsimp only [DAGResStep.isValid]
          rw [hjD, List.all_eq_true]
          intro l hl
          have hmemG : [l] ∈ G := mem_dnfToClause_iff.mp hl
          obtain ⟨t, htF, htsub⟩ := List.any_eq_true.mp (hsub [l] hmemG)
          obtain ⟨l', rfl⟩ := term_eq_singleton_of_isKDNF1 hv.1 hnt htF
          have hll : l' = l := List.mem_singleton.mp (termSubBool_eq_true_iff.mp htsub l' List.mem_cons_self)
          subst hll
          exact decide_eq_true (mem_dnfToClause_iff.mpr htF)
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prevR[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prevR[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨hFK, ht₁G₁⟩, ht₂G₂⟩, htF⟩, htl⟩, hG₁sub⟩, hG₂sub⟩ := hv
              obtain ⟨l, rfl⟩ := term_eq_singleton_of_isKDNF1 hFK hnt htF
              rcases htl l List.mem_cons_self with hl₁ | hl₂
              · have ht₁_eq : t₁ = [l] := by
                  have hlen : t₁.length ≤ 1 :=
                    isKDNF_eq_true_iff.mp (hprevK G₁ (List.mem_of_getElem? h1)) t₁ ht₁G₁
                  cases t₁ with
                  | nil => cases hl₁
                  | cons a as =>
                      cases as with
                      | nil =>
                          have := List.mem_singleton.mp hl₁
                          subst this; rfl
                      | cons _ _ => simp at hlen
                subst ht₁_eq
                have hG₁nt : [] ∉ G₁ := fun hnil => by
                  rcases hG₁sub [] hnil with he | hF
                  · cases he
                  · exact hnt hF
                obtain ⟨j₁, _, hj₁D⟩ := hmapOk i₁ G₁ h1 hG₁nt
                refine ⟨.weaken j₁ (dnfToClause F), rfl, ?_⟩
                dsimp only [DAGResStep.isValid]
                rw [hj₁D, List.all_eq_true]
                intro x hx
                rcases hG₁sub [x] (mem_dnfToClause_iff.mp hx) with he | hxF
                · injection he with hxl; subst hxl
                  exact decide_eq_true (mem_dnfToClause_iff.mpr htF)
                · exact decide_eq_true (mem_dnfToClause_iff.mpr hxF)
              · have ht₂_eq : t₂ = [l] := by
                  have hlen : t₂.length ≤ 1 :=
                    isKDNF_eq_true_iff.mp (hprevK G₂ (List.mem_of_getElem? h2)) t₂ ht₂G₂
                  cases t₂ with
                  | nil => cases hl₂
                  | cons a as =>
                      cases as with
                      | nil =>
                          have := List.mem_singleton.mp hl₂
                          subst this; rfl
                      | cons _ _ => simp at hlen
                subst ht₂_eq
                have hG₂nt : [] ∉ G₂ := fun hnil => by
                  rcases hG₂sub [] hnil with he | hF
                  · cases he
                  · exact hnt hF
                obtain ⟨j₂, _, hj₂D⟩ := hmapOk i₂ G₂ h2 hG₂nt
                refine ⟨.weaken j₂ (dnfToClause F), rfl, ?_⟩
                dsimp only [DAGResStep.isValid]
                rw [hj₂D, List.all_eq_true]
                intro x hx
                rcases hG₂sub [x] (mem_dnfToClause_iff.mp hx) with he | hxF
                · injection he with hxl; subst hxl
                  exact decide_eq_true (mem_dnfToClause_iff.mpr htF)
                · exact decide_eq_true (mem_dnfToClause_iff.mpr hxF)
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prevR[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prevR[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨_, htlen⟩, hG₁sub⟩, hG₂sub⟩ := hv
              cases t with
              | nil =>
                  have hG₂nt : [] ∉ G₂ := fun hnil => by
                    rcases hG₂sub [] hnil with ⟨_, hl, _⟩ | hF
                    · cases hl
                    · exact hnt hF
                  obtain ⟨j₂, _, hj₂D⟩ := hmapOk i₂ G₂ h2 hG₂nt
                  refine ⟨.weaken j₂ (dnfToClause F), rfl, ?_⟩
                  dsimp only [DAGResStep.isValid]
                  rw [hj₂D, List.all_eq_true]
                  intro x hx
                  rcases hG₂sub [x] (mem_dnfToClause_iff.mp hx) with ⟨_, hl, _⟩ | hxF
                  · cases hl
                  · exact decide_eq_true (mem_dnfToClause_iff.mpr hxF)
              | cons l ls =>
                  cases ls with
                  | cons _ _ => simp at htlen
                  | nil =>
                      have hG₁nt : [] ∉ G₁ := fun hnil => by
                        rcases hG₁sub [] hnil with he | hF
                        · cases he
                        · exact hnt hF
                      have hG₂nt : [] ∉ G₂ := fun hnil => by
                        rcases hG₂sub [] hnil with ⟨_, _, he⟩ | hF
                        · cases he
                        · exact hnt hF
                      obtain ⟨j₁, _, hj₁D⟩ := hmapOk i₁ G₁ h1 hG₁nt
                      obtain ⟨j₂, _, hj₂D⟩ := hmapOk i₂ G₂ h2 hG₂nt
                      by_cases hm₁ : [l] ∈ G₁
                      · by_cases hm₂ : [negLit l] ∈ G₂
                        · rcases l with ⟨v, (_ | _)⟩
                          · refine ⟨.resolve v j₂ j₁ (dnfToClause F), rfl, ?_⟩
                            dsimp only [DAGResStep.isValid]
                            rw [hj₂D, hj₁D]
                            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                              Bool.or_eq_true]
                            refine ⟨⟨⟨mem_dnfToClause_iff.mpr hm₂, mem_dnfToClause_iff.mpr hm₁⟩,
                              fun x hx => ?_⟩, fun x hx => ?_⟩
                            · rcases hG₂sub [x] (mem_dnfToClause_iff.mp hx) with ⟨u, hu, he⟩ | hxF
                              · obtain rfl := List.mem_singleton.mp hu
                                injection he with hxeq
                                exact Or.inl hxeq
                              · exact Or.inr (mem_dnfToClause_iff.mpr hxF)
                            · rcases hG₁sub [x] (mem_dnfToClause_iff.mp hx) with he | hxF
                              · injection he with hxeq
                                exact Or.inl hxeq
                              · exact Or.inr (mem_dnfToClause_iff.mpr hxF)
                          · refine ⟨.resolve v j₁ j₂ (dnfToClause F), rfl, ?_⟩
                            dsimp only [DAGResStep.isValid]
                            rw [hj₁D, hj₂D]
                            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                              Bool.or_eq_true]
                            refine ⟨⟨⟨mem_dnfToClause_iff.mpr hm₁, mem_dnfToClause_iff.mpr hm₂⟩,
                              fun x hx => ?_⟩, fun x hx => ?_⟩
                            · rcases hG₁sub [x] (mem_dnfToClause_iff.mp hx) with he | hxF
                              · injection he with hxeq
                                exact Or.inl hxeq
                              · exact Or.inr (mem_dnfToClause_iff.mpr hxF)
                            · rcases hG₂sub [x] (mem_dnfToClause_iff.mp hx) with ⟨u, hu, he⟩ | hxF
                              · obtain rfl := List.mem_singleton.mp hu
                                injection he with hxeq
                                exact Or.inl hxeq
                              · exact Or.inr (mem_dnfToClause_iff.mpr hxF)
                        · refine ⟨.weaken j₂ (dnfToClause F), rfl, ?_⟩
                          dsimp only [DAGResStep.isValid]
                          rw [hj₂D, List.all_eq_true]
                          intro x hx
                          rcases hG₂sub [x] (mem_dnfToClause_iff.mp hx) with ⟨u, hu, he⟩ | hxF
                          · obtain rfl := List.mem_singleton.mp hu
                            rw [← he] at hm₂
                            exact False.elim (hm₂ (mem_dnfToClause_iff.mp hx))
                          · exact decide_eq_true (mem_dnfToClause_iff.mpr hxF)
                      · refine ⟨.weaken j₁ (dnfToClause F), rfl, ?_⟩
                        dsimp only [DAGResStep.isValid]
                        rw [hj₁D, List.all_eq_true]
                        intro x hx
                        rcases hG₁sub [x] (mem_dnfToClause_iff.mp hx) with he | hxF
                        · rw [← he] at hm₁
                          exact False.elim (hm₁ (mem_dnfToClause_iff.mp hx))
                        · exact decide_eq_true (mem_dnfToClause_iff.mpr hxF)

private theorem dagStepsValid_append_local {n : Nat} (cnf : CNF n)
    (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, List.map_nil, List.append_nil, dagStepsValid, Bool.true_and]
  | cons s ss ih =>
      simp only [List.cons_append, List.map_cons, dagStepsValid, ih, Bool.and_assoc]
      congr 2
      rw [List.append_assoc, List.singleton_append]

private theorem res1_steps_to_dagSteps {n : Nat} (cnf : CNF n) (ss : List (ResKStep n)) :
    ∀ (prevR : List (ResKDNF n)) (prevD : List (Clause n)) (idxMap : List (Option Nat)),
      (∀ F ∈ prevR, isKDNF 1 F = true) →
      idxMap.length = prevR.length →
      (∀ (i : Nat) (F : ResKDNF n), prevR[i]? = some F →
        [] ∉ F → ∃ j : Nat, idxMap[i]? = some (some j) ∧ prevD[j]? = some (dnfToClause F)) →
      resKStepsValid 1 cnf prevR ss = true →
      ∃ ds : List (DAGResStep n),
        ds.length ≤ ss.length ∧
        dagStepsValid cnf prevD ds = true ∧
        (∀ hne : ss ≠ [], (ss.getLast hne).dnf = [] →
          ∃ hneD : ds ≠ [], (ds.getLast hneD).clause = []) := by
  induction ss with
  | nil =>
      intro _ _ _ _ _ _ _
      exact ⟨[], Nat.le_refl 0, rfl, fun hne _ => False.elim (hne rfl)⟩
  | cons s ss ih =>
      intro prevR prevD idxMap hprevK hmapLen hmapOk hv
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      have hsK : isKDNF 1 s.dnf = true := ResKStep.isKDNF_of_valid hv.1
      have hprevK' : ∀ F ∈ prevR ++ [s.dnf], isKDNF 1 F = true := fun F hF => by
        rcases List.mem_append.mp hF with h1 | h2
        · exact hprevK F h1
        · obtain rfl := List.mem_singleton.mp h2; exact hsK
      by_cases hnt : [] ∉ s.dnf
      · obtain ⟨d, hdcl, hdv⟩ := res1_step_to_dagStep hprevK hmapLen hmapOk hv.1 hnt
        have hmapOk' : ∀ (i : Nat) (F : ResKDNF n), GetElem?.getElem? (prevR ++ [s.dnf]) i = some F →
            [] ∉ F → ∃ j : Nat,
              GetElem?.getElem? (idxMap ++ [some prevD.length]) i = some (some j) ∧
              GetElem?.getElem? (prevD ++ [d.clause]) j = some (dnfToClause F) := by
          intro i F hi hFnt
          by_cases hlt : i < prevR.length
          · rw [List.getElem?_append_left hlt] at hi
            obtain ⟨j, hjM, hjD⟩ := hmapOk i F hi hFnt
            obtain ⟨hjlt, _⟩ := List.getElem?_eq_some_iff.mp hjD
            refine ⟨j, ?_, ?_⟩
            · rw [List.getElem?_append_left (by omega), hjM]
            · rw [List.getElem?_append_left hjlt, hjD]
          · obtain ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hi
            rw [List.length_append, List.length_singleton] at hlt'
            have heq : i = prevR.length := by omega
            subst heq
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
            injection hi with hFeq
            subst hFeq
            refine ⟨prevD.length, ?_, ?_⟩
            · rw [List.getElem?_append_right (by omega), hmapLen, Nat.sub_self, List.getElem?_cons_zero]
            · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, hdcl]
        obtain ⟨ds, hdsLen, hdsVal, hdsLast⟩ :=
          ih (prevR ++ [s.dnf]) (prevD ++ [d.clause]) (idxMap ++ [some prevD.length])
            hprevK' (by simp [hmapLen]) hmapOk' hv.2
        refine ⟨d :: ds, by simp; omega, ?_, fun _ hlast => ?_⟩
        · simp only [dagStepsValid, hdv, Bool.true_and, hdsVal]
        · cases ss with
          | nil =>
              have hnil : s.dnf = [] := by simpa using hlast
              have hcl0 : d.clause = [] := by rw [hdcl, hnil]; rfl
              cases ds with
              | nil => exact ⟨List.cons_ne_nil _ _, by simpa using hcl0⟩
              | cons _ _ => simp at hdsLen
          | cons s' ss' =>
              have hne' : s' :: ss' ≠ [] := List.cons_ne_nil _ _
              have hlast' : ((s' :: ss').getLast hne').dnf = [] := by
                simpa [List.getLast_cons hne'] using hlast
              obtain ⟨hneD, hlastD⟩ := hdsLast hne' hlast'
              exact ⟨List.cons_ne_nil _ _, by simpa [List.getLast_cons hneD] using hlastD⟩
      · have hmapOk' : ∀ (i : Nat) (F : ResKDNF n), GetElem?.getElem? (prevR ++ [s.dnf]) i = some F →
            [] ∉ F → ∃ j : Nat,
              GetElem?.getElem? (idxMap ++ [none]) i = some (some j) ∧
              prevD[j]? = some (dnfToClause F) := by
          intro i F hi hFnt
          by_cases hlt : i < prevR.length
          · rw [List.getElem?_append_left hlt] at hi
            obtain ⟨j, hjM, hjD⟩ := hmapOk i F hi hFnt
            exact ⟨j, by rw [List.getElem?_append_left (by omega), hjM], hjD⟩
          · obtain ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hi
            rw [List.length_append, List.length_singleton] at hlt'
            have heq : i = prevR.length := by omega
            subst heq
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
            injection hi with hFeq
            subst hFeq
            exact False.elim (hnt hFnt)
        obtain ⟨ds, hdsLen, hdsVal, hdsLast⟩ :=
          ih (prevR ++ [s.dnf]) prevD (idxMap ++ [none])
            hprevK' (by simp [hmapLen]) hmapOk' hv.2
        refine ⟨ds, by simp; omega, hdsVal, fun _ hlast => ?_⟩
        cases ss with
        | nil =>
            have hnil : s.dnf = [] := by simpa using hlast
            exact False.elim (hnt (by rw [hnil]; intro h; cases h))
        | cons s' ss' =>
            have hne' : s' :: ss' ≠ [] := List.cons_ne_nil _ _
            have hlast' : ((s' :: ss').getLast hne').dnf = [] := by
              simpa [List.getLast_cons hne'] using hlast
            exact hdsLast hne' hlast'

/-- Every `ResKProof 1 cnf` compiles to a `DAGResProof cnf` with `δ.size ≤ π.lineCount`. -/
theorem res1_to_dagRes {n : Nat} {cnf : CNF n} (π : ResKProof 1 cnf) :
    ∃ δ : DAGResProof cnf, δ.size ≤ π.lineCount := by
  obtain ⟨ds, hlen, hval, hlast⟩ :=
    res1_steps_to_dagSteps cnf π.steps [] [] [] (fun _ h => by cases h) rfl
      (fun _ _ h => by simp at h) π.valid
  obtain ⟨hneD, hlastD⟩ := hlast π.nonempty π.last_nil
  exact ⟨⟨ds, hval, hneD, hlastD⟩, hlen⟩

/-- **General DAG Resolution polynomially `p`-simulates `Res(1)` (`Res(1) ≤_p DAGRes`).** -/
theorem dagRes_p_simulates_res1 : PSimulates dagResSystem (resKSystem 1) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨δ, hδ⟩ := res1_to_dagRes π
  refine ⟨δ, ?_⟩
  have hlt := π.lineCount_lt_symbolSize
  show δ.size ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- **Exact Base Equivalence `Res(1) ≡_p DAGRes` (`[propext, Quot.sound]`):**
`Res(1)` and general DAG Resolution mutually `p`-simulate each other (and preserve line count
identically in both directions). -/
theorem res1_p_equiv_dagRes :
    PSimulates (resKSystem 1) dagResSystem ∧
    PSimulates dagResSystem (resKSystem 1) :=
  ⟨res1_p_simulates_dagRes, dagRes_p_simulates_res1⟩

/-! ## Section 3: Uniform Depth-`1` Embedding `Res(k) ≤_p AC⁰`-Frege, `TC⁰`-Frege, & Frege -/

/-- Translate a `ResKTerm n` into the depth-`1` XOR-free conjunction `⋀_{l ∈ t} litToAC02 l`. -/
def termToAC02 {n : Nat} (t : ResKTerm n) : AC02Formula n :=
  .andList (t.map litToAC02)

/-- Translate a `ResKDNF n` into the right-sided formula list `[termToAC02 t | t ∈ F]`. -/
def dnfToAC02List {n : Nat} (F : ResKDNF n) : List (AC02Formula n) :=
  F.map termToAC02

private theorem litToAC02_hasNoXor_local {n : Nat} (l : Lit n) :
    (litToAC02 l).hasNoXor = true := by
  dsimp only [litToAC02]
  cases l.sign <;> rfl

private theorem litToAC02_size_le {n : Nat} (l : Lit n) : (litToAC02 l).size ≤ 2 := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [litToAC02, AC02Formula.size]

private theorem allNoXor_eq_all_local {n : Nat} :
    ∀ fs : List (AC02Formula n),
      AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor
  | [] => rfl
  | f :: fs => by simp [AC02Formula.hasNoXor.allNoXor, allNoXor_eq_all_local fs]

private theorem maxDepth_le_iff {n : Nat} (d : Nat) :
    ∀ fs : List (AC02Formula n),
      AC02Formula.depth.maxDepth fs ≤ d ↔ ∀ f ∈ fs, f.depth ≤ d
  | [] => ⟨(fun _ _ h => by cases h), (fun _ => Nat.zero_le d)⟩
  | f :: fs => by
      dsimp only [AC02Formula.depth.maxDepth]
      rw [Nat.max_le, maxDepth_le_iff d fs]
      constructor
      · rintro ⟨h1, h2⟩ g hg
        rcases List.mem_cons.mp hg with rfl | hrest
        · exact h1
        · exact h2 g hrest
      · intro h
        exact ⟨h f List.mem_cons_self, fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem sumSize_append_local {n : Nat} :
    ∀ xs ys : List (AC02Formula n),
      AC02Formula.size.sumSize (xs ++ ys) =
        AC02Formula.size.sumSize xs + AC02Formula.size.sumSize ys
  | [], _ => by simp [AC02Formula.size.sumSize]
  | x :: xs, ys => by
      simp only [List.cons_append, AC02Formula.size.sumSize, sumSize_append_local xs ys,
        Nat.add_assoc]

/-- Every `termToAC02 t` is XOR-free. -/
theorem termToAC02_hasNoXor {n : Nat} (t : ResKTerm n) : (termToAC02 t).hasNoXor = true := by
  dsimp only [termToAC02, AC02Formula.hasNoXor]
  rw [allNoXor_eq_all_local, List.all_map, List.all_eq_true]
  intro l _
  exact litToAC02_hasNoXor_local l

/-- Every `termToAC02 t` has alternation depth `1`. -/
theorem termToAC02_depth {n : Nat} (t : ResKTerm n) : (termToAC02 t).depth = 1 := by
  dsimp only [termToAC02, AC02Formula.depth]
  have h0 : AC02Formula.depth.maxDepth (t.map litToAC02) ≤ 0 :=
    (maxDepth_le_iff 0 _).mpr fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
      rw [litToAC02_depth l]
  omega

/-- Every `termToAC02 t` has symbol size at most `2 * termSize t`. -/
theorem termToAC02_size_le {n : Nat} (t : ResKTerm n) : (termToAC02 t).size ≤ 2 * termSize t := by
  dsimp only [termToAC02, AC02Formula.size, termSize]
  have hsum : ∀ ls : List (Lit n), AC02Formula.size.sumSize (ls.map litToAC02) ≤ 2 * ls.length := by
    intro ls
    induction ls with
    | nil => exact Nat.le_refl 0
    | cons l ls ih =>
        simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
        have hl := litToAC02_size_le l
        omega
  have := hsum t
  omega

/-- Every formula in `dnfToAC02List F` is XOR-free. -/
theorem dnfToAC02List_hasNoXor {n : Nat} (F : ResKDNF n) :
    (dnfToAC02List F).all AC02Formula.hasNoXor = true := by
  rw [List.all_eq_true]
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
  exact termToAC02_hasNoXor t

/-- Maximum depth of `dnfToAC02List F` is at most `1`. -/
theorem dnfToAC02List_maxDepth_le {n : Nat} (F : ResKDNF n) :
    AC02Formula.depth.maxDepth (dnfToAC02List F) ≤ 1 :=
  (maxDepth_le_iff 1 _).mpr fun f hf => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    rw [termToAC02_depth t]

/-- Total symbol size of `dnfToAC02List F` is at most `2 * dnfSize F`. -/
theorem dnfToAC02List_sumSize_le {n : Nat} :
    ∀ F : ResKDNF n, AC02Formula.size.sumSize (dnfToAC02List F) ≤ 2 * dnfSize F
  | [] => Nat.zero_le _
  | t :: ts => by
      change (termToAC02 t).size + AC02Formula.size.sumSize (dnfToAC02List ts) ≤
        2 * (termSize t + dnfSize ts)
      have h1 := termToAC02_size_le t
      have h2 := dnfToAC02List_sumSize_le ts
      omega

private theorem clauseToAC02_size_le {n : Nat} (c : Clause n) :
    (clauseToAC02 c).size ≤ 2 * c.length + 1 := by
  dsimp only [clauseToAC02, AC02Formula.size]
  have hsum : ∀ ls : List (Lit n), AC02Formula.size.sumSize (ls.map litToAC02) ≤ 2 * ls.length := by
    intro ls
    induction ls with
    | nil => exact Nat.le_refl 0
    | cons l ls ih =>
        simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
        have hl := litToAC02_size_le l
        omega
  have := hsum c
  omega

private theorem seq_depth_le_one {n : Nat} {Γ Δ : List (AC02Formula n)}
    (hL : ∀ f ∈ Γ, f.depth ≤ 1) (hR : ∀ f ∈ Δ, f.depth ≤ 1) :
    (⟨Γ, Δ⟩ : AC0Sequent n).depth ≤ 1 := by
  dsimp only [AC0Sequent.depth]
  exact Nat.max_le.mpr ⟨(maxDepth_le_iff 1 Γ).mpr hL, (maxDepth_le_iff 1 Δ).mpr hR⟩

private theorem ac0FregeRun_mono_of_exists {n : Nat} {s1 s2 : List (AC0FregeStep n)}
    (h : ∃ ext, s2 = s1 ++ ext) {i : Nat} {S : AC0Sequent n}
    (hg : ac0FregeGet (ac0FregeRun [] s1) i = some S) :
    ac0FregeGet (ac0FregeRun [] s2) i = some S := by
  obtain ⟨ext, rfl⟩ := h
  exact ac0FregeRun_mono_get s1 ext i S hg

private theorem exists_ext_trans {α : Type} {a b c : List α}
    (h1 : ∃ e1, b = a ++ e1) (h2 : ∃ e2, c = b ++ e2) : ∃ e, c = a ++ e := by
  obtain ⟨e1, rfl⟩ := h1
  obtain ⟨e2, rfl⟩ := h2
  exact ⟨e1 ++ e2, by rw [List.append_assoc]⟩

private def AC0Derives {n : Nat} (cnf : CNF n) (d maxSz : Nat)
    (b₁ : AC0FregeBuilder cnf d maxSz) (S : AC0Sequent n) (cost : Nat) : Prop :=
  ∃ (b₂ : AC0FregeBuilder cnf d maxSz) (idx : Nat),
    (∃ ext, b₂.steps = b₁.steps ++ ext) ∧
    b₂.steps.length ≤ b₁.steps.length + cost ∧
    ac0FregeGet (ac0FregeRun [] b₂.steps) idx = some S

private def AC0DerivesAll {n : Nat} (cnf : CNF n) (d maxSz : Nat)
    (b₁ : AC0FregeBuilder cnf d maxSz) (Ss : List (AC0Sequent n)) (cost : Nat) : Prop :=
  ∃ (b₂ : AC0FregeBuilder cnf d maxSz) (idxs : List Nat),
    (∃ ext, b₂.steps = b₁.steps ++ ext) ∧
    b₂.steps.length ≤ b₁.steps.length + cost ∧
    idxs.length = Ss.length ∧
    ∀ p ∈ idxs.zip Ss, ac0FregeGet (ac0FregeRun [] b₂.steps) p.1 = some p.2

private theorem ac0Derives_step {n d maxSz : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf d maxSz) (s : AC0FregeStep n)
    (hv : s.isValid cnf (ac0FregeRun [] b.steps) = true)
    (hd : s.sequent.depth ≤ d) (hs : s.sequent.size ≤ maxSz) :
    AC0Derives cnf d maxSz b s.sequent 1 := by
  let r := b.push s hv hd hs
  refine ⟨r.1.1, r.1.2, ⟨[s], r.2.1⟩, ?_, r.2.2.2⟩
  rw [r.2.1, List.length_append, List.length_singleton]

private theorem ac0Derives_struct {n d maxSz : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf d maxSz) (i : Nat) (S : AC0Sequent n) (Γ' Δ' : List (AC02Formula n))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some S)
    (hL : ∀ φ ∈ S.lhs, φ ∈ Γ') (hR : ∀ ψ ∈ S.rhs, ψ ∈ Δ')
    (hnoL : Γ'.all AC02Formula.hasNoXor = true) (hnoR : Δ'.all AC02Formula.hasNoXor = true)
    (hd : (⟨Γ', Δ'⟩ : AC0Sequent n).depth ≤ d) (hs : (⟨Γ', Δ'⟩ : AC0Sequent n).size ≤ maxSz) :
    AC0Derives cnf d maxSz b ⟨Γ', Δ'⟩ 1 := by
  refine ac0Derives_step b (.struct i Γ' Δ') ?_ hd hs
  dsimp only [AC0FregeStep.isValid]
  dsimp only [ac0FregeGet] at hi
  rw [hi]
  simp only [Bool.and_eq_true, hnoL, hnoR, and_true]
  exact ⟨(listSubsetBool_ac0_eq_true_iff S.lhs Γ').mpr hL,
    (listSubsetBool_ac0_eq_true_iff S.rhs Δ').mpr hR⟩

private theorem ac0DerivesAll_nil {n d maxSz : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf d maxSz) :
    AC0DerivesAll cnf d maxSz b [] 0 :=
  ⟨b, [], ⟨[], (List.append_nil _).symm⟩, by simp, rfl, fun _ h => by cases h⟩

private theorem ac0DerivesAll_cons {n d maxSz : Nat} {cnf : CNF n}
    {b₁ : AC0FregeBuilder cnf d maxSz} {S : AC0Sequent n} {Ss : List (AC0Sequent n)}
    {c₁ c₂ : Nat}
    (h1 : AC0Derives cnf d maxSz b₁ S c₁)
    (h2 : ∀ b₂ : AC0FregeBuilder cnf d maxSz, (∃ ext, b₂.steps = b₁.steps ++ ext) →
      AC0DerivesAll cnf d maxSz b₂ Ss c₂) :
    AC0DerivesAll cnf d maxSz b₁ (S :: Ss) (c₁ + c₂) := by
  obtain ⟨b₂, idx, hext1, hlen1, hget1⟩ := h1
  obtain ⟨b₃, idxs, hext2, hlen2, hlenI, hall⟩ := h2 b₂ hext1
  refine ⟨b₃, idx :: idxs, exists_ext_trans hext1 hext2, by omega, by simp [hlenI], fun p hp => ?_⟩
  rw [List.zip_cons_cons] at hp
  rcases List.mem_cons.mp hp with rfl | hrest
  · exact ac0FregeRun_mono_of_exists hext2 hget1
  · exact hall p hrest

private theorem zip_map_get_iff {n : Nat} {α : Type} (f : α → AC0Sequent n)
    (tr : List (AC0Sequent n)) :
    ∀ (idxs : List Nat) (xs : List α),
      idxs.length = xs.length →
      (∀ p ∈ idxs.zip (xs.map f), ac0FregeGet tr p.1 = some p.2) →
      ∀ q ∈ idxs.zip xs, ac0FregeGet tr q.1 = some (f q.2)
  | [], [], _, _, _, hq => by cases hq
  | [], _ :: _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _ => by cases hlen
  | i :: is, x :: xs, hlen, hall, q, hq => by
      rw [List.zip_cons_cons] at hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact hall (i, f x) (by rw [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_self)
      · exact zip_map_get_iff f tr is xs (by simp at hlen; exact hlen)
          (fun p hp => hall p (by rw [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))
          q hrest

private theorem findPos_exists {n : Nat} (t : ResKTerm n) (l : Lit n) (hl : l ∈ t) :
    ∃ pos : Nat, pos < t.length ∧ (t.map litToAC02).getD pos (.const false) = litToAC02 l := by
  obtain ⟨pos, hlt, hget⟩ := List.mem_iff_getElem.mp hl
  refine ⟨pos, hlt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp [hget]

private theorem ac0Derives_termProj {n d maxSz : Nat} {cnf : CNF n} (hd1 : 1 ≤ d)
    (b : AC0FregeBuilder cnf d maxSz) (t : ResKTerm n) (l : Lit n) (hl : l ∈ t)
    (hsz : (termToAC02 t).size + 4 ≤ maxSz) :
    AC0Derives cnf d maxSz b ⟨[termToAC02 t], [litToAC02 l]⟩ 2 := by
  obtain ⟨pos, hpos_lt, hgetD_map⟩ := findPos_exists t l hl
  have h1 : AC0Derives cnf d maxSz b ⟨[litToAC02 l], [litToAC02 l]⟩ 1 :=
    ac0Derives_step b (.ax (litToAC02 l)) (litToAC02_hasNoXor_local l)
      (by
        dsimp only [AC0FregeStep.sequent]
        have := seq_depth_le_one (Γ := [litToAC02 l]) (Δ := [litToAC02 l])
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [litToAC02_depth]; omega)
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [litToAC02_depth]; omega)
        omega)
      (by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
        have := litToAC02_size_le l
        have : 1 ≤ (termToAC02 t).size := by dsimp only [termToAC02, AC02Formula.size]; omega
        omega)
  obtain ⟨b₁, idx₁, hext₁, hlen₁, hget₁⟩ := h1
  have h2 : AC0Derives cnf d maxSz b₁ ⟨[termToAC02 t], [litToAC02 l]⟩ 1 :=
    ac0Derives_step b₁ (.andL idx₁ pos (t.map litToAC02) [] [litToAC02 l])
      (by
        dsimp only [AC0FregeStep.isValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_map,
          List.all_eq_true]
        refine ⟨⟨hpos_lt, fun x _ => litToAC02_hasNoXor_local x⟩, ?_⟩
        rw [hgetD_map]; exact hget₁)
      (by
        change (⟨[termToAC02 t], [litToAC02 l]⟩ : AC0Sequent n).depth ≤ d
        have := seq_depth_le_one (Γ := [termToAC02 t]) (Δ := [litToAC02 l])
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth])
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [litToAC02_depth]; omega)
        omega)
      (by
        change (⟨[termToAC02 t], [litToAC02 l]⟩ : AC0Sequent n).size ≤ maxSz
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        have := litToAC02_size_le l; omega)
  obtain ⟨b₂, idx₂, hext₂, hlen₂, hget₂⟩ := h2
  exact ⟨b₂, idx₂, exists_ext_trans hext₁ hext₂, by omega, hget₂⟩

private theorem ac0Derives_termWeaken {n d maxSz : Nat} {cnf : CNF n} (hd1 : 1 ≤ d)
    (b : AC0FregeBuilder cnf d maxSz) (t s : ResKTerm n)
    (hsub : ∀ l ∈ s, l ∈ t)
    (hsz : (termToAC02 t).size + (termToAC02 s).size + 4 ≤ maxSz) :
    AC0Derives cnf d maxSz b ⟨[termToAC02 t], [termToAC02 s]⟩ (2 * s.length + 1) := by
  have hall : ∀ (ls : List (Lit n)), (∀ l ∈ ls, l ∈ t) →
      ∀ (b₀ : AC0FregeBuilder cnf d maxSz),
        AC0DerivesAll cnf d maxSz b₀
          ((ls.map litToAC02).map (fun φ => ⟨[termToAC02 t], [φ]⟩)) (2 * ls.length) := by
    intro ls
    induction ls with
    | nil => intro _ b₀; exact ac0DerivesAll_nil b₀
    | cons l ls ih =>
        intro hls b₀
        rw [List.map_cons, List.map_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
          Nat.add_comm (2 * ls.length) 2]
        exact ac0DerivesAll_cons
          (ac0Derives_termProj hd1 b₀ t l (hls l List.mem_cons_self) (by omega))
          (fun b' _ => ih (fun x hx => hls x (List.mem_cons_of_mem l hx)) b')
  obtain ⟨b₁, idxs, hext₁, hlen₁, hlenI, hzip⟩ := hall s hsub b
  have hlenF : idxs.length = (s.map litToAC02).length := by simpa using hlenI
  have hzip' := zip_map_get_iff (fun φ => (⟨[termToAC02 t], [φ]⟩ : AC0Sequent n))
    (ac0FregeRun [] b₁.steps) idxs (s.map litToAC02) hlenF hzip
  have hstep : AC0Derives cnf d maxSz b₁ ⟨[termToAC02 t], [termToAC02 s]⟩ 1 :=
    ac0Derives_step b₁ (.andR idxs (s.map litToAC02) [termToAC02 t] [])
      (by
        dsimp only [AC0FregeStep.isValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
          Bool.and_true, termToAC02_hasNoXor, true_and, and_true, List.all_eq_true]
        exact ⟨hlenF, hzip'⟩)
      (by
        change (⟨[termToAC02 t], [termToAC02 s]⟩ : AC0Sequent n).depth ≤ d
        have := seq_depth_le_one (Γ := [termToAC02 t]) (Δ := [termToAC02 s])
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth])
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth])
        omega)
      (by
        change (⟨[termToAC02 t], [termToAC02 s]⟩ : AC0Sequent n).size ≤ maxSz
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  obtain ⟨b₂, idx₂, hext₂, hlen₂, hget₂⟩ := hstep
  exact ⟨b₂, idx₂, exists_ext_trans hext₁ hext₂, by omega, hget₂⟩

private theorem ac0Derives_termNegLitContra {n d maxSz : Nat} {cnf : CNF n} (hd1 : 1 ≤ d)
    (b : AC0FregeBuilder cnf d maxSz) (t : ResKTerm n) (l : Lit n) (hl : l ∈ t)
    (hsz : (termToAC02 t).size + 8 ≤ maxSz) :
    AC0Derives cnf d maxSz b ⟨[termToAC02 [negLit l], termToAC02 t], []⟩ 6 := by
  obtain ⟨pos, hpos_lt, hgetD_map⟩ := findPos_exists t l hl
  let v := l.var
  obtain ⟨b₁, i₁, e₁, hl₁, hg₁⟩ := ac0Derives_step b (.ax (.var v)) rfl
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b₂, i₂, e₂, hl₂, hg₂⟩ := ac0Derives_step b₁ (.negL i₁ (.var v) [.var v] [])
    (by dsimp only [AC0FregeStep.isValid]; exact decide_eq_true hg₁)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hsub23 : ∀ φ ∈ ([.neg (.var v), .var v] : List (AC02Formula n)),
      φ ∈ [litToAC02 l, litToAC02 (negLit l)] := by
    rcases l with ⟨v', (_ | _)⟩ <;> intro φ hφ
    · simp only [negLit, litToAC02, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; exact hφ
    · simp only [negLit, litToAC02, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hφ with rfl | h'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp h'; exact List.mem_cons_self
  obtain ⟨b₃, i₃, e₃, hl₃, hg₃⟩ := ac0Derives_struct b₂ i₂ ⟨[.neg (.var v), .var v], []⟩
    [litToAC02 l, litToAC02 (negLit l)] [] hg₂ hsub23 (fun _ h => by cases h)
    (by simp [litToAC02_hasNoXor_local]) rfl
    (by
      have := seq_depth_le_one (Γ := [litToAC02 l, litToAC02 (negLit l)]) (Δ := [])
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf'
          · rw [litToAC02_depth]; omega
          · obtain rfl := List.mem_singleton.mp hf'; rw [litToAC02_depth]; omega)
        (fun _ h => by cases h)
      omega)
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
      have := litToAC02_size_le l; have := litToAC02_size_le (negLit l); omega)
  obtain ⟨b₄, i₄, e₄, hl₄, hg₄⟩ := ac0Derives_step b₃
    (.andL i₃ pos (t.map litToAC02) [litToAC02 (negLit l)] [])
    (by
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_map, List.all_eq_true]
      exact ⟨⟨hpos_lt, fun x _ => litToAC02_hasNoXor_local x⟩, by rw [hgetD_map]; exact hg₃⟩)
    (by
      change (⟨[termToAC02 t, litToAC02 (negLit l)], []⟩ : AC0Sequent n).depth ≤ d
      have := seq_depth_le_one (Γ := [termToAC02 t, litToAC02 (negLit l)]) (Δ := [])
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf'
          · rw [termToAC02_depth]
          · obtain rfl := List.mem_singleton.mp hf'; rw [litToAC02_depth]; omega)
        (fun _ h => by cases h)
      omega)
    (by
      change (⟨[termToAC02 t, litToAC02 (negLit l)], []⟩ : AC0Sequent n).size ≤ maxSz
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
      have := litToAC02_size_le (negLit l); omega)
  obtain ⟨b₅, i₅, e₅, hl₅, hg₅⟩ := ac0Derives_struct b₄ i₄
    ⟨[termToAC02 t, litToAC02 (negLit l)], []⟩ [litToAC02 (negLit l), termToAC02 t] [] hg₄
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp h'; exact List.mem_cons_self)
    (fun _ h => by cases h)
    (by simp [litToAC02_hasNoXor_local, termToAC02_hasNoXor]) rfl
    (by
      have := seq_depth_le_one (Γ := [litToAC02 (negLit l), termToAC02 t]) (Δ := [])
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf'
          · rw [litToAC02_depth]; omega
          · obtain rfl := List.mem_singleton.mp hf'; rw [termToAC02_depth])
        (fun _ h => by cases h)
      omega)
    (by
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
      have := litToAC02_size_le (negLit l); omega)
  obtain ⟨b₆, i₆, e₆, hl₆, hg₆⟩ := ac0Derives_step b₅
    (.andL i₅ 0 [litToAC02 (negLit l)] [termToAC02 t] [])
    (by
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_singleton, Nat.zero_lt_one,
        List.all_cons, List.all_nil, Bool.and_true, litToAC02_hasNoXor_local, true_and]
      exact hg₅)
    (by
      change (⟨[termToAC02 [negLit l], termToAC02 t], []⟩ : AC0Sequent n).depth ≤ d
      have := seq_depth_le_one (Γ := [termToAC02 [negLit l], termToAC02 t]) (Δ := [])
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf'
          · rw [termToAC02_depth]
          · obtain rfl := List.mem_singleton.mp hf'; rw [termToAC02_depth])
        (fun _ h => by cases h)
      omega)
    (by
      change (⟨[termToAC02 [negLit l], termToAC02 t], []⟩ : AC0Sequent n).size ≤ maxSz
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
      have ha := termToAC02_size_le [negLit l]
      dsimp only [termSize, List.length_singleton] at ha; omega)
  exact ⟨b₆, i₆,
    exists_ext_trans e₁ (exists_ext_trans e₂ (exists_ext_trans e₃
      (exists_ext_trans e₄ (exists_ext_trans e₅ e₆)))),
    by omega, hg₆⟩

private theorem ac0Derives_elimRhs {n d maxSz : Nat} {cnf : CNF n}
    (Γ Δ : List (AC02Formula n))
    (hnoL : Γ.all AC02Formula.hasNoXor = true) (hnoR : Δ.all AC02Formula.hasNoXor = true)
    (hdL : ∀ f ∈ Γ, f.depth ≤ d) (hdR : ∀ f ∈ Δ, f.depth ≤ d) :
    ∀ (xs : List (AC02Formula n)),
      xs.all AC02Formula.hasNoXor = true →
      (∀ f ∈ xs, f.depth ≤ d) →
      ∀ (b : AC0FregeBuilder cnf d maxSz) (baseIdx : Nat),
        ac0FregeGet (ac0FregeRun [] b.steps) baseIdx = some ⟨Γ, xs ++ Δ⟩ →
        ∀ (elimIdxs : List Nat),
          elimIdxs.length = xs.length →
          (∀ p ∈ elimIdxs.zip xs, ac0FregeGet (ac0FregeRun [] b.steps) p.1 = some ⟨p.2 :: Γ, Δ⟩) →
          AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize xs +
            AC02Formula.size.sumSize Δ + 1 ≤ maxSz →
          AC0Derives cnf d maxSz b ⟨Γ, Δ⟩ (2 * xs.length)
  | [], _, _, b, baseIdx, hbase, [], _, _, _ =>
      ⟨b, baseIdx, ⟨[], (List.append_nil _).symm⟩, by simp, by simpa using hbase⟩
  | [], _, _, _, _, _, _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, _, _, _, _, _, [], hlen, _, _ => by cases hlen
  | x :: xs, hnoX, hdX, b, baseIdx, hbase, ei :: eis, hlen, helim, hsz => by
      simp only [List.all_cons, Bool.and_eq_true] at hnoX
      have hx_d : x.depth ≤ d := hdX x List.mem_cons_self
      have hxs_d : ∀ f ∈ xs, f.depth ≤ d := fun f hf => hdX f (List.mem_cons_of_mem x hf)
      have hei : ac0FregeGet (ac0FregeRun [] b.steps) ei = some ⟨x :: Γ, Δ⟩ :=
        helim (ei, x) List.mem_cons_self
      obtain ⟨b₁, i₁, e₁, hl₁, hg₁⟩ := ac0Derives_struct b ei ⟨x :: Γ, Δ⟩ (x :: Γ) (xs ++ Δ) hei
        (fun φ hφ => hφ) (fun ψ hψ => List.mem_append_right xs hψ)
        (by simp [hnoX.1, hnoL]) (by rw [List.all_append, hnoX.2, hnoR]; rfl)
        (by
          dsimp only [AC0Sequent.depth]
          refine Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr fun f hf => ?_,
            (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
          · rcases List.mem_cons.mp hf with rfl | h'
            · exact hx_d
            · exact hdL f h'
          · rcases List.mem_append.mp hf with h1 | h2
            · exact hxs_d f h1
            · exact hdR f h2)
        (by
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hsz ⊢
          rw [sumSize_append_local]; omega)
      have hbase' : ac0FregeGet (ac0FregeRun [] b₁.steps) baseIdx = some ⟨Γ, x :: (xs ++ Δ)⟩ :=
        ac0FregeRun_mono_of_exists e₁ hbase
      obtain ⟨b₂, i₂, e₂, hl₂, hg₂⟩ := ac0Derives_step b₁ (.cut baseIdx i₁ x Γ (xs ++ Δ))
        (by
          dsimp only [AC0FregeStep.isValid]
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨hbase', hg₁⟩)
        (by
          dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
          refine Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr hdL,
            (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
          rcases List.mem_append.mp hf with h1 | h2
          · exact hxs_d f h1
          · exact hdR f h2)
        (by
          dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] at hsz ⊢
          rw [sumSize_append_local]; omega)
      have helim' : ∀ p ∈ eis.zip xs,
          ac0FregeGet (ac0FregeRun [] b₂.steps) p.1 = some ⟨p.2 :: Γ, Δ⟩ := fun p hp =>
        ac0FregeRun_mono_of_exists (exists_ext_trans e₁ e₂)
          (helim p (List.mem_cons_of_mem _ hp))
      obtain ⟨b₃, i₃, e₃, hl₃, hg₃⟩ := ac0Derives_elimRhs Γ Δ hnoL hnoR hdL hdR xs hnoX.2 hxs_d
        b₂ i₂ hg₂ eis (by simp at hlen; exact hlen) helim'
        (by dsimp only [AC02Formula.size.sumSize] at hsz; omega)
      exact ⟨b₃, i₃, exists_ext_trans e₁ (exists_ext_trans e₂ e₃),
        by simp only [List.length_cons]; omega, hg₃⟩

private theorem ac0Derives_cutLitFromTerm {n d maxSz : Nat} {cnf : CNF n} (hd1 : 1 ≤ d)
    (b : AC0FregeBuilder cnf d maxSz) (idxT : Nat) (t : ResKTerm n) (l : Lit n)
    (target : List (AC02Formula n))
    (hl : l ∈ t)
    (hT : ac0FregeGet (ac0FregeRun [] b.steps) idxT = some ⟨[], termToAC02 t :: target⟩)
    (htar_no : target.all AC02Formula.hasNoXor = true)
    (htar_d : ∀ f ∈ target, f.depth ≤ d)
    (hsz : (termToAC02 t).size + AC02Formula.size.sumSize target + 6 ≤ maxSz) :
    AC0Derives cnf d maxSz b ⟨[], litToAC02 l :: target⟩ 5 := by
  have hl_sz := litToAC02_size_le l
  obtain ⟨b₁, i₁, e₁, hl₁, hg₁⟩ := ac0Derives_termProj hd1 b t l hl (by omega)
  obtain ⟨b₂, i₂, e₂, hl₂, hg₂⟩ := ac0Derives_struct b₁ i₁ ⟨[termToAC02 t], [litToAC02 l]⟩
    [termToAC02 t] (litToAC02 l :: target) hg₁
    (fun φ hφ => hφ)
    (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact List.mem_cons_self)
    (by simp [termToAC02_hasNoXor])
    (by rw [List.all_cons, litToAC02_hasNoXor_local, htar_no]; rfl)
    (by
      dsimp only [AC0Sequent.depth]
      refine Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr fun f hf => ?_,
        (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
      · obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth]; exact hd1
      · rcases List.mem_cons.mp hf with rfl | hrest
        · rw [litToAC02_depth]; omega
        · exact htar_d f hrest)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hT' : ac0FregeGet (ac0FregeRun [] b₂.steps) idxT = some ⟨[], termToAC02 t :: target⟩ :=
    ac0FregeRun_mono_of_exists (exists_ext_trans e₁ e₂) hT
  obtain ⟨b₃, i₃, e₃, hl₃, hg₃⟩ := ac0Derives_struct b₂ idxT ⟨[], termToAC02 t :: target⟩
    [] (termToAC02 t :: litToAC02 l :: target) hT'
    (fun _ h => by cases h)
    (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
    rfl
    (by rw [List.all_cons, List.all_cons, termToAC02_hasNoXor,
      litToAC02_hasNoXor_local, htar_no]; rfl)
    (by
      dsimp only [AC0Sequent.depth]
      refine Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf'
      · rw [termToAC02_depth]; exact hd1
      · rcases List.mem_cons.mp hf' with rfl | hrest
        · rw [litToAC02_depth]; omega
        · exact htar_d f hrest)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hg₂' : ac0FregeGet (ac0FregeRun [] b₃.steps) i₂ =
      some ⟨[termToAC02 t], litToAC02 l :: target⟩ :=
    ac0FregeRun_mono_of_exists e₃ hg₂
  obtain ⟨b₄, i₄, e₄, hl₄, hg₄⟩ := ac0Derives_step b₃
    (.cut i₃ i₂ (termToAC02 t) [] (litToAC02 l :: target))
    (by
      dsimp only [AC0FregeStep.isValid]
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hg₃, hg₂'⟩)
    (by
      dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
      refine Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hrest
      · rw [litToAC02_depth]; omega
      · exact htar_d f hrest)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact ⟨b₄, i₄, exists_ext_trans e₁ (exists_ext_trans e₂ (exists_ext_trans e₃ e₄)),
    by omega, hg₄⟩

private theorem ac0Derives_resKStep {k n d maxSz : Nat} {cnf : CNF n} (hd1 : 1 ≤ d)
    (S : Nat) (hS_cnf : cnfSize cnf ≤ S) (hmax : 6 * S + 16 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz)
    (prevR : List (ResKDNF n)) (prevIdx : List Nat)
    (hprevSz : ∀ F ∈ prevR, dnfSize F ≤ S)
    (hprevMap : ∀ (i : Nat) (F : ResKDNF n), prevR[i]? = some F →
      ac0FregeGet (ac0FregeRun [] b.steps) (prevIdx.getD i 0) = some ⟨[], dnfToAC02List F⟩)
    (s : ResKStep n) (hv : s.isValid k cnf prevR = true) (hsSz : dnfSize s.dnf ≤ S) :
    AC0Derives cnf d maxSz b ⟨[], dnfToAC02List s.dnf⟩ (4 * S * S + 12 * S + 10) := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      have hc : c ∈ cnf := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).2
      have hcl : c.length + 1 ≤ cnfSize cnf := length_lt_cnfSize hc
      let target := dnfToAC02List (clauseToDNF c)
      have htar_no : target.all AC02Formula.hasNoXor = true := dnfToAC02List_hasNoXor _
      have htar_d : ∀ f ∈ target, f.depth ≤ d := fun f hf => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf; rw [termToAC02_depth]; exact hd1
      have htar_sz : AC02Formula.size.sumSize target ≤ 2 * S :=
        Nat.le_trans (dnfToAC02List_sumSize_le (clauseToDNF c))
          (by dsimp only [ResKStep.dnf] at hsSz; omega)
      obtain ⟨b₀, i₀, e₀, hl₀, hg₀⟩ := ac0Derives_step b (.hyp c) (decide_eq_true hc)
        (by
          dsimp only [AC0FregeStep.sequent]
          have := seq_depth_le_one (Γ := []) (Δ := [clauseToAC02 c])
            (fun _ h => by cases h)
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [clauseToAC02_depth])
          omega)
        (by
          dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
          have hcz := clauseToAC02_size_le c; omega)
      have hbranches : ∀ (ls : List (Lit n)), (∀ l ∈ ls, l ∈ c) →
          ∀ (bk : AC0FregeBuilder cnf d maxSz),
            AC0DerivesAll cnf d maxSz bk
              ((ls.map litToAC02).map (fun φ => ⟨[φ], target⟩)) (3 * ls.length) := by
        intro ls
        induction ls with
        | nil => intro _ bk; exact ac0DerivesAll_nil bk
        | cons l ls ih =>
            intro hls bk
            have hl_c : l ∈ c := hls l List.mem_cons_self
            have hone : AC0Derives cnf d maxSz bk ⟨[litToAC02 l], target⟩ 3 := by
              obtain ⟨bA, iA, eA, hlA, hgA⟩ := ac0Derives_step bk (.ax (litToAC02 l))
                (litToAC02_hasNoXor_local l)
                (by
                  dsimp only [AC0FregeStep.sequent]
                  have := seq_depth_le_one (Γ := [litToAC02 l]) (Δ := [litToAC02 l])
                    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [litToAC02_depth]; omega)
                    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [litToAC02_depth]; omega)
                  omega)
                (by
                  dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                  have := litToAC02_size_le l; omega)
              obtain ⟨bB, iB, eB, hlB, hgB⟩ := ac0Derives_step bA
                (.andR [iA] [litToAC02 l] [litToAC02 l] [])
                (by
                  dsimp only [AC0FregeStep.isValid]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_singleton,
                    List.all_cons, List.all_nil, Bool.and_true, litToAC02_hasNoXor_local,
                    List.zip_cons_cons, List.zip_nil_right, true_and, and_true]
                  exact hgA)
                (by
                  change (⟨[litToAC02 l], [termToAC02 [l]]⟩ : AC0Sequent n).depth ≤ d
                  have := seq_depth_le_one (Γ := [litToAC02 l]) (Δ := [termToAC02 [l]])
                    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [litToAC02_depth]; omega)
                    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth])
                  omega)
                (by
                  change (⟨[litToAC02 l], [termToAC02 [l]]⟩ : AC0Sequent n).size ≤ maxSz
                  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                  have h1 := litToAC02_size_le l
                  have h2 := termToAC02_size_le [l]
                  dsimp only [termSize, List.length_singleton] at h2; omega)
              obtain ⟨bC, iC, eC, hlC, hgC⟩ := ac0Derives_struct bB iB
                ⟨[litToAC02 l], [termToAC02 [l]]⟩ [litToAC02 l] target hgB
                (fun φ hφ => hφ)
                (fun ψ hψ => by
                  obtain rfl := List.mem_singleton.mp hψ
                  exact List.mem_map_of_mem (List.mem_map_of_mem hl_c))
                (by simp [litToAC02_hasNoXor_local]) htar_no
                (by
                  dsimp only [AC0Sequent.depth]
                  exact Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr fun f hf => by
                      obtain rfl := List.mem_singleton.mp hf; rw [litToAC02_depth]; omega,
                    (maxDepth_le_iff d _).mpr htar_d⟩)
                (by
                  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                  have := litToAC02_size_le l; omega)
              exact ⟨bC, iC, exists_ext_trans eA (exists_ext_trans eB eC), by omega, hgC⟩
            rw [List.map_cons, List.map_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
              Nat.add_comm (3 * ls.length) 3]
            exact ac0DerivesAll_cons hone
              (fun b' _ => ih (fun x hx => hls x (List.mem_cons_of_mem l hx)) b')
      obtain ⟨b₁, idxs, e₁, hl₁, hlenI, hzip⟩ := hbranches c (fun _ h => h) b₀
      have hlenF : idxs.length = (c.map litToAC02).length := by simpa using hlenI
      have hzip' := zip_map_get_iff (fun φ => (⟨[φ], target⟩ : AC0Sequent n))
        (ac0FregeRun [] b₁.steps) idxs (c.map litToAC02) hlenF hzip
      obtain ⟨b₂, i₂, e₂, hl₂, hg₂⟩ := ac0Derives_step b₁ (.orL idxs (c.map litToAC02) [] target)
        (by
          dsimp only [AC0FregeStep.isValid]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_nil, true_and,
            htar_no, and_true, List.all_eq_true]
          exact ⟨hlenF, hzip'⟩)
        (by
          dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
          refine Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr fun f hf => ?_,
            (maxDepth_le_iff d _).mpr htar_d⟩
          obtain rfl := List.mem_singleton.mp hf
          rw [show AC02Formula.orList (c.map litToAC02) = clauseToAC02 c from rfl,
            clauseToAC02_depth]; exact hd1)
        (by
          dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
          have hcz := clauseToAC02_size_le c; dsimp only [clauseToAC02] at hcz; omega)
      have hg₀' : ac0FregeGet (ac0FregeRun [] b₂.steps) i₀ = some ⟨[], [clauseToAC02 c]⟩ :=
        ac0FregeRun_mono_of_exists (exists_ext_trans e₁ e₂) hg₀
      obtain ⟨b₃, i₃, e₃, hl₃, hg₃⟩ := ac0Derives_struct b₂ i₀ ⟨[], [clauseToAC02 c]⟩
        [] (clauseToAC02 c :: target) hg₀'
        (fun _ h => by cases h)
        (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact List.mem_cons_self)
        rfl
        (by
          rw [List.all_cons, Bool.and_eq_true]
          refine ⟨?_, htar_no⟩
          dsimp only [clauseToAC02, AC02Formula.hasNoXor]
          rw [allNoXor_eq_all_local, List.all_map, List.all_eq_true]
          exact fun l _ => litToAC02_hasNoXor_local l)
        (by
          dsimp only [AC0Sequent.depth]
          refine Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hrest
          · rw [clauseToAC02_depth]; exact hd1
          · exact htar_d f hrest)
        (by
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have hcz := clauseToAC02_size_le c; omega)
      have hg₂' : ac0FregeGet (ac0FregeRun [] b₃.steps) i₂ = some ⟨[clauseToAC02 c], target⟩ :=
        ac0FregeRun_mono_of_exists e₃ hg₂
      obtain ⟨b₄, i₄, e₄, hl₄, hg₄⟩ := ac0Derives_step b₃
        (.cut i₃ i₂ (clauseToAC02 c) [] target)
        (by
          dsimp only [AC0FregeStep.isValid]
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨hg₃, hg₂'⟩)
        (by
          dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
          exact Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr htar_d⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      exact ⟨b₄, i₄,
        exists_ext_trans e₀ (exists_ext_trans e₁ (exists_ext_trans e₂ (exists_ext_trans e₃ e₄))),
        by omega, hg₄⟩
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prevR[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true] at hv
          have hall := List.all_eq_true.mp hv.2
          have hGSz : dnfSize G ≤ S := hprevSz G (List.mem_of_getElem? hget)
          have hjG := hprevMap idx G hget
          let target := dnfToAC02List F
          have htar_no : target.all AC02Formula.hasNoXor = true := dnfToAC02List_hasNoXor F
          have htar_d : ∀ f ∈ target, f.depth ≤ d := fun f hf => by
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf; rw [termToAC02_depth]; exact hd1
          have htar_sz : AC02Formula.size.sumSize target ≤ 2 * S :=
            Nat.le_trans (dnfToAC02List_sumSize_le F) (by dsimp only [ResKStep.dnf] at hsSz; omega)
          obtain ⟨b₀, i₀, e₀, hl₀, hg₀⟩ := ac0Derives_struct b (prevIdx.getD idx 0)
            ⟨[], dnfToAC02List G⟩ [] (dnfToAC02List G ++ target) hjG
            (fun _ h => by cases h) (fun ψ hψ => List.mem_append_left target hψ)
            rfl (by rw [List.all_append, dnfToAC02List_hasNoXor, htar_no]; rfl)
            (by
              dsimp only [AC0Sequent.depth]
              refine Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
              rcases List.mem_append.mp hf with h1 | h2
              · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h1; rw [termToAC02_depth]; exact hd1
              · exact htar_d f h2)
            (by
              dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              rw [sumSize_append_local]
              have hG2 := dnfToAC02List_sumSize_le G; omega)
          have helims : ∀ (ts : List (ResKTerm n)), (∀ t ∈ ts, t ∈ G) →
              ∀ (bk : AC0FregeBuilder cnf d maxSz),
                AC0DerivesAll cnf d maxSz bk
                  ((ts.map termToAC02).map (fun φ => ⟨[φ], target⟩)) (ts.length * (2 * S + 2)) := by
            intro ts
            induction ts with
            | nil => intro _ bk; simpa using ac0DerivesAll_nil bk
            | cons t ts ih =>
                intro hts bk
                have htG : t ∈ G := hts t List.mem_cons_self
                obtain ⟨s, hsF, hsubB⟩ := List.any_eq_true.mp (hall t htG)
                have hsub := termSubBool_eq_true_iff.mp hsubB
                have ht_sz : (termToAC02 t).size ≤ 2 * S := by
                  have h1 := termToAC02_size_le t; have h2 := termSize_lt_dnfSize htG; omega
                have hs_sz : (termToAC02 s).size ≤ 2 * S := by
                  have h1 := termToAC02_size_le s; have h2 := termSize_lt_dnfSize hsF
                  dsimp only [ResKStep.dnf] at hsSz; omega
                have hs_len : s.length ≤ S := by
                  have h2 := termSize_lt_dnfSize hsF
                  dsimp only [termSize] at h2; dsimp only [ResKStep.dnf] at hsSz; omega
                have hone : AC0Derives cnf d maxSz bk ⟨[termToAC02 t], target⟩ (2 * S + 2) := by
                  obtain ⟨bA, iA, eA, hlA, hgA⟩ :=
                    ac0Derives_termWeaken hd1 bk t s hsub (by omega)
                  obtain ⟨bB, iB, eB, hlB, hgB⟩ := ac0Derives_struct bA iA
                    ⟨[termToAC02 t], [termToAC02 s]⟩ [termToAC02 t] target hgA
                    (fun φ hφ => hφ)
                    (fun ψ hψ => by
                      obtain rfl := List.mem_singleton.mp hψ; exact List.mem_map_of_mem hsF)
                    (by simp [termToAC02_hasNoXor]) htar_no
                    (by
                      dsimp only [AC0Sequent.depth]
                      refine Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr fun f hf => ?_,
                        (maxDepth_le_iff d _).mpr htar_d⟩
                      obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth]; exact hd1)
                    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                  exact ⟨bB, iB, exists_ext_trans eA eB, by omega, hgB⟩
                rw [List.map_cons, List.map_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
                  Nat.add_comm (ts.length * (2 * S + 2)) (2 * S + 2)]
                exact ac0DerivesAll_cons hone
                  (fun b' _ => ih (fun x hx => hts x (List.mem_cons_of_mem t hx)) b')
          obtain ⟨b₁, idxs, e₁, hl₁, hlenI, hzip⟩ := helims G (fun _ h => h) b₀
          have hlenF : idxs.length = (dnfToAC02List G).length := by
            simpa [dnfToAC02List] using hlenI
          have hzip' := zip_map_get_iff (fun φ => (⟨[φ], target⟩ : AC0Sequent n))
            (ac0FregeRun [] b₁.steps) idxs (dnfToAC02List G) hlenF hzip
          have hg₀' : ac0FregeGet (ac0FregeRun [] b₁.steps) i₀ =
              some ⟨[], dnfToAC02List G ++ target⟩ :=
            ac0FregeRun_mono_of_exists e₁ hg₀
          obtain ⟨b₂, i₂, e₂, hl₂, hg₂⟩ := ac0Derives_elimRhs [] target rfl htar_no
            (fun _ h => by cases h) htar_d (dnfToAC02List G) (dnfToAC02List_hasNoXor G)
            (fun f hf => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf; rw [termToAC02_depth]; exact hd1)
            b₁ i₀ hg₀' idxs hlenF hzip'
            (by
              dsimp only [AC02Formula.size.sumSize]
              have hG2 := dnfToAC02List_sumSize_le G; omega)
          refine ⟨b₂, i₂, exists_ext_trans e₀ (exists_ext_trans e₁ e₂), ?_, hg₂⟩
          have hGlen : G.length < dnfSize G := length_lt_dnfSize G
          have hmul : G.length * (2 * S + 2) ≤ S * (2 * S + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          have hSS : S * (2 * S + 2) = 2 * (S * S) + 2 * S := by ring
          have h4SS : 4 * S * S = 4 * (S * S) := Nat.mul_assoc 4 S S
          simp only [dnfToAC02List, List.length_map] at hl₂
          omega
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prevR[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prevR[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨_, ht₁G₁⟩, ht₂G₂⟩, htF⟩, htl⟩, hG₁sub⟩, hG₂sub⟩ := hv
              have hG₁Sz : dnfSize G₁ ≤ S := hprevSz G₁ (List.mem_of_getElem? h1)
              have hG₂Sz : dnfSize G₂ ≤ S := hprevSz G₂ (List.mem_of_getElem? h2)
              have hj₁ := hprevMap i₁ G₁ h1
              have hj₂ := hprevMap i₂ G₂ h2
              let target := dnfToAC02List F
              have htar_no : target.all AC02Formula.hasNoXor = true := dnfToAC02List_hasNoXor F
              have htar_d : ∀ f ∈ target, f.depth ≤ d := fun f hf => by
                obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; rw [termToAC02_depth]; exact hd1
              have htar_sz : AC02Formula.size.sumSize target ≤ 2 * S :=
                Nat.le_trans (dnfToAC02List_sumSize_le F) (by dsimp only [ResKStep.dnf] at hsSz; omega)
              have ht₁_sz : (termToAC02 t₁).size ≤ 2 * S := by
                have hA := termToAC02_size_le t₁; have hB := termSize_lt_dnfSize ht₁G₁; omega
              have ht₂_sz : (termToAC02 t₂).size ≤ 2 * S := by
                have hA := termToAC02_size_le t₂; have hB := termSize_lt_dnfSize ht₂G₂; omega
              have ht_len : t.length ≤ S := by
                have hB := termSize_lt_dnfSize htF
                dsimp only [termSize] at hB; dsimp only [ResKStep.dnf] at hsSz; omega
              have ht_sz : (termToAC02 t).size ≤ 2 * S := by
                have hA := termToAC02_size_le t; have hB := termSize_lt_dnfSize htF
                dsimp only [ResKStep.dnf] at hsSz; omega
              obtain ⟨b₁, k₁, e₁, hl₁, hg₁⟩ := ac0Derives_struct b (prevIdx.getD i₁ 0)
                ⟨[], dnfToAC02List G₁⟩ [] (termToAC02 t₁ :: target) hj₁
                (fun _ h => by cases h)
                (fun ψ hψ => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hψ
                  rcases hG₁sub s hs with rfl | hsF
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hsF))
                rfl (by rw [List.all_cons, termToAC02_hasNoXor, htar_no]; rfl)
                (by
                  dsimp only [AC0Sequent.depth]
                  refine Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
                  rcases List.mem_cons.mp hf with rfl | hrest
                  · rw [termToAC02_depth]; exact hd1
                  · exact htar_d f hrest)
                (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
              have hj₂' : ac0FregeGet (ac0FregeRun [] b₁.steps) (prevIdx.getD i₂ 0) =
                  some ⟨[], dnfToAC02List G₂⟩ :=
                ac0FregeRun_mono_of_exists e₁ hj₂
              obtain ⟨b₂, k₂, e₂, hl₂, hg₂⟩ := ac0Derives_struct b₁ (prevIdx.getD i₂ 0)
                ⟨[], dnfToAC02List G₂⟩ [] (termToAC02 t₂ :: target) hj₂'
                (fun _ h => by cases h)
                (fun ψ hψ => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hψ
                  rcases hG₂sub s hs with rfl | hsF
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hsF))
                rfl (by rw [List.all_cons, termToAC02_hasNoXor, htar_no]; rfl)
                (by
                  dsimp only [AC0Sequent.depth]
                  refine Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
                  rcases List.mem_cons.mp hf with rfl | hrest
                  · rw [termToAC02_depth]; exact hd1
                  · exact htar_d f hrest)
                (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
              have hg₁' : ac0FregeGet (ac0FregeRun [] b₂.steps) k₁ =
                  some ⟨[], termToAC02 t₁ :: target⟩ :=
                ac0FregeRun_mono_of_exists e₂ hg₁
              have hgoals : ∀ (ls : List (Lit n)), (∀ l ∈ ls, l ∈ t₁ ∨ l ∈ t₂) →
                  ∀ (bk : AC0FregeBuilder cnf d maxSz), (∃ ext, bk.steps = b₂.steps ++ ext) →
                    AC0DerivesAll cnf d maxSz bk
                      ((ls.map litToAC02).map (fun φ => ⟨[], φ :: target⟩)) (5 * ls.length) := by
                intro ls
                induction ls with
                | nil => intro _ bk _; exact ac0DerivesAll_nil bk
                | cons l ls ih =>
                    intro hls bk hextk
                    have hbk1 := ac0FregeRun_mono_of_exists hextk hg₁'
                    have hbk2 := ac0FregeRun_mono_of_exists hextk hg₂
                    have hone : AC0Derives cnf d maxSz bk ⟨[], litToAC02 l :: target⟩ 5 := by
                      rcases hls l List.mem_cons_self with hlA | hlB
                      · exact ac0Derives_cutLitFromTerm hd1 bk k₁ t₁ l target hlA hbk1
                          htar_no htar_d (by omega)
                      · exact ac0Derives_cutLitFromTerm hd1 bk k₂ t₂ l target hlB hbk2
                          htar_no htar_d (by omega)
                    rw [List.map_cons, List.map_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
                      Nat.add_comm (5 * ls.length) 5]
                    exact ac0DerivesAll_cons hone
                      (fun b' hext' => ih (fun x hx => hls x (List.mem_cons_of_mem l hx)) b'
                        (exists_ext_trans hextk hext'))
              obtain ⟨b₃, idxs, e₃, hl₃, hlenI, hzip⟩ :=
                hgoals t htl b₂ ⟨[], (List.append_nil _).symm⟩
              have hlenF : idxs.length = (t.map litToAC02).length := by simpa using hlenI
              have hzip' := zip_map_get_iff (fun φ => (⟨[], φ :: target⟩ : AC0Sequent n))
                (ac0FregeRun [] b₃.steps) idxs (t.map litToAC02) hlenF hzip
              obtain ⟨b₄, k₄, e₄, hl₄, hg₄⟩ := ac0Derives_step b₃
                (.andR idxs (t.map litToAC02) [] target)
                (by
                  dsimp only [AC0FregeStep.isValid]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_nil, true_and,
                    htar_no, and_true, List.all_eq_true]
                  exact ⟨hlenF, hzip'⟩)
                (by
                  change (⟨[], termToAC02 t :: target⟩ : AC0Sequent n).depth ≤ d
                  dsimp only [AC0Sequent.depth]
                  refine Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
                  rcases List.mem_cons.mp hf with rfl | hrest
                  · rw [termToAC02_depth]; exact hd1
                  · exact htar_d f hrest)
                (by
                  change (⟨[], termToAC02 t :: target⟩ : AC0Sequent n).size ≤ maxSz
                  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
              obtain ⟨b₅, k₅, e₅, hl₅, hg₅⟩ := ac0Derives_struct b₄ k₄
                ⟨[], termToAC02 t :: target⟩ [] target hg₄
                (fun _ h => by cases h)
                (fun ψ hψ => by
                  rcases List.mem_cons.mp hψ with rfl | hrest
                  · exact List.mem_map_of_mem htF
                  · exact hrest)
                rfl htar_no
                (by
                  dsimp only [AC0Sequent.depth]
                  exact Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr htar_d⟩)
                (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
              exact ⟨b₅, k₅,
                exists_ext_trans e₁ (exists_ext_trans e₂ (exists_ext_trans e₃
                  (exists_ext_trans e₄ e₅))),
                by omega, hg₅⟩
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prevR[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prevR[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨_, _⟩, hG₁sub⟩, hG₂sub⟩ := hv
              have hG₁Sz : dnfSize G₁ ≤ S := hprevSz G₁ (List.mem_of_getElem? h1)
              have hG₂Sz : dnfSize G₂ ≤ S := hprevSz G₂ (List.mem_of_getElem? h2)
              have hj₁ := hprevMap i₁ G₁ h1
              have hj₂ := hprevMap i₂ G₂ h2
              let target := dnfToAC02List F
              have htar_no : target.all AC02Formula.hasNoXor = true := dnfToAC02List_hasNoXor F
              have htar_d : ∀ f ∈ target, f.depth ≤ d := fun f hf => by
                obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; rw [termToAC02_depth]; exact hd1
              have htar_sz : AC02Formula.size.sumSize target ≤ 2 * S :=
                Nat.le_trans (dnfToAC02List_sumSize_le F) (by dsimp only [ResKStep.dnf] at hsSz; omega)
              by_cases htG₁ : t ∈ G₁
              · have ht_sz : (termToAC02 t).size ≤ 2 * S := by
                  have hA := termToAC02_size_le t; have hB := termSize_lt_dnfSize htG₁; omega
                obtain ⟨b₁, k₁, e₁, hl₁, hg₁⟩ := ac0Derives_struct b (prevIdx.getD i₁ 0)
                  ⟨[], dnfToAC02List G₁⟩ [] (termToAC02 t :: target) hj₁
                  (fun _ h => by cases h)
                  (fun ψ hψ => by
                    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hψ
                    rcases hG₁sub s hs with rfl | hsF
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hsF))
                  rfl (by rw [List.all_cons, termToAC02_hasNoXor, htar_no]; rfl)
                  (by
                    dsimp only [AC0Sequent.depth]
                    refine Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
                    rcases List.mem_cons.mp hf with rfl | hrest
                    · rw [termToAC02_depth]; exact hd1
                    · exact htar_d f hrest)
                  (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                have hj₂' : ac0FregeGet (ac0FregeRun [] b₁.steps) (prevIdx.getD i₂ 0) =
                    some ⟨[], dnfToAC02List G₂⟩ :=
                  ac0FregeRun_mono_of_exists e₁ hj₂
                obtain ⟨b₂, k₂, e₂, hl₂, hg₂⟩ := ac0Derives_struct b₁ (prevIdx.getD i₂ 0)
                  ⟨[], dnfToAC02List G₂⟩ [termToAC02 t] (dnfToAC02List G₂ ++ target) hj₂'
                  (fun _ h => by cases h) (fun ψ hψ => List.mem_append_left target hψ)
                  (by simp [termToAC02_hasNoXor])
                  (by rw [List.all_append, dnfToAC02List_hasNoXor, htar_no]; rfl)
                  (by
                    dsimp only [AC0Sequent.depth]
                    refine Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr fun f hf => ?_,
                      (maxDepth_le_iff d _).mpr fun f hf => ?_⟩
                    · obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth]; exact hd1
                    · rcases List.mem_append.mp hf with hA | hB
                      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hA; rw [termToAC02_depth]; exact hd1
                      · exact htar_d f hB)
                  (by
                    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                    rw [sumSize_append_local]
                    have hG₂2 := dnfToAC02List_sumSize_le G₂; omega)
                have helims : ∀ (ts : List (ResKTerm n)), (∀ s ∈ ts, s ∈ G₂) →
                    ∀ (bk : AC0FregeBuilder cnf d maxSz),
                      AC0DerivesAll cnf d maxSz bk
                        ((ts.map termToAC02).map (fun φ => ⟨[φ, termToAC02 t], target⟩))
                        (7 * ts.length) := by
                  intro ts
                  induction ts with
                  | nil => intro _ bk; exact ac0DerivesAll_nil bk
                  | cons s ts ih =>
                      intro hts bk
                      have hsG₂ : s ∈ G₂ := hts s List.mem_cons_self
                      have hs_sz : (termToAC02 s).size ≤ 2 * S := by
                        have hA := termToAC02_size_le s; have hB := termSize_lt_dnfSize hsG₂; omega
                      have hone : AC0Derives cnf d maxSz bk ⟨[termToAC02 s, termToAC02 t], target⟩ 7 := by
                        rcases hG₂sub s hsG₂ with ⟨l, hlt, rfl⟩ | hsF
                        · obtain ⟨bA, iA, eA, hlA, hgA⟩ :=
                            ac0Derives_termNegLitContra hd1 bk t l hlt (by omega)
                          obtain ⟨bB, iB, eB, hlB, hgB⟩ := ac0Derives_struct bA iA
                            ⟨[termToAC02 [negLit l], termToAC02 t], []⟩
                            [termToAC02 [negLit l], termToAC02 t] target hgA
                            (fun φ hφ => hφ) (fun _ h => by cases h)
                            (by simp [termToAC02_hasNoXor]) htar_no
                            (by
                              dsimp only [AC0Sequent.depth]
                              refine Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr fun f hf => ?_,
                                (maxDepth_le_iff d _).mpr htar_d⟩
                              rcases List.mem_cons.mp hf with rfl | hf'
                              · rw [termToAC02_depth]; exact hd1
                              · obtain rfl := List.mem_singleton.mp hf'; rw [termToAC02_depth]; exact hd1)
                            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                          exact ⟨bB, iB, exists_ext_trans eA eB, by omega, hgB⟩
                        · obtain ⟨bA, iA, eA, hlA, hgA⟩ := ac0Derives_step bk (.ax (termToAC02 s))
                            (termToAC02_hasNoXor s)
                            (by
                              dsimp only [AC0FregeStep.sequent]
                              have := seq_depth_le_one (Γ := [termToAC02 s]) (Δ := [termToAC02 s])
                                (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth])
                                (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth])
                              omega)
                            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                          obtain ⟨bB, iB, eB, hlB, hgB⟩ := ac0Derives_struct bA iA
                            ⟨[termToAC02 s], [termToAC02 s]⟩ [termToAC02 s, termToAC02 t] target hgA
                            (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact List.mem_cons_self)
                            (fun ψ hψ => by
                              obtain rfl := List.mem_singleton.mp hψ; exact List.mem_map_of_mem hsF)
                            (by simp [termToAC02_hasNoXor]) htar_no
                            (by
                              dsimp only [AC0Sequent.depth]
                              refine Nat.max_le.mpr ⟨(maxDepth_le_iff d _).mpr fun f hf => ?_,
                                (maxDepth_le_iff d _).mpr htar_d⟩
                              rcases List.mem_cons.mp hf with rfl | hf'
                              · rw [termToAC02_depth]; exact hd1
                              · obtain rfl := List.mem_singleton.mp hf'; rw [termToAC02_depth]; exact hd1)
                            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                          exact ⟨bB, iB, exists_ext_trans eA eB, by omega, hgB⟩
                      rw [List.map_cons, List.map_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
                        Nat.add_comm (7 * ts.length) 7]
                      exact ac0DerivesAll_cons hone
                        (fun b' _ => ih (fun x hx => hts x (List.mem_cons_of_mem s hx)) b')
                obtain ⟨b₃, idxs, e₃, hl₃, hlenI, hzip⟩ := helims G₂ (fun _ h => h) b₂
                have hlenF : idxs.length = (dnfToAC02List G₂).length := by
                  simpa [dnfToAC02List] using hlenI
                have hzip' := zip_map_get_iff (fun φ => (⟨[φ, termToAC02 t], target⟩ : AC0Sequent n))
                  (ac0FregeRun [] b₃.steps) idxs (dnfToAC02List G₂) hlenF hzip
                have hg₂' : ac0FregeGet (ac0FregeRun [] b₃.steps) k₂ =
                    some ⟨[termToAC02 t], dnfToAC02List G₂ ++ target⟩ :=
                  ac0FregeRun_mono_of_exists e₃ hg₂
                obtain ⟨b₄, k₄, e₄, hl₄, hg₄⟩ := ac0Derives_elimRhs [termToAC02 t] target
                  (by simp [termToAC02_hasNoXor]) htar_no
                  (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [termToAC02_depth]; exact hd1)
                  htar_d (dnfToAC02List G₂) (dnfToAC02List_hasNoXor G₂)
                  (fun f hf => by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; rw [termToAC02_depth]; exact hd1)
                  b₃ k₂ hg₂' idxs hlenF hzip'
                  (by
                    dsimp only [AC02Formula.size.sumSize]
                    have hG₂2 := dnfToAC02List_sumSize_le G₂; omega)
                have hg₁' : ac0FregeGet (ac0FregeRun [] b₄.steps) k₁ =
                    some ⟨[], termToAC02 t :: target⟩ :=
                  ac0FregeRun_mono_of_exists
                    (exists_ext_trans e₂ (exists_ext_trans e₃ e₄)) hg₁
                obtain ⟨b₅, k₅, e₅, hl₅, hg₅⟩ := ac0Derives_step b₄
                  (.cut k₁ k₄ (termToAC02 t) [] target)
                  (by
                    dsimp only [AC0FregeStep.isValid]
                    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                    exact ⟨hg₁', hg₄⟩)
                  (by
                    dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
                    exact Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr htar_d⟩)
                  (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                refine ⟨b₅, k₅,
                  exists_ext_trans e₁ (exists_ext_trans e₂ (exists_ext_trans e₃
                    (exists_ext_trans e₄ e₅))),
                  ?_, hg₅⟩
                have hG₂len : G₂.length < dnfSize G₂ := length_lt_dnfSize G₂
                simp only [dnfToAC02List, List.length_map] at hl₄
                omega
              · obtain ⟨b₁, k₁, e₁, hl₁, hg₁⟩ := ac0Derives_struct b (prevIdx.getD i₁ 0)
                  ⟨[], dnfToAC02List G₁⟩ [] target hj₁
                  (fun _ h => by cases h)
                  (fun ψ hψ => by
                    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hψ
                    rcases hG₁sub s hs with rfl | hsF
                    · exact False.elim (htG₁ hs)
                    · exact List.mem_map_of_mem hsF)
                  rfl htar_no
                  (by
                    dsimp only [AC0Sequent.depth]
                    exact Nat.max_le.mpr ⟨Nat.zero_le d, (maxDepth_le_iff d _).mpr htar_d⟩)
                  (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                exact ⟨b₁, k₁, e₁, by omega, hg₁⟩

private theorem ac0Derives_resKSteps {k n d maxSz : Nat} {cnf : CNF n} (hd1 : 1 ≤ d)
    (S : Nat) (hS_cnf : cnfSize cnf ≤ S) (hmax : 6 * S + 16 ≤ maxSz) :
    ∀ (ss : List (ResKStep n)) (b : AC0FregeBuilder cnf d maxSz)
      (prevR : List (ResKDNF n)) (prevIdx : List Nat),
      prevIdx.length = prevR.length →
      (∀ F ∈ prevR, dnfSize F ≤ S) →
      (∀ (i : Nat) (F : ResKDNF n), prevR[i]? = some F →
        ac0FregeGet (ac0FregeRun [] b.steps) (prevIdx.getD i 0) = some ⟨[], dnfToAC02List F⟩) →
      resKStepsValid k cnf prevR ss = true →
      (∀ s ∈ ss, dnfSize s.dnf ≤ S) →
      ∀ hne : ss ≠ [],
        AC0Derives cnf d maxSz b ⟨[], dnfToAC02List (ss.getLast hne).dnf⟩
          (ss.length * (4 * S * S + 12 * S + 10))
  | [], _, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | [s], b, prevR, prevIdx, _, hprevSz, hprevMap, hv, hssSz, _ => by
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      have h1 := ac0Derives_resKStep hd1 S hS_cnf hmax b prevR prevIdx hprevSz hprevMap s hv.1
        (hssSz s List.mem_cons_self)
      simpa using h1
  | s :: s' :: ss, b, prevR, prevIdx, hprevLen, hprevSz, hprevMap, hv, hssSz, _ => by
      obtain ⟨hv1, hv2⟩ := (Bool.and_eq_true _ _).mp hv
      have hsSz : dnfSize s.dnf ≤ S := hssSz s List.mem_cons_self
      obtain ⟨b₁, j₁, e₁, hl₁, hg₁⟩ :=
        ac0Derives_resKStep hd1 S hS_cnf hmax b prevR prevIdx hprevSz hprevMap s hv1 hsSz
      have hprevSz' : ∀ F ∈ prevR ++ [s.dnf], dnfSize F ≤ S := fun F hF => by
        rcases List.mem_append.mp hF with h1 | h2
        · exact hprevSz F h1
        · obtain rfl := List.mem_singleton.mp h2; exact hsSz
      have hprevMap' : ∀ (i : Nat) (F : ResKDNF n),
          GetElem?.getElem? (prevR ++ [s.dnf]) i = some F →
          ac0FregeGet (ac0FregeRun [] b₁.steps) ((prevIdx ++ [j₁]).getD i 0) =
            some ⟨[], dnfToAC02List F⟩ := by
        intro i F hi
        by_cases hlt : i < prevR.length
        · rw [List.getElem?_append_left hlt] at hi
          have hgetD : (prevIdx ++ [j₁]).getD i 0 = prevIdx.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rw [hgetD]
          exact ac0FregeRun_mono_of_exists e₁ (hprevMap i F hi)
        · obtain ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hi
          rw [List.length_append, List.length_singleton] at hlt'
          have heq : i = prevR.length := by omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
          injection hi with hFeq
          subst hFeq
          have hgetD : (prevIdx ++ [j₁]).getD prevR.length 0 = j₁ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hprevLen, Nat.sub_self, List.getElem?_cons_zero]; rfl
          rw [hgetD]
          exact hg₁
      have hne' : s' :: ss ≠ [] := List.cons_ne_nil _ _
      obtain ⟨b₂, j₂, e₂, hl₂, hg₂⟩ :=
        ac0Derives_resKSteps hd1 S hS_cnf hmax (s' :: ss) b₁ (prevR ++ [s.dnf])
          (prevIdx ++ [j₁]) (by simp [hprevLen]) hprevSz' hprevMap' hv2
          (fun x hx => hssSz x (List.mem_cons_of_mem s hx)) hne'
      refine ⟨b₂, j₂, exists_ext_trans e₁ e₂, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hl₂ ⊢
        omega
      · simpa [List.getLast_cons hne'] using hg₂

/-- **Uniform Depth-`1` Compilation of `Res(k)` into Pure `AC⁰`-Frege (`[propext, Quot.sound]`):**
For every `k : Nat`, every `d ≥ 1`, and every `π : ResKProof k cnf`, there exists a pure
depth-`d` `AC⁰`-Frege refutation `π' : AC0FregeRefutation cnf d` whose symbol size is bounded
uniformly (independently of `k`) by `200 * (π.symbolSize + cnfSize cnf + 2) ^ 4`. -/
theorem resK_to_ac0Frege {k n d : Nat} {cnf : CNF n} (hd : 1 ≤ d) (π : ResKProof k cnf) :
    ∃ π' : AC0FregeRefutation cnf d,
      π'.symbolSize ≤ 200 * (π.symbolSize + cnfSize cnf + 2) ^ 4 := by
  let S := π.symbolSize + cnfSize cnf
  let maxSz := 6 * S + 16
  have hS_cnf : cnfSize cnf ≤ S := Nat.le_add_left _ _
  have h2S : 2 ≤ S := by have := π.two_le_symbolSize; dsimp only [S]; omega
  have hssSz : ∀ s ∈ π.steps, dnfSize s.dnf ≤ S := fun s hs => by
    have h1 := dnfSize_le_resKStepsSymbolSize hs
    dsimp only [S, ResKProof.symbolSize]; omega
  let b0 := AC0FregeBuilder.empty cnf d maxSz
  obtain ⟨b₁, jLast, _, hlen₁, hjLast⟩ :=
    ac0Derives_resKSteps hd S hS_cnf (Nat.le_refl maxSz) π.steps b0 [] [] rfl
      (fun _ h => by cases h) (fun _ _ h => by simp at h) π.valid hssSz π.nonempty
  rw [π.last_nil] at hjLast
  have hjNil : ac0FregeGet (ac0FregeRun [] b₁.steps) jLast = some ⟨[], []⟩ := by
    simpa [dnfToAC02List] using hjLast
  have hv_fin : (AC0FregeStep.struct jLast [] []).isValid cnf (ac0FregeRun [] b₁.steps) = true := by
    dsimp only [AC0FregeStep.isValid]
    dsimp only [ac0FregeGet] at hjNil
    rw [hjNil]; rfl
  let rf := b₁.push (.struct jLast [] []) hv_fin (Nat.zero_le d)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, maxSz]; omega)
  have hne : rf.1.1.steps ≠ [] := by
    rw [rf.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hrf_len_eq : rf.1.1.steps.length = b₁.steps.length + 1 := by
    rw [rf.2.1, List.length_append, List.length_singleton]
  have hlast : ac0FregeGet (ac0FregeRun [] rf.1.1.steps) (rf.1.1.steps.length - 1) = some ⟨[], []⟩ := by
    have hidx : rf.1.1.steps.length - 1 = rf.1.2 := by
      rw [hrf_len_eq, rf.2.2.1]; omega
    rw [hidx]; exact rf.2.2.2
  let π' : AC0FregeRefutation cnf d := rf.1.1.toDerivation hne hlast
  refine ⟨π', ?_⟩
  have hsym := rf.1.1.toDerivation_symbolSize_le hne hlast
  let Z := π.symbolSize + cnfSize cnf + 2
  have hSZ : S ≤ Z := by dsimp only [S, Z]; omega
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hlen_pi : π.steps.length ≤ Z := by
    have h1 := π.lineCount_lt_symbolSize
    dsimp only [ResKProof.lineCount, Z] at h1 ⊢; omega
  have hb₁_len : b₁.steps.length ≤ Z * (4 * Z * Z + 12 * Z + 10) := by
    have h0 : b₁.steps.length ≤ π.steps.length * (4 * S * S + 12 * S + 10) := by
      simpa [b0, AC0FregeBuilder.empty] using hlen₁
    refine Nat.le_trans h0 (Nat.mul_le_mul hlen_pi ?_)
    have hmul : 4 * S * S ≤ 4 * Z * Z :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hSZ) hSZ
    omega
  have hrf_len : rf.1.1.steps.length ≤ 27 * Z ^ 3 := by
    have h1 : 12 * Z ≤ 12 * (Z * Z) := Nat.mul_le_mul_left 12 (Nat.le_mul_of_pos_right Z hZ1)
    have h2 : 10 ≤ 10 * (Z * Z) := by
      have : 1 ≤ Z * Z := Nat.mul_le_mul hZ1 hZ1
      omega
    have h3 : 4 * Z * Z + 12 * Z + 10 ≤ 26 * (Z * Z) := by
      have : 4 * Z * Z = 4 * (Z * Z) := Nat.mul_assoc 4 Z Z
      omega
    have h4 : Z * (4 * Z * Z + 12 * Z + 10) ≤ Z * (26 * (Z * Z)) := Nat.mul_le_mul_left Z h3
    have h5 : Z * (26 * (Z * Z)) = 26 * Z ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
    have h6 : 1 ≤ Z ^ 3 := Nat.one_le_pow 3 Z hZ1
    omega
  have hmax_le : maxSz ≤ 7 * Z := by
    dsimp only [maxSz, S, Z]; omega
  have hprod : rf.1.1.steps.length * maxSz ≤ (27 * Z ^ 3) * (7 * Z) :=
    Nat.mul_le_mul hrf_len hmax_le
  have heq : (27 * Z ^ 3) * (7 * Z) = 189 * Z ^ 4 := by
    calc (27 * Z ^ 3) * (7 * Z) = (27 * 7) * (Z ^ 3 * Z) := by ac_rfl
      _ = 189 * Z ^ 4 := by rw [← Nat.pow_succ]
  have h1Z4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z hZ1
  change π'.symbolSize ≤ 200 * Z ^ 4
  dsimp only [π']
  omega

/-- **Depth-`d` `AC⁰`-Frege (`d ≥ 1`) `p`-simulates `Res(k)` for every `k` (`Res(k) ≤_p AC⁰`-Frege):**
uniform polynomial simulation (`c = 200, deg = 4`). -/
theorem resK_p_simulates_in_ac0Frege (k d : Nat) (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) (resKSystem k) := by
  refine ⟨200, 4, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := resK_to_ac0Frege hd π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  exact Nat.mul_le_mul_left 200
    (Nat.pow_le_pow_left
      (show π.symbolSize + cnfSize cnf + 2 ≤ π.symbolSize + cnfSize cnf + n + 2 by omega) 4)

/-- **Depth-`d` `TC⁰`-Frege (`d ≥ 1`) `p`-simulates `Res(k)` for every `k`.** -/
theorem resK_p_simulates_in_tc0Frege (k d : Nat) (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) (resKSystem k) :=
  PSimulates.trans (tc0_frege_p_simulates_ac0_frege d) (resK_p_simulates_in_ac0Frege k d hd)

/-- **Unrestricted Frege (`PK`) `p`-simulates `Res(k)` for every `k`.** -/
theorem resK_p_simulates_in_frege (k : Nat) :
    PSimulates pkFregeSystem (resKSystem k) :=
  PSimulates.trans (frege_p_simulates_ac0_frege 1) (resK_p_simulates_in_ac0Frege k 1 (Nat.le_refl 1))

end PNP.ResKCoreAndHierarchy
