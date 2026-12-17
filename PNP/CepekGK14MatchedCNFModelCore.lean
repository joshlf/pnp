/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MakinoOno12HornIntExtCore
import PNP.BussK14StoneAndResSystemsCore

/-!
# Matched CNF Model, Regular Tree Resolution, and Hall's Theorem (`Čepek–Gurský–Kučera 2014`)

Zero-Mathlib (`ml = 0`) foundation for Ondřej Čepek, Štefan Gurský, and Petr Kučera,
*"On Minimum Representations of Matched Formulas"* (*Journal of Artificial Intelligence Research*
**51**, pp. 707–723, 2014, `doi:10.1613/jair.4517`; extended abstract *IJCAI 2017*,
`doi:10.24963/ijcai.2017/706`), anchored over `PNP.MakinoOno12HornIntExtCore` and
`PNP.BussK14StoneAndResSystemsCore`.

## Main Components

1. **Boolean Functions, Non-Tautological Clauses, Prime Implicates, and Partial Assignments
   (`Section 1`):**
   - `BoolFunc n`, `cnfEquiv`, `cnfRep`, clause equivalence `clauseEqv`, subsumption
     `clauseSubsumes`, canonical clauses, finite enumeration `allWFClauses n`, prime
     implicates `IsPrimeImplicate`, `IsPrimeCNF`, `IsIrredundantCNF`, `IsClauseMinimumCNF`,
     and partial assignment reduction `PartialAssign.applyCNF` (`φ(t)`).
2. **Resolution, `BussK14` Bridge, and Regular Tree-Like Resolution (`Lemma 2.1`, `Section 2`):**
   - Conflict-free resolution `CanResolve` / `resolveClause`, indexed regular tree-like
     resolution `IdxResTree m n`, direct bridge to `PNP.BussK14.ResTree` (`IsRegRTL`), and
     constructive completeness `lemma2_1_regTreeRes_of_implicate` / `lemma2_1_prime_implicate`.
3. **Matched CNF Model, Trivial Satisfiability, and Closure Basics (`Section 3`):**
   - Indexed and list-based matched CNFs (`IsMatchedICNF`, `IsMatchedCNF`), trivial
     satisfiability via matching (`isMatchedCNF_sat`), sub-CNF / restriction closure,
     matching decidability, and clause-index update helpers (`Theorem 2.11` Hall's
     Theorem follows in `CepekGK14AutarkyAndReductionsCore`).
-/

set_option autoImplicit false

namespace PNP.CepekGK14

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: Boolean Functions, Clauses, Prime Implicates, and Partial Assignments -/

/-- A Boolean function on `n` variables `{0, 1}^n → {0, 1}`. -/
abbrev BoolFunc (n : Nat) := BoolVec n → Bool

/-- Semantic equivalence of two Boolean functions on `n` variables. -/
def funcEquiv {n : Nat} (f g : BoolFunc n) : Prop :=
  ∀ v : BoolVec n, f v = g v

/-- Decidable semantic equivalence of Boolean functions. -/
instance instDecidableFuncEquiv {n : Nat} (f g : BoolFunc n) :
    Decidable (funcEquiv f g) :=
  instDecidableForallBoolVec (fun v => f v = g v)

/-- Semantic equivalence `Γ₁ ≡ Γ₂` of two CNF formulas over `n` variables. -/
def cnfEquiv {n : Nat} (Γ₁ Γ₂ : CNF n) : Prop :=
  ∀ v : BoolVec n, Γ₁.eval v = Γ₂.eval v

/-- Decidable semantic equivalence of CNF formulas. -/
instance instDecidableCnfEquiv {n : Nat} (Γ₁ Γ₂ : CNF n) :
    Decidable (cnfEquiv Γ₁ Γ₂) :=
  instDecidableForallBoolVec (fun v => Γ₁.eval v = Γ₂.eval v)

/-- `Γ` is a well-formed CNF representation of Boolean function `f`. -/
def cnfRep {n : Nat} (Γ : CNF n) (f : BoolFunc n) : Prop :=
  Γ.WF ∧ ∀ v : BoolVec n, Γ.eval v = f v

/-- Reflexivity of `cnfEquiv`. -/
theorem cnfEquiv_refl {n : Nat} (Γ : CNF n) : cnfEquiv Γ Γ := fun _ => rfl

/-- Symmetry of `cnfEquiv`. -/
theorem cnfEquiv_symm {n : Nat} {Γ₁ Γ₂ : CNF n} (h : cnfEquiv Γ₁ Γ₂) :
    cnfEquiv Γ₂ Γ₁ := fun v => (h v).symm

/-- Transitivity of `cnfEquiv`. -/
theorem cnfEquiv_trans {n : Nat} {Γ₁ Γ₂ Γ₃ : CNF n}
    (h₁ : cnfEquiv Γ₁ Γ₂) (h₂ : cnfEquiv Γ₂ Γ₃) : cnfEquiv Γ₁ Γ₃ :=
  fun v => (h₁ v).trans (h₂ v)

/-- Evaluation of `Γ` as conjunction of evaluations of its member clauses. -/
theorem cnf_eval_eq_true_iff {n : Nat} {Γ : CNF n} {v : BoolVec n} :
    Γ.eval v = true ↔ ∀ c ∈ Γ, c.eval v = true := by
  dsimp only [CNF.eval]
  exact List.all_eq_true

/-- Evaluation of `Γ` is `false` iff some clause in `Γ` evaluates to `false`. -/
theorem cnf_eval_eq_false_iff {n : Nat} {Γ : CNF n} {v : BoolVec n} :
    Γ.eval v = false ↔ ∃ c ∈ Γ, c.eval v = false := by
  constructor
  · intro hf
    by_cases hex : ∃ c ∈ Γ, c.eval v = false
    · exact hex
    · exfalso
      have hall : ∀ c ∈ Γ, c.eval v = true := fun c hc => by
        cases hce : c.eval v
        · exact absurd ⟨c, hc, hce⟩ hex
        · rfl
      have ht := cnf_eval_eq_true_iff.mpr hall
      rw [hf] at ht
      contradiction
  · rintro ⟨c, hc, hcf⟩
    cases he : Γ.eval v
    · rfl
    · have ht := cnf_eval_eq_true_iff.mp he c hc
      rw [hcf] at ht
      contradiction

/-- Whether variable `i` occurs (positively or negatively) in clause `c`. -/
def clauseHasVar {n : Nat} (c : HClause n) (i : Fin n) : Bool :=
  c.pos.contains i || c.neg.contains i

/-- Membership characterization for `clauseHasVar`. -/
theorem clauseHasVar_eq_true_iff {n : Nat} {c : HClause n} {i : Fin n} :
    clauseHasVar c i = true ↔ i ∈ c.pos ∨ i ∈ c.neg := by
  simp [clauseHasVar, Bool.or_eq_true, List.contains_eq_mem]

/-- Non-occurrence characterization for `clauseHasVar`. -/
theorem clauseHasVar_eq_false_iff {n : Nat} {c : HClause n} {i : Fin n} :
    clauseHasVar c i = false ↔ i ∉ c.pos ∧ i ∉ c.neg := by
  cases h : clauseHasVar c i
  · constructor
    · intro _; constructor <;> intro hm
      · have ht := clauseHasVar_eq_true_iff.mpr (Or.inl hm); rw [h] at ht; cases ht
      · have ht := clauseHasVar_eq_true_iff.mpr (Or.inr hm); rw [h] at ht; cases ht
    · intro _; rfl
  · constructor
    · intro hf; cases hf
    · rintro ⟨hp, hn⟩
      rcases clauseHasVar_eq_true_iff.mp h with h1 | h2
      · exact absurd h1 hp
      · exact absurd h2 hn

/-- List of distinct variables appearing in clause `c`. -/
def clauseVars {n : Nat} (c : HClause n) : List (Fin n) :=
  (List.finRange n).filter (clauseHasVar c)

/-- `clauseVars c` is duplicate-free. -/
theorem clauseVars_nodup {n : Nat} (c : HClause n) : (clauseVars c).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership characterization for `clauseVars`. -/
theorem mem_clauseVars_iff {n : Nat} {c : HClause n} {i : Fin n} :
    i ∈ clauseVars c ↔ i ∈ c.pos ∨ i ∈ c.neg := by
  dsimp only [clauseVars]
  rw [List.mem_filter, clauseHasVar_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange i, h⟩⟩

/-- If two assignments agree on all variables appearing in `c`, they agree on `c.eval`. -/
theorem clause_eval_eq_of_agree {n : Nat} {c : HClause n} {v w : BoolVec n}
    (hag : ∀ i : Fin n, clauseHasVar c i = true → v i = w i) :
    c.eval v = c.eval w := by
  suffices h : ∀ u₁ u₂ : BoolVec n, (∀ i, clauseHasVar c i = true → u₁ i = u₂ i) →
      c.eval u₁ = true → c.eval u₂ = true by
    cases h1 : c.eval v <;> cases h2 : c.eval w
    · rfl
    · have := h w v (fun i hi => (hag i hi).symm) h2; rw [h1] at this; cases this
    · have := h v w hag h1; rw [h2] at this; cases this
    · rfl
  intro u₁ u₂ hu h1
  rcases HClause.eval_eq_true_iff.mp h1 with ⟨i, hi, hui⟩ | ⟨i, hi, hui⟩
  · have heq := hu i (clauseHasVar_eq_true_iff.mpr (Or.inl hi))
    exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, heq ▸ hui⟩)
  · have heq := hu i (clauseHasVar_eq_true_iff.mpr (Or.inr hi))
    exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, hi, heq ▸ hui⟩)

/-- Set-level literal equivalence between two clauses (`C₁ = C₂` as sets of literals). -/
def clauseEqv {n : Nat} (c₁ c₂ : HClause n) : Prop :=
  (∀ i : Fin n, i ∈ c₁.pos ↔ i ∈ c₂.pos) ∧ (∀ i : Fin n, i ∈ c₁.neg ↔ i ∈ c₂.neg)

/-- Subsumption `c₁ ⊆ c₂` (`c₁` is a subset of `c₂` as sets of literals). -/
def clauseSubsumes {n : Nat} (c₁ c₂ : HClause n) : Prop :=
  (∀ i : Fin n, i ∈ c₁.pos → i ∈ c₂.pos) ∧ (∀ i : Fin n, i ∈ c₁.neg → i ∈ c₂.neg)

/-- Strict subsumption `c₁ ⊂ c₂`. -/
def clauseSSubsumes {n : Nat} (c₁ c₂ : HClause n) : Prop :=
  clauseSubsumes c₁ c₂ ∧ ¬ clauseSubsumes c₂ c₁

/-- Decidable check for `clauseSubsumes`. -/
def clauseSubsumesB {n : Nat} (c₁ c₂ : HClause n) : Bool :=
  c₁.pos.all (fun i => c₂.pos.contains i) && c₁.neg.all (fun i => c₂.neg.contains i)

/-- Soundness and completeness of `clauseSubsumesB`. -/
theorem clauseSubsumesB_eq_true_iff {n : Nat} {c₁ c₂ : HClause n} :
    clauseSubsumesB c₁ c₂ = true ↔ clauseSubsumes c₁ c₂ := by
  dsimp only [clauseSubsumesB, clauseSubsumes]
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]

/-- Decidable instance for `clauseSubsumes`. -/
instance instDecidableClauseSubsumes {n : Nat} (c₁ c₂ : HClause n) :
    Decidable (clauseSubsumes c₁ c₂) :=
  if h : clauseSubsumesB c₁ c₂ = true then isTrue (clauseSubsumesB_eq_true_iff.mp h)
  else isFalse (fun hs => h (clauseSubsumesB_eq_true_iff.mpr hs))

/-- Decidable check for `clauseEqv`. -/
def clauseEqvB {n : Nat} (c₁ c₂ : HClause n) : Bool :=
  clauseSubsumesB c₁ c₂ && clauseSubsumesB c₂ c₁

/-- `clauseEqv c₁ c₂` iff `clauseSubsumes c₁ c₂ ∧ clauseSubsumes c₂ c₁`. -/
theorem clauseEqv_iff_subsumes {n : Nat} {c₁ c₂ : HClause n} :
    clauseEqv c₁ c₂ ↔ clauseSubsumes c₁ c₂ ∧ clauseSubsumes c₂ c₁ := by
  constructor
  · intro ⟨hp, hn⟩
    exact ⟨⟨fun i h => (hp i).mp h, fun i h => (hn i).mp h⟩,
      ⟨fun i h => (hp i).mpr h, fun i h => (hn i).mpr h⟩⟩
  · rintro ⟨⟨h1p, h1n⟩, ⟨h2p, h2n⟩⟩
    exact ⟨fun i => ⟨h1p i, h2p i⟩, fun i => ⟨h1n i, h2n i⟩⟩

/-- Soundness and completeness of `clauseEqvB`. -/
theorem clauseEqvB_eq_true_iff {n : Nat} {c₁ c₂ : HClause n} :
    clauseEqvB c₁ c₂ = true ↔ clauseEqv c₁ c₂ := by
  dsimp only [clauseEqvB]
  rw [Bool.and_eq_true, clauseSubsumesB_eq_true_iff, clauseSubsumesB_eq_true_iff,
    clauseEqv_iff_subsumes]

/-- Decidable instance for `clauseEqv`. -/
instance instDecidableClauseEqv {n : Nat} (c₁ c₂ : HClause n) :
    Decidable (clauseEqv c₁ c₂) :=
  if h : clauseEqvB c₁ c₂ = true then isTrue (clauseEqvB_eq_true_iff.mp h)
  else isFalse (fun he => h (clauseEqvB_eq_true_iff.mpr he))

/-- Reflexivity of `clauseEqv`. -/
theorem clauseEqv_refl {n : Nat} (c : HClause n) : clauseEqv c c :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Symmetry of `clauseEqv`. -/
theorem clauseEqv_symm {n : Nat} {c₁ c₂ : HClause n} (h : clauseEqv c₁ c₂) : clauseEqv c₂ c₁ :=
  ⟨fun i => (h.1 i).symm, fun i => (h.2 i).symm⟩

/-- Transitivity of `clauseEqv`. -/
theorem clauseEqv_trans {n : Nat} {c₁ c₂ c₃ : HClause n}
    (h₁ : clauseEqv c₁ c₂) (h₂ : clauseEqv c₂ c₃) : clauseEqv c₁ c₃ :=
  ⟨fun i => (h₁.1 i).trans (h₂.1 i), fun i => (h₁.2 i).trans (h₂.2 i)⟩

/-- Reflexivity of `clauseSubsumes`. -/
theorem clauseSubsumes_refl {n : Nat} (c : HClause n) : clauseSubsumes c c :=
  ⟨fun _ h => h, fun _ h => h⟩

/-- Transitivity of `clauseSubsumes`. -/
theorem clauseSubsumes_trans {n : Nat} {c₁ c₂ c₃ : HClause n}
    (h₁ : clauseSubsumes c₁ c₂) (h₂ : clauseSubsumes c₂ c₃) : clauseSubsumes c₁ c₃ :=
  ⟨fun i h => h₂.1 i (h₁.1 i h), fun i h => h₂.2 i (h₁.2 i h)⟩

/-- Subsumption implies semantic implication of clause evaluation. -/
theorem clause_eval_of_subsumes {n : Nat} {c₁ c₂ : HClause n}
    (hs : clauseSubsumes c₁ c₂) {v : BoolVec n} (h₁ : c₁.eval v = true) :
    c₂.eval v = true := by
  rcases HClause.eval_eq_true_iff.mp h₁ with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
  · exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hs.1 i hi, hv⟩)
  · exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, hs.2 i hi, hv⟩)

/-- Equivalent clauses evaluate identically on all assignments. -/
theorem clause_eval_of_eqv {n : Nat} {c₁ c₂ : HClause n}
    (he : clauseEqv c₁ c₂) (v : BoolVec n) : c₁.eval v = c₂.eval v := by
  have h := clauseEqv_iff_subsumes.mp he
  cases h1 : c₁.eval v <;> cases h2 : c₂.eval v
  · rfl
  · have := clause_eval_of_subsumes h.2 h2; rw [h1] at this; cases this
  · have := clause_eval_of_subsumes h.1 h1; rw [h2] at this; cases this
  · rfl

/-- Equivalent clauses have identical `clauseHasVar` predicates. -/
theorem clauseHasVar_of_eqv {n : Nat} {c₁ c₂ : HClause n}
    (he : clauseEqv c₁ c₂) (i : Fin n) : clauseHasVar c₁ i = clauseHasVar c₂ i := by
  cases h1 : clauseHasVar c₁ i <;> cases h2 : clauseHasVar c₂ i
  · rfl
  · rcases clauseHasVar_eq_true_iff.mp h2 with hp | hn
    · have ht := clauseHasVar_eq_true_iff.mpr (Or.inl ((he.1 i).mpr hp))
      rw [h1] at ht; cases ht
    · have ht := clauseHasVar_eq_true_iff.mpr (Or.inr ((he.2 i).mpr hn))
      rw [h1] at ht; cases ht
  · rcases clauseHasVar_eq_true_iff.mp h1 with hp | hn
    · have ht := clauseHasVar_eq_true_iff.mpr (Or.inl ((he.1 i).mp hp))
      rw [h2] at ht; cases ht
    · have ht := clauseHasVar_eq_true_iff.mpr (Or.inr ((he.2 i).mp hn))
      rw [h2] at ht; cases ht
  · rfl

/-- Equivalence preserves `NonTaut`. -/
theorem clauseNonTaut_of_eqv {n : Nat} {c₁ c₂ : HClause n}
    (he : clauseEqv c₁ c₂) (hnt : c₁.NonTaut) : c₂.NonTaut :=
  fun i hp hn => hnt i ((he.1 i).mpr hp) ((he.2 i).mpr hn)

/-- Subsumption into a non-tautological clause preserves `NonTaut`. -/
theorem clauseNonTaut_of_subsumes {n : Nat} {c₁ c₂ : HClause n}
    (hs : clauseSubsumes c₁ c₂) (hnt : c₂.NonTaut) : c₁.NonTaut :=
  fun i hp hn => hnt i (hs.1 i hp) (hs.2 i hn)

/-- Canonical duplicate-free representation of a clause via `finRange`. -/
def clauseCanon {n : Nat} (c : HClause n) : HClause n where
  pos := (List.finRange n).filter (fun i => c.pos.contains i)
  neg := (List.finRange n).filter (fun i => c.neg.contains i)

/-- `clauseCanon c` is equivalent to `c`. -/
theorem clauseCanon_eqv {n : Nat} (c : HClause n) : clauseEqv (clauseCanon c) c := by
  dsimp only [clauseCanon, clauseEqv]
  constructor
  · intro i
    simp [List.mem_filter, List.mem_finRange, List.contains_eq_mem]
  · intro i
    simp [List.mem_filter, List.mem_finRange, List.contains_eq_mem]

/-- `clauseCanon c` is well-formed whenever `c` is non-tautological. -/
theorem clauseCanon_WF {n : Nat} {c : HClause n} (hnt : c.NonTaut) : (clauseCanon c).WF := by
  refine ⟨(List.nodup_finRange n).filter _, (List.nodup_finRange n).filter _, ?_⟩
  exact clauseNonTaut_of_eqv (clauseEqv_symm (clauseCanon_eqv c)) hnt

/-- Number of distinct literals `|P(c)| + |N(c)|` via `countFin`. -/
def clauseLitCount {n : Nat} (c : HClause n) : Nat :=
  countFin (fun i => c.pos.contains i) + countFin (fun i => c.neg.contains i)

private theorem countFin_contains_lt {n : Nat} {l₁ l₂ : List (Fin n)}
    (hsub : ∀ i : Fin n, i ∈ l₁ → i ∈ l₂) {j : Fin n} (hj2 : j ∈ l₂) (hj1 : j ∉ l₁) :
    countFin (fun i => l₁.contains i) < countFin (fun i => l₂.contains i) := by
  dsimp only [countFin]
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact nodup_length_lt_of_ssubset ((List.nodup_finRange n).filter _)
    (fun x hx => by
      have hm := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hm.1, contains_true_iff_mem.mpr
        (hsub x (contains_true_iff_mem.mp hm.2))⟩)
    (List.mem_filter.mpr ⟨List.mem_finRange j, contains_true_iff_mem.mpr hj2⟩)
    (fun hm => hj1 (contains_true_iff_mem.mp (List.mem_filter.mp hm).2))

/-- Strict subsumption strictly decreases `clauseLitCount`. -/
theorem clauseLitCount_lt_of_ssubsumes {n : Nat} {c₁ c₂ : HClause n}
    (hss : clauseSSubsumes c₁ c₂) : clauseLitCount c₁ < clauseLitCount c₂ := by
  obtain ⟨⟨hp, hn⟩, hns⟩ := hss
  have hle_p : countFin (fun i => c₁.pos.contains i) ≤ countFin (fun i => c₂.pos.contains i) :=
    countFin_mono fun i hi => contains_true_iff_mem.mpr
      (hp i (contains_true_iff_mem.mp hi))
  have hle_n : countFin (fun i => c₁.neg.contains i) ≤ countFin (fun i => c₂.neg.contains i) :=
    countFin_mono fun i hi => contains_true_iff_mem.mpr
      (hn i (contains_true_iff_mem.mp hi))
  have hex : (∃ i : Fin n, i ∈ c₂.pos ∧ i ∉ c₁.pos) ∨
      (∃ i : Fin n, i ∈ c₂.neg ∧ i ∉ c₁.neg) := by
    by_cases h1 : ∀ i, i ∈ c₂.pos → i ∈ c₁.pos
    · by_cases h2 : ∀ i, i ∈ c₂.neg → i ∈ c₁.neg
      · exact absurd ⟨h1, h2⟩ hns
      · right; exact Classical.byContradiction fun hnone =>
          h2 fun i hi => Classical.byContradiction fun hni => hnone ⟨i, hi, hni⟩
    · left; exact Classical.byContradiction fun hnone =>
        h1 fun i hi => Classical.byContradiction fun hni => hnone ⟨i, hi, hni⟩
  dsimp only [clauseLitCount]
  rcases hex with ⟨j, hj2, hj1⟩ | ⟨j, hj2, hj1⟩
  · have := countFin_contains_lt hp hj2 hj1; omega
  · have := countFin_contains_lt hn hj2 hj1; omega

/-- Lift a clause on `n` variables to `n + 1` variables via `Fin.succ`. -/
def clauseLiftSucc {n : Nat} (c : HClause n) : HClause (n + 1) where
  pos := c.pos.map Fin.succ
  neg := c.neg.map Fin.succ

/-- Complete enumeration of all `3^n` canonical well-formed clauses on `n` variables. -/
def allWFClauses : (n : Nat) → List (HClause n)
  | 0 => [⟨[], []⟩]
  | n + 1 =>
    (allWFClauses n).flatMap fun c =>
      let l := clauseLiftSucc c
      [l, ⟨0 :: l.pos, l.neg⟩, ⟨l.pos, 0 :: l.neg⟩]

private theorem nodup_map_inj {α β : Type _} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    obtain ⟨ha, has⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_inj hf has⟩
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    exact ha (hf b a heq ▸ hb)

/-- Every clause in `allWFClauses n` is well-formed (`WF`). -/
theorem allWFClauses_WF : ∀ {n : Nat} {c : HClause n}, c ∈ allWFClauses n → c.WF
  | 0, c, hc => by
    simp only [allWFClauses, List.mem_singleton] at hc
    subst hc
    exact ⟨List.nodup_nil, List.nodup_nil, fun i hi => absurd hi List.not_mem_nil⟩
  | n + 1, c, hc => by
    dsimp only [allWFClauses] at hc
    obtain ⟨c₀, hc₀, hmem⟩ := List.mem_flatMap.mp hc
    obtain ⟨hp, hn, hnt⟩ := allWFClauses_WF hc₀
    have hp_inj : ∀ a b : Fin n, Fin.succ a = Fin.succ b → a = b := fun _ _ h => Fin.succ_inj.mp h
    have hlp : (clauseLiftSucc c₀).pos.Nodup := nodup_map_inj hp_inj hp
    have hln : (clauseLiftSucc c₀).neg.Nodup := nodup_map_inj hp_inj hn
    have hlnt : (clauseLiftSucc c₀).NonTaut := by
      intro i hip hin
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hip
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp hin
      exact hnt a ha (Fin.succ_inj.mp heq ▸ hb)
    have h0p : (0 : Fin (n + 1)) ∉ (clauseLiftSucc c₀).pos := fun h0 =>
      let ⟨a, _, heq⟩ := List.mem_map.mp h0; Fin.succ_ne_zero a heq
    have h0n : (0 : Fin (n + 1)) ∉ (clauseLiftSucc c₀).neg := fun h0 =>
      let ⟨a, _, heq⟩ := List.mem_map.mp h0; Fin.succ_ne_zero a heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨hlp, hln, hlnt⟩
    · refine ⟨List.nodup_cons.mpr ⟨h0p, hlp⟩, hln, fun i hip hin => ?_⟩
      rcases List.mem_cons.mp hip with rfl | hip'
      · exact h0n hin
      · exact hlnt i hip' hin
    · refine ⟨hlp, List.nodup_cons.mpr ⟨h0n, hln⟩, fun i hip hin => ?_⟩
      rcases List.mem_cons.mp hin with rfl | hin'
      · exact h0p hip
      · exact hlnt i hip hin'

private theorem mem_lift_iff {n : Nat} {l : List (Fin n)} {l₀ : List (Fin (n + 1))}
    (heq : ∀ j : Fin n, j ∈ l ↔ j.succ ∈ l₀) (i : Fin (n + 1)) :
    i ∈ l.map Fin.succ ↔ ∃ j : Fin n, j.succ = i ∧ j.succ ∈ l₀ := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, rfl, (heq j).mp hj⟩
  · rintro ⟨j, rfl, hj⟩; exact ⟨j, (heq j).mpr hj, rfl⟩

private theorem lift_succ_iff {n : Nat} {l : List (Fin n)} {l₀ : List (Fin (n + 1))}
    (heq : ∀ j : Fin n, j ∈ l ↔ j.succ ∈ l₀) :
    ((0 : Fin (n + 1)) ∉ l.map Fin.succ) ∧ (∀ j : Fin n, j.succ ∈ l.map Fin.succ ↔ j.succ ∈ l₀) :=
  ⟨fun hm => let ⟨j, _, he⟩ := List.mem_map.mp hm; Fin.succ_ne_zero j he,
   fun j => ⟨fun hm => let ⟨_, hk, h⟩ := (mem_lift_iff heq j.succ).mp hm; hk ▸ h,
     fun hj => (mem_lift_iff heq j.succ).mpr ⟨j, rfl, hj⟩⟩⟩

/-- Every non-tautological clause on `n` variables is literal-equivalent to some clause in
`allWFClauses n`. -/
theorem exists_mem_allWFClauses_eqv :
    ∀ {n : Nat} {c : HClause n}, c.NonTaut → ∃ c' ∈ allWFClauses n, clauseEqv c' c
  | 0, c, _ => ⟨⟨[], []⟩, by simp [allWFClauses], fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, c, hnt => by
    let tail : HClause n :=
      ⟨(List.finRange n).filter (fun j => c.pos.contains j.succ),
       (List.finRange n).filter (fun j => c.neg.contains j.succ)⟩
    have ht_nt : tail.NonTaut := fun j hjp hjn =>
      hnt j.succ (contains_true_iff_mem.mp (List.mem_filter.mp hjp).2)
        (contains_true_iff_mem.mp (List.mem_filter.mp hjn).2)
    obtain ⟨c₀, hc₀, heq₀⟩ := exists_mem_allWFClauses_eqv ht_nt
    have htp : ∀ j : Fin n, j ∈ c₀.pos ↔ j.succ ∈ c.pos := fun j => by
      rw [heq₀.1 j]; simp [tail, List.mem_filter, List.mem_finRange, List.contains_eq_mem]
    have htn : ∀ j : Fin n, j ∈ c₀.neg ↔ j.succ ∈ c.neg := fun j => by
      rw [heq₀.2 j]; simp [tail, List.mem_filter, List.mem_finRange, List.contains_eq_mem]
    obtain ⟨h0lp, hsp⟩ := lift_succ_iff htp
    obtain ⟨h0ln, hsn⟩ := lift_succ_iff htn
    by_cases h0p : (0 : Fin (n + 1)) ∈ c.pos
    · have h0n : (0 : Fin (n + 1)) ∉ c.neg := hnt 0 h0p
      refine ⟨⟨0 :: (clauseLiftSucc c₀).pos, (clauseLiftSucc c₀).neg⟩,
        List.mem_flatMap.mpr ⟨c₀, hc₀, by simp⟩,
        Fin.cases (by simp [h0p]) (fun j => by
          simpa [clauseLiftSucc, List.mem_cons, Fin.succ_ne_zero j] using hsp j),
        Fin.cases ⟨fun h => absurd h h0ln, fun h => absurd h h0n⟩ hsn⟩
    · by_cases h0n : (0 : Fin (n + 1)) ∈ c.neg
      · refine ⟨⟨(clauseLiftSucc c₀).pos, 0 :: (clauseLiftSucc c₀).neg⟩,
          List.mem_flatMap.mpr ⟨c₀, hc₀, by simp⟩,
          Fin.cases ⟨fun h => absurd h h0lp, fun h => absurd h h0p⟩ hsp,
          Fin.cases (by simp [h0n]) (fun j => by
            simpa [clauseLiftSucc, List.mem_cons, Fin.succ_ne_zero j] using hsn j)⟩
      · refine ⟨clauseLiftSucc c₀, List.mem_flatMap.mpr ⟨c₀, hc₀, by simp⟩,
          Fin.cases ⟨fun h => absurd h h0lp, fun h => absurd h h0p⟩ hsp,
          Fin.cases ⟨fun h => absurd h h0ln, fun h => absurd h h0n⟩ hsn⟩

/-- Computable Boolean check for `c.NonTaut`. -/
def clauseNonTautB {n : Nat} (c : HClause n) : Bool :=
  c.pos.all (fun i => !c.neg.contains i)

/-- Soundness and completeness of `clauseNonTautB`. -/
theorem clauseNonTautB_eq_true_iff {n : Nat} {c : HClause n} :
    clauseNonTautB c = true ↔ c.NonTaut := by
  dsimp only [clauseNonTautB, HClause.NonTaut]
  simp [List.all_eq_true, List.contains_eq_mem]

/-- Computable Boolean check for `c.WF`. -/
def clauseWFB {n : Nat} (c : HClause n) : Bool :=
  decide c.pos.Nodup && decide c.neg.Nodup && clauseNonTautB c

/-- Soundness and completeness of `clauseWFB`. -/
theorem clauseWFB_eq_true_iff {n : Nat} {c : HClause n} :
    clauseWFB c = true ↔ c.WF := by
  dsimp only [clauseWFB, HClause.WF]
  simp only [Bool.and_eq_true, decide_eq_true_eq, clauseNonTautB_eq_true_iff, and_assoc]

/-- Decidable instance for `HClause.WF`. -/
instance instDecidableClauseWF {n : Nat} (c : HClause n) : Decidable c.WF :=
  if h : clauseWFB c = true then isTrue (clauseWFB_eq_true_iff.mp h)
  else isFalse (fun hwf => h (clauseWFB_eq_true_iff.mpr hwf))

/-- `c` is an implicate of Boolean function `f`. -/
def IsImplicate {n : Nat} (f : BoolFunc n) (c : HClause n) : Prop :=
  c.WF ∧ ∀ v : BoolVec n, f v = true → c.eval v = true

/-- Decidable instance for `IsImplicate`. -/
instance instDecidableIsImplicate {n : Nat} (f : BoolFunc n) (c : HClause n) :
    Decidable (IsImplicate f c) :=
  if hwf : c.WF then
    if himp : (allBoolVecs n).all (fun v => !f v || c.eval v) = true then
      isTrue ⟨hwf, fun v hv => by
        have ha := List.all_eq_true.mp himp v (mem_allBoolVecs v)
        simp [hv] at ha; exact ha⟩
    else
      isFalse fun ⟨_, hall⟩ => himp (List.all_eq_true.mpr fun v _ => by
        cases hfv : f v; rfl; simp [hall v hfv])
  else isFalse fun ⟨hw, _⟩ => hwf hw

/-- `c` is a prime implicate of `f` (`I^p(f)`): set-minimal non-tautological implicate. -/
def IsPrimeImplicate {n : Nat} (f : BoolFunc n) (c : HClause n) : Prop :=
  IsImplicate f c ∧ ∀ c' ∈ allWFClauses n, IsImplicate f c' →
    clauseSubsumes c' c → clauseSubsumes c c'

/-- Decidable instance for `IsPrimeImplicate`. -/
instance instDecidableIsPrimeImplicate {n : Nat} (f : BoolFunc n) (c : HClause n) :
    Decidable (IsPrimeImplicate f c) :=
  if h1 : IsImplicate f c then
    if h2 : (allWFClauses n).all (fun c' =>
        !decide (IsImplicate f c') || !clauseSubsumesB c' c || clauseSubsumesB c c') = true then
      isTrue ⟨h1, fun c' hc' himp hsub => by
        have ha := List.all_eq_true.mp h2 c' hc'
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          clauseSubsumesB_eq_true_iff] at ha
        rcases ha with (hnimp | hns) | hback
        · exact absurd himp hnimp
        · exact absurd (clauseSubsumesB_eq_true_iff.mpr hsub) (by rw [hns]; decide)
        · exact hback⟩
    else
      isFalse fun ⟨_, hall⟩ => h2 (List.all_eq_true.mpr fun c' hc' => by
        by_cases himp : IsImplicate f c'
        · by_cases hsub : clauseSubsumes c' c
          · simp [himp, clauseSubsumesB_eq_true_iff.mpr (hall c' hc' himp hsub)]
          · have hbf : clauseSubsumesB c' c = false := by
              cases hc : clauseSubsumesB c' c; rfl
              exact absurd (clauseSubsumesB_eq_true_iff.mp hc) hsub
            simp [hbf]
        · simp [himp])
  else isFalse fun ⟨hi, _⟩ => h1 hi

/-- Equivalence preserves `IsImplicate`. -/
theorem isImplicate_of_eqv {n : Nat} {f : BoolFunc n} {c₁ c₂ : HClause n}
    (he : clauseEqv c₁ c₂) (hwf₂ : c₂.WF) (h₁ : IsImplicate f c₁) : IsImplicate f c₂ :=
  ⟨hwf₂, fun v hv => (clause_eval_of_eqv he v).symm.trans (h₁.2 v hv)⟩

/-- `IsPrimeImplicate` gives minimality against arbitrary `WF` implicates (not only `allWFClauses`). -/
theorem isPrimeImplicate_minimal {n : Nat} {f : BoolFunc n} {c : HClause n}
    (hp : IsPrimeImplicate f c) {c' : HClause n} (hi' : IsImplicate f c')
    (hs : clauseSubsumes c' c) : clauseSubsumes c c' := by
  obtain ⟨c'', hc'', heq''⟩ := exists_mem_allWFClauses_eqv hi'.1.2.2
  have hi'' : IsImplicate f c'' :=
    isImplicate_of_eqv (clauseEqv_symm heq'') (allWFClauses_WF hc'') hi'
  have hs'' : clauseSubsumes c'' c :=
    clauseSubsumes_trans (clauseEqv_iff_subsumes.mp heq'').1 hs
  have hback := hp.2 c'' hc'' hi'' hs''
  exact clauseSubsumes_trans hback (clauseEqv_iff_subsumes.mp heq'').1

/-- Equivalence preserves `IsPrimeImplicate`. -/
theorem isPrimeImplicate_of_eqv {n : Nat} {f : BoolFunc n} {c₁ c₂ : HClause n}
    (he : clauseEqv c₁ c₂) (hwf₂ : c₂.WF) (hp₁ : IsPrimeImplicate f c₁) :
    IsPrimeImplicate f c₂ := by
  refine ⟨isImplicate_of_eqv he hwf₂ hp₁.1, fun c' hc' hi' hs' => ?_⟩
  have h12 := (clauseEqv_iff_subsumes.mp he).1
  have h21 := (clauseEqv_iff_subsumes.mp he).2
  exact clauseSubsumes_trans h21 (hp₁.2 c' hc' hi' (clauseSubsumes_trans hs' h21))

/-- Every implicate `c` of `f` is subsumed by at least one prime implicate `p` of `f`. -/
theorem exists_primeImplicate_subsumes {n : Nat} {f : BoolFunc n} {c : HClause n}
    (hi : IsImplicate f c) : ∃ p : HClause n, IsPrimeImplicate f p ∧ clauseSubsumes p c := by
  suffices h : ∀ k : Nat, ∀ d : HClause n,
      clauseLitCount d = k → IsImplicate f d →
      ∃ p : HClause n, IsPrimeImplicate f p ∧ clauseSubsumes p d from
    h (clauseLitCount c) c rfl hi
  intro k
  refine Nat.strongRecOn k fun k ih d hk hdi => by
    by_cases hp : IsPrimeImplicate f d
    · exact ⟨d, hp, clauseSubsumes_refl d⟩
    · have hex : ∃ d' ∈ allWFClauses n, IsImplicate f d' ∧ clauseSSubsumes d' d := by
        exact Classical.byContradiction fun hnone => hp ⟨hdi, fun d' hd' hdi' hs =>
          Classical.byContradiction fun hns => hnone ⟨d', hd', hdi', hs, hns⟩⟩
      obtain ⟨d', _, hdi', hss⟩ := hex
      have hlt : clauseLitCount d' < k := hk ▸ clauseLitCount_lt_of_ssubsumes hss
      obtain ⟨p, hpp, hps⟩ := ih (clauseLitCount d') hlt d' rfl hdi'
      exact ⟨p, hpp, clauseSubsumes_trans hps hss.1⟩

/-- Every clause in `Γ` is a prime implicate of `f`. -/
def IsPrimeCNF {n : Nat} (f : BoolFunc n) (Γ : CNF n) : Prop :=
  Γ.WF ∧ ∀ c ∈ Γ, IsPrimeImplicate f c

/-- `Γ` is an irredundant CNF representation of `f` (dropping any clause changes the function). -/
def IsIrredundantCNF {n : Nat} (f : BoolFunc n) (Γ : CNF n) : Prop :=
  cnfRep Γ f ∧ ∀ i : Fin Γ.length, ¬ cnfEquiv (Γ.eraseIdx i.val) Γ

/-- `ψ` is a clause-minimum CNF representation of `f`. -/
def IsClauseMinimumCNF {n : Nat} (f : BoolFunc n) (ψ : CNF n) : Prop :=
  cnfRep ψ f ∧ ∀ φ : CNF n, cnfRep φ f → ψ.length ≤ φ.length

/-- A partial truth assignment `t : Y → {0, 1}` on `n` variables. -/
abbrev PartialAssign (n : Nat) := Fin n → Option Bool

/-- Domain indicator `Y = dom(t)` of a partial assignment. -/
def PartialAssign.dom {n : Nat} (t : PartialAssign n) : Fin n → Bool :=
  fun i => (t i).isSome

/-- Override a full assignment `v` with the assigned values of `t`. -/
def PartialAssign.override {n : Nat} (t : PartialAssign n) (v : BoolVec n) : BoolVec n :=
  fun i => match t i with
    | some b => b
    | none => v i

/-- Whether partial assignment `t` satisfies clause `c` (`∃ l ∈ c` assigned `true`). -/
def PartialAssign.satClause {n : Nat} (t : PartialAssign n) (c : HClause n) : Bool :=
  c.pos.any (fun i => t i == some true) || c.neg.any (fun i => t i == some false)

/-- Soundness of `PartialAssign.satClause`: if `t.satClause c = true`, `c` evaluates to `true`
on `t.override v` for every `v`. -/
theorem PartialAssign.eval_override_of_sat {n : Nat} {t : PartialAssign n} {c : HClause n}
    (hsat : t.satClause c = true) (v : BoolVec n) : c.eval (t.override v) = true := by
  dsimp only [PartialAssign.satClause] at hsat
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hsat
  rcases hsat with ⟨i, hi, hti⟩ | ⟨i, hi, hti⟩
  · have hti' : t i = some true := by simpa using hti
    exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, by simp [PartialAssign.override, hti']⟩)
  · have hti' : t i = some false := by simpa using hti
    exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, hi, by simp [PartialAssign.override, hti']⟩)

/-- Apply partial assignment `t` to a single clause `c`: `none` if `t` satisfies `c`, else
drop literals falsified by `t`. -/
def PartialAssign.applyClause {n : Nat} (t : PartialAssign n) (c : HClause n) : Option (HClause n) :=
  if t.satClause c then none
  else some ⟨c.pos.filter (fun i => (t i).isNone), c.neg.filter (fun i => (t i).isNone)⟩

/-- Apply partial assignment `t` to a CNF `φ`, producing `φ(t)`. -/
def PartialAssign.applyCNF {n : Nat} (t : PartialAssign n) (φ : CNF n) : CNF n :=
  φ.filterMap t.applyClause

/-- Partial assignment preserves clause well-formedness. -/
theorem PartialAssign.applyClause_WF {n : Nat} {t : PartialAssign n} {c c' : HClause n}
    (hwf : c.WF) (h : t.applyClause c = some c') : c'.WF := by
  dsimp only [PartialAssign.applyClause] at h
  cases hs : t.satClause c <;> simp [hs] at h
  subst h
  exact ⟨hwf.1.filter _, hwf.2.1.filter _, fun i hp hn =>
    hwf.2.2 i (List.mem_filter.mp hp).1 (List.mem_filter.mp hn).1⟩

/-- Partial assignment preserves CNF well-formedness. -/
theorem PartialAssign.applyCNF_WF {n : Nat} (t : PartialAssign n) {φ : CNF n} (hwf : φ.WF) :
    (t.applyCNF φ).WF := by
  intro c' hc'
  obtain ⟨c, hc, hmap⟩ := List.mem_filterMap.mp hc'
  exact PartialAssign.applyClause_WF (hwf c hc) hmap

/-- Applying a partial assignment never increases clause count (`|φ(t)| ≤ |φ|`). -/
theorem PartialAssign.applyCNF_length_le {n : Nat} (t : PartialAssign n) (φ : CNF n) :
    (t.applyCNF φ).length ≤ φ.length :=
  List.length_filterMap_le t.applyClause φ

/-- No clause in `φ(t)` contains any variable in `dom(t)`. -/
theorem PartialAssign.applyCNF_disjoint_dom {n : Nat} (t : PartialAssign n) (φ : CNF n)
    {c' : HClause n} (hc' : c' ∈ t.applyCNF φ) {i : Fin n} (hdom : t.dom i = true) :
    clauseHasVar c' i = false := by
  obtain ⟨c, _, hmap⟩ := List.mem_filterMap.mp hc'
  dsimp only [PartialAssign.applyClause] at hmap
  cases hs : t.satClause c <;> simp [hs] at hmap
  subst hmap
  apply clauseHasVar_eq_false_iff.mpr
  dsimp only [PartialAssign.dom] at hdom
  constructor
  · intro hp; have hnone := (List.mem_filter.mp hp).2
    cases hti : t i <;> simp [hti] at hdom hnone
  · intro hn; have hnone := (List.mem_filter.mp hn).2
    cases hti : t i <;> simp [hti] at hdom hnone

/-- Semantic correspondence for partial assignment: `φ(t)(v) = φ(t.override v)`. -/
theorem PartialAssign.applyCNF_eval_eq {n : Nat} (t : PartialAssign n) (φ : CNF n)
    (v : BoolVec n) : (t.applyCNF φ).eval v = φ.eval (t.override v) := by
  suffices h : ∀ c c' : HClause n, t.applyClause c = some c' →
      c'.eval v = c.eval (t.override v) by
    induction φ with
    | nil => rfl
    | cons c cs ih =>
      dsimp only [PartialAssign.applyCNF, CNF.eval] at ih ⊢
      cases hs : t.satClause c
      · have hact : t.applyClause c =
            some ⟨c.pos.filter (fun i => (t i).isNone),
              c.neg.filter (fun i => (t i).isNone)⟩ := by
          simp [PartialAssign.applyClause, hs]
        simp only [List.filterMap_cons, hact, List.all_cons]
        rw [h c _ hact]
        exact congrArg _ ih
      · have hact : t.applyClause c = none := by simp [PartialAssign.applyClause, hs]
        simp only [List.filterMap_cons, hact, List.all_cons,
          PartialAssign.eval_override_of_sat hs v, Bool.true_and]
        exact ih
  intro c c' hact
  dsimp only [PartialAssign.applyClause] at hact
  cases hs : t.satClause c <;> simp [hs] at hact
  subst hact
  have hnot_sat : (∀ i ∈ c.pos, t i ≠ some true) ∧ (∀ i ∈ c.neg, t i ≠ some false) := by
    have hp1 : c.pos.any (fun i => t i == some true) = false := by
      cases ha : c.pos.any (fun i => t i == some true)
      · rfl
      · have hs' : t.satClause c = true := by simp [PartialAssign.satClause, ha]
        rw [hs] at hs'; cases hs'
    have hn1 : c.neg.any (fun i => t i == some false) = false := by
      cases ha : c.neg.any (fun i => t i == some false)
      · rfl
      · have hs' : t.satClause c = true := by simp [PartialAssign.satClause, ha]
        rw [hs] at hs'; cases hs'
    constructor
    · intro i hi hti
      have ht : c.pos.any (fun i => t i == some true) = true :=
        List.any_eq_true.mpr ⟨i, hi, by simp [hti]⟩
      rw [hp1] at ht; cases ht
    · intro i hi hti
      have ht : c.neg.any (fun i => t i == some false) = true :=
        List.any_eq_true.mpr ⟨i, hi, by simp [hti]⟩
      rw [hn1] at ht; cases ht
  cases h1 : (HClause.mk (c.pos.filter fun i => (t i).isNone)
      (c.neg.filter fun i => (t i).isNone)).eval v <;> cases h2 : c.eval (t.override v)
  · rfl
  · exfalso
    have ht : (HClause.mk (c.pos.filter fun i => (t i).isNone)
        (c.neg.filter fun i => (t i).isNone)).eval v = true := by
      apply HClause.eval_eq_true_iff.mpr
      rcases HClause.eval_eq_true_iff.mp h2 with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
      · cases hti : t i with
        | none =>
          refine Or.inl ⟨i, List.mem_filter.mpr ⟨hi, by simp [hti]⟩, ?_⟩
          simpa [PartialAssign.override, hti] using hvi
        | some b =>
          cases b
          · simp [PartialAssign.override, hti] at hvi
          · exact absurd hti (hnot_sat.1 i hi)
      · cases hti : t i with
        | none =>
          refine Or.inr ⟨i, List.mem_filter.mpr ⟨hi, by simp [hti]⟩, ?_⟩
          simpa [PartialAssign.override, hti] using hvi
        | some b =>
          cases b
          · exact absurd hti (hnot_sat.2 i hi)
          · simp [PartialAssign.override, hti] at hvi
    rw [h1] at ht; cases ht
  · exfalso
    have ht : c.eval (t.override v) = true := by
      apply HClause.eval_eq_true_iff.mpr
      rcases HClause.eval_eq_true_iff.mp h1 with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
      · obtain ⟨hip, hnone⟩ := List.mem_filter.mp hi
        have hti : t i = none := by cases h' : t i <;> simp [h'] at hnone ⊢
        exact Or.inl ⟨i, hip, by simp [PartialAssign.override, hti, hvi]⟩
      · obtain ⟨hin, hnone⟩ := List.mem_filter.mp hi
        have hti : t i = none := by cases h' : t i <;> simp [h'] at hnone ⊢
        exact Or.inr ⟨i, hin, by simp [PartialAssign.override, hti, hvi]⟩
    rw [h2] at ht; cases ht
  · rfl

/-! ## Section 2: Resolution, `BussK14` Bridge, and Regular Tree-Like Resolution (`Lemma 2.1`) -/

/-- Oriented strict conflict-free resolvability over `x`: `c₁` contains `+x`, `c₂` contains `-x`,
and `c₁, c₂` have no conflict on any variable `y ≠ x`. -/
def CanResolve {n : Nat} (x : Fin n) (c₁ c₂ : HClause n) : Prop :=
  c₁.WF ∧ c₂.WF ∧ x ∈ c₁.pos ∧ x ∈ c₂.neg ∧
  ∀ y : Fin n, y ≠ x → ¬(y ∈ c₁.pos ∧ y ∈ c₂.neg) ∧ ¬(y ∈ c₁.neg ∧ y ∈ c₂.pos)

/-- Canonical resolvent `R(c₁, c₂)` over variable `x` (`(c₁ ∪ c₂) \ {x, ¬x}`). -/
def resolveClause {n : Nat} (x : Fin n) (c₁ c₂ : HClause n) : HClause n :=
  clauseCanon
    ⟨c₁.pos.filter (fun y => decide (y ≠ x)) ++ c₂.pos.filter (fun y => decide (y ≠ x)),
     c₁.neg.filter (fun y => decide (y ≠ x)) ++ c₂.neg.filter (fun y => decide (y ≠ x))⟩

/-- Positive literal membership in `resolveClause x c₁ c₂`. -/
theorem mem_resolveClause_pos_iff {n : Nat} {x i : Fin n} {c₁ c₂ : HClause n} :
    i ∈ (resolveClause x c₁ c₂).pos ↔ (i ∈ c₁.pos ∨ i ∈ c₂.pos) ∧ i ≠ x := by
  dsimp only [resolveClause]
  have he := (clauseCanon_eqv
    ⟨c₁.pos.filter (fun y => decide (y ≠ x)) ++ c₂.pos.filter (fun y => decide (y ≠ x)),
     c₁.neg.filter (fun y => decide (y ≠ x)) ++ c₂.neg.filter (fun y => decide (y ≠ x))⟩).1 i
  rw [he]
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => by rcases h with ⟨h1, hx⟩ | ⟨h2, hx⟩; exact ⟨Or.inl h1, hx⟩; exact ⟨Or.inr h2, hx⟩,
    fun ⟨h12, hx⟩ => by rcases h12 with h1 | h2; exact Or.inl ⟨h1, hx⟩; exact Or.inr ⟨h2, hx⟩⟩

/-- Negative literal membership in `resolveClause x c₁ c₂`. -/
theorem mem_resolveClause_neg_iff {n : Nat} {x i : Fin n} {c₁ c₂ : HClause n} :
    i ∈ (resolveClause x c₁ c₂).neg ↔ (i ∈ c₁.neg ∨ i ∈ c₂.neg) ∧ i ≠ x := by
  dsimp only [resolveClause]
  have he := (clauseCanon_eqv
    ⟨c₁.pos.filter (fun y => decide (y ≠ x)) ++ c₂.pos.filter (fun y => decide (y ≠ x)),
     c₁.neg.filter (fun y => decide (y ≠ x)) ++ c₂.neg.filter (fun y => decide (y ≠ x))⟩).2 i
  rw [he]
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => by rcases h with ⟨h1, hx⟩ | ⟨h2, hx⟩; exact ⟨Or.inl h1, hx⟩; exact ⟨Or.inr h2, hx⟩,
    fun ⟨h12, hx⟩ => by rcases h12 with h1 | h2; exact Or.inl ⟨h1, hx⟩; exact Or.inr ⟨h2, hx⟩⟩

/-- Variable occurrence in `resolveClause x c₁ c₂` is `(vars(c₁) ∪ vars(c₂)) \ {x}`. -/
theorem resolveClause_hasVar_iff {n : Nat} {x i : Fin n} {c₁ c₂ : HClause n} :
    clauseHasVar (resolveClause x c₁ c₂) i = true ↔
      (clauseHasVar c₁ i = true ∨ clauseHasVar c₂ i = true) ∧ i ≠ x := by
  rw [clauseHasVar_eq_true_iff, mem_resolveClause_pos_iff, mem_resolveClause_neg_iff,
    clauseHasVar_eq_true_iff, clauseHasVar_eq_true_iff]
  constructor
  · rintro (⟨h | h, hne⟩ | ⟨h | h, hne⟩)
    · exact ⟨Or.inl (Or.inl h), hne⟩
    · exact ⟨Or.inr (Or.inl h), hne⟩
    · exact ⟨Or.inl (Or.inr h), hne⟩
    · exact ⟨Or.inr (Or.inr h), hne⟩
  · rintro ⟨(h | h) | (h | h), hne⟩
    · exact Or.inl ⟨Or.inl h, hne⟩
    · exact Or.inr ⟨Or.inl h, hne⟩
    · exact Or.inl ⟨Or.inr h, hne⟩
    · exact Or.inr ⟨Or.inr h, hne⟩

/-- Well-formedness of `resolveClause x c₁ c₂` under `CanResolve x c₁ c₂`. -/
theorem resolveClause_WF {n : Nat} {x : Fin n} {c₁ c₂ : HClause n}
    (hres : CanResolve x c₁ c₂) : (resolveClause x c₁ c₂).WF := by
  obtain ⟨hwf₁, hwf₂, _, _, hnoc⟩ := hres
  refine clauseCanon_WF ?_
  intro i hp hn
  have h1 : (i ∈ c₁.pos ∨ i ∈ c₂.pos) ∧ i ≠ x := by
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨h, hne⟩ | ⟨h, hne⟩; exact ⟨Or.inl h, hne⟩; exact ⟨Or.inr h, hne⟩
  have h2 : (i ∈ c₁.neg ∨ i ∈ c₂.neg) ∧ i ≠ x := by
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hn
    rcases hn with ⟨h, hne⟩ | ⟨h, hne⟩; exact ⟨Or.inl h, hne⟩; exact ⟨Or.inr h, hne⟩
  have hne := h1.2
  rcases h1.1 with hp1 | hp2 <;> rcases h2.1 with hn1 | hn2
  · exact hwf₁.2.2 i hp1 hn1
  · exact (hnoc i hne).1 ⟨hp1, hn2⟩
  · exact (hnoc i hne).2 ⟨hn1, hp2⟩
  · exact hwf₂.2.2 i hp2 hn2

/-- Soundness of conflict-free resolution `resolveClause`. -/
theorem resolveClause_sound {n : Nat} {x : Fin n} {c₁ c₂ : HClause n} {v : BoolVec n}
    (hres : CanResolve x c₁ c₂) (h₁ : c₁.eval v = true) (h₂ : c₂.eval v = true) :
    (resolveClause x c₁ c₂).eval v = true := by
  obtain ⟨hwf₁, hwf₂, hx₁, hx₂, _⟩ := hres
  apply HClause.eval_eq_true_iff.mpr
  cases hx : v x
  · rcases HClause.eval_eq_true_iff.mp h₁ with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
    · have hne : i ≠ x := fun heq => by subst heq; rw [hx] at hvi; cases hvi
      exact Or.inl ⟨i, mem_resolveClause_pos_iff.mpr ⟨Or.inl hi, hne⟩, hvi⟩
    · have hne : i ≠ x := fun heq => hwf₁.2.2 x hx₁ (heq ▸ hi)
      exact Or.inr ⟨i, mem_resolveClause_neg_iff.mpr ⟨Or.inl hi, hne⟩, hvi⟩
  · rcases HClause.eval_eq_true_iff.mp h₂ with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
    · have hne : i ≠ x := fun heq => hwf₂.2.2 x (heq ▸ hi) hx₂
      exact Or.inl ⟨i, mem_resolveClause_pos_iff.mpr ⟨Or.inr hi, hne⟩, hvi⟩
    · have hne : i ≠ x := fun heq => by subst heq; rw [hx] at hvi; cases hvi
      exact Or.inr ⟨i, mem_resolveClause_neg_iff.mpr ⟨Or.inr hi, hne⟩, hvi⟩

/-- Indexed binary tree-like resolution derivation from an indexed CNF `φ : Fin m → HClause n`. -/
inductive IdxResTree (m n : Nat) where
  | leaf (idx : Fin m)
  | node (piv : Fin n) (clause : HClause n) (left right : IdxResTree m n)
  deriving DecidableEq, Repr

/-- Root clause derived by an `IdxResTree`. -/
def IdxResTree.root {m n : Nat} (φ : Fin m → HClause n) : IdxResTree m n → HClause n
  | .leaf idx => φ idx
  | .node _ c _ _ => c

/-- List of input clause indices appearing as leaves in an `IdxResTree`. -/
def IdxResTree.leafIndices {m n : Nat} : IdxResTree m n → List (Fin m)
  | .leaf idx => [idx]
  | .node _ _ l r => l.leafIndices ++ r.leafIndices

/-- List of resolved pivot variables appearing at internal nodes of an `IdxResTree`. -/
def IdxResTree.resolvedVars {m n : Nat} : IdxResTree m n → List (Fin n)
  | .leaf _ => []
  | .node piv _ l r => piv :: (l.resolvedVars ++ r.resolvedVars)

/-- Regularity predicate on `IdxResTree`: no pivot variable in `banned` is resolved, and no
variable is resolved twice along any root-to-leaf path. -/
def IdxResTree.IsRegularFrom {m n : Nat} (banned : List (Fin n)) : IdxResTree m n → Prop
  | .leaf _ => True
  | .node piv _ l r =>
    piv ∉ banned ∧ l.IsRegularFrom (piv :: banned) ∧ r.IsRegularFrom (piv :: banned)

/-- Monotonicity of `IdxResTree.IsRegularFrom` when shrinking `banned`. -/
theorem IdxResTree.IsRegularFrom.mono {m n : Nat} {b₁ b₂ : List (Fin n)} {t : IdxResTree m n}
    (hsub : ∀ v, v ∈ b₁ → v ∈ b₂) (hreg : t.IsRegularFrom b₂) : t.IsRegularFrom b₁ := by
  induction t generalizing b₁ b₂ with
  | leaf _ => trivial
  | node piv c l r ihl ihr =>
    obtain ⟨hp, hl, hr⟩ := hreg
    refine ⟨fun h => hp (hsub _ h), ihl ?_ hl, ihr ?_ hr⟩
    · intro v hv; simp at hv ⊢; rcases hv with rfl | hv; exact Or.inl rfl; exact Or.inr (hsub _ hv)
    · intro v hv; simp at hv ⊢; rcases hv with rfl | hv; exact Or.inl rfl; exact Or.inr (hsub _ hv)

/-- Disjointness of `t.resolvedVars` from `banned` together with `t.IsRegularFrom []` implies
`t.IsRegularFrom banned`. -/
theorem IdxResTree.isRegularFrom_of_disjoint {m n : Nat} {banned : List (Fin n)}
    {t : IdxResTree m n} (hreg : t.IsRegularFrom [])
    (hdisj : ∀ v ∈ t.resolvedVars, v ∉ banned) : t.IsRegularFrom banned := by
  suffices h : ∀ s : IdxResTree m n, ∀ b₁ b₂ : List (Fin n), s.IsRegularFrom b₁ →
      (∀ v ∈ s.resolvedVars, v ∈ b₂ → v ∈ b₁) → s.IsRegularFrom b₂ from
    h t [] banned hreg (fun v hv hm => absurd hm (hdisj v hv))
  intro s
  induction s with
  | leaf _ => intro _ _ _ _; trivial
  | node piv c l r ihl ihr =>
    intro b₁ b₂ hr hs
    obtain ⟨hp, hl, hr'⟩ := hr
    refine ⟨fun h => hp (hs piv (by simp [IdxResTree.resolvedVars]) h), ?_, ?_⟩
    · apply ihl (piv :: b₁) (piv :: b₂) hl
      intro v hv hm; simp at hm ⊢
      rcases hm with rfl | hm; exact Or.inl rfl
      exact Or.inr (hs v (by simp [IdxResTree.resolvedVars, hv]) hm)
    · apply ihr (piv :: b₁) (piv :: b₂) hr'
      intro v hv hm; simp at hm ⊢
      rcases hm with rfl | hm; exact Or.inl rfl
      exact Or.inr (hs v (by simp [IdxResTree.resolvedVars, hv]) hm)

/-- Validity of an `IdxResTree` against indexed formula `φ`: every step is strict,
conflict-free, and non-tautological (symmetrically allowing `+piv` on either branch). -/
def IdxResTree.Valid {m n : Nat} (φ : Fin m → HClause n) : IdxResTree m n → Prop
  | .leaf idx => (φ idx).WF
  | .node piv c l r =>
    l.Valid φ ∧ r.Valid φ ∧ c.WF ∧
    ((CanResolve piv (l.root φ) (r.root φ) ∧ clauseEqv c (resolveClause piv (l.root φ) (r.root φ))) ∨
     (CanResolve piv (r.root φ) (l.root φ) ∧ clauseEqv c (resolveClause piv (r.root φ) (l.root φ))))

/-- Every root of a valid `IdxResTree` is well-formed. -/
theorem IdxResTree.root_WF {m n : Nat} {φ : Fin m → HClause n} {t : IdxResTree m n}
    (hv : t.Valid φ) : (t.root φ).WF := by
  cases t with
  | leaf idx => exact hv
  | node _ _ _ _ => exact hv.2.2.1

/-- Soundness of `IdxResTree`: any assignment satisfying all leaves used in `t` satisfies `t.root φ`. -/
theorem IdxResTree.sound {m n : Nat} {φ : Fin m → HClause n} {t : IdxResTree m n}
    (hv : t.Valid φ) {v : BoolVec n} (hleaf : ∀ idx ∈ t.leafIndices, (φ idx).eval v = true) :
    (t.root φ).eval v = true := by
  induction t with
  | leaf idx => exact hleaf idx (by simp [IdxResTree.leafIndices])
  | node piv c l r ihl ihr =>
    obtain ⟨hlv, hrv, _, hstep⟩ := hv
    have hl := ihl hlv (fun idx hi => hleaf idx (by simp [IdxResTree.leafIndices, hi]))
    have hr := ihr hrv (fun idx hi => hleaf idx (by simp [IdxResTree.leafIndices, hi]))
    rcases hstep with ⟨hres, heqv⟩ | ⟨hres, heqv⟩
    · exact (clause_eval_of_eqv heqv v).trans (resolveClause_sound hres hl hr)
    · exact (clause_eval_of_eqv heqv v).trans (resolveClause_sound hres hr hl)

/-- Translate an `IdxResTree m n` directly into a pure `PNP.BussK14.ResTree` (zero `lemmaLeaf`s). -/
def IdxResTree.toBussTree {m n : Nat} (φ : Fin m → HClause n) : IdxResTree m n → BussK14.ResTree
  | .leaf idx => .axiomLeaf (φ idx).toBussClause
  | .node piv c l r =>
    let bPiv : BussK14.Lit := ⟨piv.val, (l.root φ).pos.contains piv⟩
    .node bPiv c.toBussClause (l.toBussTree φ) (r.toBussTree φ)

/-- Root agreement between `IdxResTree.toBussTree` and `HClause.toBussClause`. -/
theorem IdxResTree.toBussTree_root {m n : Nat} (φ : Fin m → HClause n) (t : IdxResTree m n) :
    (t.toBussTree φ).root = (t.root φ).toBussClause := by
  cases t <;> rfl

/-- Regularity preservation from `IdxResTree` to `PNP.BussK14.ResTree`. -/
theorem IdxResTree.toBussTree_regular {m n : Nat} (φ : Fin m → HClause n)
    (banned : List (Fin n)) (t : IdxResTree m n) (hreg : t.IsRegularFrom banned) :
    (t.toBussTree φ).IsRegularFrom (banned.map Fin.val) := by
  induction t generalizing banned with
  | leaf _ => trivial
  | node piv c l r ihl ihr =>
    obtain ⟨hp, hl, hr⟩ := hreg
    refine ⟨fun hm => ?_, ihl (piv :: banned) hl, ihr (piv :: banned) hr⟩
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
    exact hp (Fin.ext he ▸ hu)

private theorem mem_toBussClause_iff {n : Nat} {c : HClause n} {l : BussK14.Lit} :
    l ∈ c.toBussClause ↔
      (∃ i ∈ c.pos, l = ⟨i.val, true⟩) ∨ (∃ i ∈ c.neg, l = ⟨i.val, false⟩) := by
  dsimp only [HClause.toBussClause]
  rw [List.mem_append, List.mem_map, List.mem_map]
  exact ⟨by rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exact Or.inl ⟨i, hi, rfl⟩; exact Or.inr ⟨i, hi, rfl⟩,
    by rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exact Or.inl ⟨i, hi, rfl⟩; exact Or.inr ⟨i, hi, rfl⟩⟩

private theorem resolveClause_toBuss_eqv {n : Nat} {x : Fin n} {c₁ c₂ c : HClause n}
    (posLeft : Bool)
    (hpiv : if posLeft then x ∈ c₁.pos ∧ x ∈ c₂.neg else x ∈ c₁.neg ∧ x ∈ c₂.pos)
    (hwf₁ : c₁.WF) (hwf₂ : c₂.WF)
    (heqv : clauseEqv c (resolveClause x c₁ c₂)) :
    BussK14.ValidRule .strict ⟨x.val, posLeft⟩ c₁.toBussClause c₂.toBussClause c.toBussClause := by
  let piv : BussK14.Lit := ⟨x.val, posLeft⟩
  have h1in : piv ∈ c₁.toBussClause := by
    apply mem_toBussClause_iff.mpr
    cases posLeft
    · exact Or.inr ⟨x, hpiv.1, rfl⟩
    · exact Or.inl ⟨x, hpiv.1, rfl⟩
  have h2in : piv.neg ∈ c₂.toBussClause := by
    apply mem_toBussClause_iff.mpr
    cases posLeft
    · exact Or.inl ⟨x, hpiv.2, rfl⟩
    · exact Or.inr ⟨x, hpiv.2, rfl⟩
  have h1nin : piv.neg ∉ c₁.toBussClause := by
    intro hm
    rcases mem_toBussClause_iff.mp hm with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · cases posLeft
      · have hiv : x = i := Fin.ext (by simpa [piv, Lit.neg] using congrArg BussK14.Lit.var he)
        exact hwf₁.2.2 x (hiv ▸ hi) hpiv.1
      · simp [piv, Lit.neg] at he
    · cases posLeft
      · simp [piv, Lit.neg] at he
      · have hiv : x = i := Fin.ext (by simpa [piv, Lit.neg] using congrArg BussK14.Lit.var he)
        exact hwf₁.2.2 x hpiv.1 (hiv ▸ hi)
  have h2nin : piv ∉ c₂.toBussClause := by
    intro hm
    rcases mem_toBussClause_iff.mp hm with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · cases posLeft
      · simp [piv] at he
      · have hiv : x = i := Fin.ext (by simpa [piv] using congrArg BussK14.Lit.var he)
        exact hwf₂.2.2 x (hiv ▸ hi) hpiv.2
    · cases posLeft
      · have hiv : x = i := Fin.ext (by simpa [piv] using congrArg BussK14.Lit.var he)
        exact hwf₂.2.2 x hpiv.2 (hiv ▸ hi)
      · simp [piv] at he
  refine ⟨h1nin, h2nin, h1in, h2in, fun l => ?_⟩
  rw [mem_toBussClause_iff, BussK14.mem_resolventList_iff, mem_toBussClause_iff, mem_toBussClause_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨h12, hne⟩ := mem_resolveClause_pos_iff.mp ((heqv.1 i).mp hi)
      have hlne : (⟨i.val, true⟩ : BussK14.Lit) ≠ piv := fun he =>
        hne (Fin.ext (congrArg BussK14.Lit.var he))
      have hlnne : (⟨i.val, true⟩ : BussK14.Lit) ≠ piv.neg := fun he =>
        hne (Fin.ext (congrArg BussK14.Lit.var he))
      rcases h12 with h1 | h2
      · exact Or.inl ⟨Or.inl ⟨i, h1, rfl⟩, hlne⟩
      · exact Or.inr ⟨Or.inl ⟨i, h2, rfl⟩, hlnne⟩
    · obtain ⟨h12, hne⟩ := mem_resolveClause_neg_iff.mp ((heqv.2 i).mp hi)
      have hlne : (⟨i.val, false⟩ : BussK14.Lit) ≠ piv := fun he =>
        hne (Fin.ext (congrArg BussK14.Lit.var he))
      have hlnne : (⟨i.val, false⟩ : BussK14.Lit) ≠ piv.neg := fun he =>
        hne (Fin.ext (congrArg BussK14.Lit.var he))
      rcases h12 with h1 | h2
      · exact Or.inl ⟨Or.inr ⟨i, h1, rfl⟩, hlne⟩
      · exact Or.inr ⟨Or.inr ⟨i, h2, rfl⟩, hlnne⟩
  · rintro (⟨⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, hne⟩ | ⟨⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, hne⟩)
    · have hix : i ≠ x := fun heq => by
        subst heq; cases posLeft
        · exact hwf₁.2.2 i hi hpiv.1
        · exact hne rfl
      exact Or.inl ⟨i, (heqv.1 i).mpr (mem_resolveClause_pos_iff.mpr ⟨Or.inl hi, hix⟩), rfl⟩
    · have hix : i ≠ x := fun heq => by
        subst heq; cases posLeft
        · exact hne rfl
        · exact hwf₁.2.2 i hpiv.1 hi
      exact Or.inr ⟨i, (heqv.2 i).mpr (mem_resolveClause_neg_iff.mpr ⟨Or.inl hi, hix⟩), rfl⟩
    · have hix : i ≠ x := fun heq => by
        subst heq; cases posLeft
        · exact hne rfl
        · exact hwf₂.2.2 i hi hpiv.2
      exact Or.inl ⟨i, (heqv.1 i).mpr (mem_resolveClause_pos_iff.mpr ⟨Or.inr hi, hix⟩), rfl⟩
    · have hix : i ≠ x := fun heq => by
        subst heq; cases posLeft
        · exact hwf₂.2.2 i hpiv.2 hi
        · exact hne rfl
      exact Or.inr ⟨i, (heqv.2 i).mpr (mem_resolveClause_neg_iff.mpr ⟨Or.inr hi, hix⟩), rfl⟩

/-- Every valid regular `IdxResTree` translates to a `PNP.BussK14.IsRegRTL` derivation. -/
theorem IdxResTree.toBussTree_isRegRTL {m n : Nat} (φ : Fin m → HClause n)
    (t : IdxResTree m n) (hv : t.Valid φ) (hreg : t.IsRegularFrom (clauseVars (t.root φ))) :
    BussK14.IsRegRTL (List.ofFn fun i => (φ i).toBussClause)
      (t.toBussTree φ) (t.root φ).toBussClause := by
  have hval : ∀ lIn : List BussK14.Clause, ∀ s : IdxResTree m n, s.Valid φ →
      (s.toBussTree φ).ValidDeriv .regRTL (List.ofFn fun i => (φ i).toBussClause) lIn := by
    intro lIn s hs
    induction s generalizing lIn with
    | leaf idx =>
      exact ⟨(φ idx).toBussClause, List.mem_ofFn.mpr ⟨idx, rfl⟩, BussK14.Clause.eqv_refl _⟩
    | node piv c l r ihl ihr =>
      obtain ⟨hlv, hrv, _, hstep⟩ := hs
      refine ⟨ihl lIn hlv, ihr _ hrv, ?_⟩
      dsimp only [ProofMode.rule]
      rw [IdxResTree.toBussTree_root, IdxResTree.toBussTree_root]
      rcases hstep with ⟨hres, heqv⟩ | ⟨hres, heqv⟩
      · have hpos : (l.root φ).pos.contains piv = true := contains_true_iff_mem.mpr hres.2.2.1
        rw [hpos]
        exact resolveClause_toBuss_eqv true ⟨hres.2.2.1, hres.2.2.2.1⟩ hres.1 hres.2.1 heqv
      · have hnpos : (l.root φ).pos.contains piv = false := by
          cases hc : (l.root φ).pos.contains piv
          · rfl
          · exact absurd (contains_true_iff_mem.mp hc) (fun hp => hres.2.1.2.2 piv hp hres.2.2.2.1)
        rw [hnpos]
        have heqv' : clauseEqv c (resolveClause piv (l.root φ) (r.root φ)) := by
          refine ⟨fun i => (heqv.1 i).trans ?_, fun i => (heqv.2 i).trans ?_⟩
          · rw [mem_resolveClause_pos_iff, mem_resolveClause_pos_iff, or_comm]
          · rw [mem_resolveClause_neg_iff, mem_resolveClause_neg_iff, or_comm]
        exact resolveClause_toBuss_eqv false ⟨hres.2.2.2.1, hres.2.2.1⟩ hres.2.1 hres.1 heqv'
  refine ⟨hval [] t hv, ?_, by rw [IdxResTree.toBussTree_root]; exact BussK14.Clause.eqv_refl _⟩
  have hsub : ∀ v, v ∈ (t.root φ).toBussClause.vars →
      v ∈ (clauseVars (t.root φ)).map Fin.val := by
    intro v hv'
    obtain ⟨l, hl, rfl⟩ := BussK14.mem_vars_iff.mp hv'
    rcases mem_toBussClause_iff.mp hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact List.mem_map.mpr ⟨i, mem_clauseVars_iff.mpr (Or.inl hi), rfl⟩
    · exact List.mem_map.mpr ⟨i, mem_clauseVars_iff.mpr (Or.inr hi), rfl⟩
  exact (IdxResTree.toBussTree_regular φ (clauseVars (t.root φ)) t hreg).mono hsub

private def falsifiedClause {n : Nat} (ρ : PartialAssign n) : HClause n where
  pos := (List.finRange n).filter (fun i => ρ i == some false)
  neg := (List.finRange n).filter (fun i => ρ i == some true)

private theorem falsifiedClause_WF {n : Nat} (ρ : PartialAssign n) : (falsifiedClause ρ).WF := by
  refine ⟨(List.nodup_finRange n).filter _, (List.nodup_finRange n).filter _, fun i hp hn => ?_⟩
  have h1 := (List.mem_filter.mp hp).2
  have h2 := (List.mem_filter.mp hn).2
  cases hρ : ρ i with
  | none => simp [hρ] at h1
  | some b => cases b <;> simp [hρ] at h1 h2

private theorem mem_falsifiedClause_pos {n : Nat} {ρ : PartialAssign n} {i : Fin n} :
    i ∈ (falsifiedClause ρ).pos ↔ ρ i = some false := by
  simp [falsifiedClause, List.mem_filter, List.mem_finRange]

private theorem mem_falsifiedClause_neg {n : Nat} {ρ : PartialAssign n} {i : Fin n} :
    i ∈ (falsifiedClause ρ).neg ↔ ρ i = some true := by
  simp [falsifiedClause, List.mem_filter, List.mem_finRange]

private theorem lemma2_1_aux {m n : Nat} (φ : Fin m → HClause n) (hφ : ∀ i, (φ i).WF) :
    ∀ (rem : List (Fin n)) (ρ : PartialAssign n),
      rem.Nodup →
      (∀ i : Fin n, i ∈ rem ↔ ρ i = none) →
      (∀ v : BoolVec n, (∀ i b, ρ i = some b → v i = b) → ∃ i : Fin m, (φ i).eval v = false) →
      ∃ t : IdxResTree m n, t.Valid φ ∧ t.IsRegularFrom [] ∧
        (∀ w ∈ t.resolvedVars, w ∈ rem) ∧
        clauseSubsumes (t.root φ) (falsifiedClause ρ)
  | [], ρ, _, hdom, hunsat => by
    let v : BoolVec n := fun i => (ρ i).getD false
    have hag : ∀ i b, ρ i = some b → v i = b := fun i b hb => by simp [v, hb]
    obtain ⟨idx, hfalse⟩ := hunsat v hag
    obtain ⟨hvp, hvn⟩ := HClause.eval_eq_false_iff.mp hfalse
    refine ⟨.leaf idx, hφ idx, trivial, fun _ hm => absurd hm List.not_mem_nil, ?_⟩
    constructor
    · intro i hi
      have hnone : ρ i ≠ none := fun hn => List.not_mem_nil ((hdom i).mpr hn)
      cases hρ : ρ i with
      | none => exact absurd hρ hnone
      | some b =>
        have hvi : v i = b := hag i b hρ
        rw [hvp i hi] at hvi; subst hvi; exact mem_falsifiedClause_pos.mpr hρ
    · intro i hi
      have hnone : ρ i ≠ none := fun hn => List.not_mem_nil ((hdom i).mpr hn)
      cases hρ : ρ i with
      | none => exact absurd hρ hnone
      | some b =>
        have hvi : v i = b := hag i b hρ
        rw [hvn i hi] at hvi; subst hvi; exact mem_falsifiedClause_neg.mpr hρ
  | z :: zs, ρ, hnd, hdom, hunsat => by
    obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hnd
    have hz_none : ρ z = none := (hdom z).mp (List.mem_cons_self ..)
    let ρF : PartialAssign n := fun i => if i = z then some false else ρ i
    let ρT : PartialAssign n := fun i => if i = z then some true else ρ i
    have hdomF : ∀ i, i ∈ zs ↔ ρF i = none := fun i => by
      dsimp only [ρF]
      by_cases hiz : i = z
      · subst hiz; simp [hz_nin]
      · simp [hiz, ← hdom i, List.mem_cons]
    have hdomT : ∀ i, i ∈ zs ↔ ρT i = none := fun i => by
      dsimp only [ρT]
      by_cases hiz : i = z
      · subst hiz; simp [hz_nin]
      · simp [hiz, ← hdom i, List.mem_cons]
    have huF : ∀ v : BoolVec n, (∀ i b, ρF i = some b → v i = b) → ∃ i, (φ i).eval v = false :=
      fun v hv => hunsat v fun i b hi => hv i b (by
        dsimp only [ρF]; split
        · rename_i heq; subst heq; rw [hi] at hz_none; cases hz_none
        · exact hi)
    have huT : ∀ v : BoolVec n, (∀ i b, ρT i = some b → v i = b) → ∃ i, (φ i).eval v = false :=
      fun v hv => hunsat v fun i b hi => hv i b (by
        dsimp only [ρT]; split
        · rename_i heq; subst heq; rw [hi] at hz_none; cases hz_none
        · exact hi)
    obtain ⟨t₁, hv1, hr1, hrv1, hs1⟩ := lemma2_1_aux φ hφ zs ρF hzs_nd hdomF huF
    obtain ⟨t₂, hv2, hr2, hrv2, hs2⟩ := lemma2_1_aux φ hφ zs ρT hzs_nd hdomT huT
    by_cases hz1 : z ∈ (t₁.root φ).pos
    · by_cases hz2 : z ∈ (t₂.root φ).neg
      · have hres : CanResolve z (t₁.root φ) (t₂.root φ) := by
          refine ⟨t₁.root_WF hv1, t₂.root_WF hv2, hz1, hz2, fun y hynz => ⟨?_, ?_⟩⟩
          · rintro ⟨hp1, hn2⟩
            have h1 := mem_falsifiedClause_pos.mp (hs1.1 y hp1)
            have h2 := mem_falsifiedClause_neg.mp (hs2.2 y hn2)
            simp only [ρF, ρT, hynz, ↓reduceIte] at h1 h2; rw [h1] at h2; cases h2
          · rintro ⟨hn1, hp2⟩
            have h1 := mem_falsifiedClause_neg.mp (hs1.2 y hn1)
            have h2 := mem_falsifiedClause_pos.mp (hs2.1 y hp2)
            simp only [ρF, ρT, hynz, ↓reduceIte] at h1 h2; rw [h1] at h2; cases h2
        let res := resolveClause z (t₁.root φ) (t₂.root φ)
        refine ⟨.node z res t₁ t₂, ⟨hv1, hv2, resolveClause_WF hres, Or.inl ⟨hres, clauseEqv_refl _⟩⟩,
          ⟨List.not_mem_nil, IdxResTree.isRegularFrom_of_disjoint hr1 ?_,
            IdxResTree.isRegularFrom_of_disjoint hr2 ?_⟩, ?_, ?_⟩
        · intro w hw hm; simp only [List.mem_singleton] at hm; subst hm
          exact hz_nin (hrv1 w hw)
        · intro w hw hm; simp only [List.mem_singleton] at hm; subst hm
          exact hz_nin (hrv2 w hw)
        · intro w hw; simp only [IdxResTree.resolvedVars, List.mem_cons, List.mem_append] at hw
          rcases hw with rfl | h | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hrv1 w h)
          · exact List.mem_cons_of_mem _ (hrv2 w h)
        · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · obtain ⟨h12, hne⟩ := mem_resolveClause_pos_iff.mp hi
            apply mem_falsifiedClause_pos.mpr
            rcases h12 with h | h
            · have := mem_falsifiedClause_pos.mp (hs1.1 i h); simpa [ρF, hne] using this
            · have := mem_falsifiedClause_pos.mp (hs2.1 i h); simpa [ρT, hne] using this
          · obtain ⟨h12, hne⟩ := mem_resolveClause_neg_iff.mp hi
            apply mem_falsifiedClause_neg.mpr
            rcases h12 with h | h
            · have := mem_falsifiedClause_neg.mp (hs1.2 i h); simpa [ρF, hne] using this
            · have := mem_falsifiedClause_neg.mp (hs2.2 i h); simpa [ρT, hne] using this
      · refine ⟨t₂, hv2, hr2, fun w hw => List.mem_cons_of_mem _ (hrv2 w hw),
          fun i hi => ?_, fun i hi => ?_⟩
        · have hne : i ≠ z := fun heq => by
            subst heq
            have h1 := mem_falsifiedClause_pos.mp (hs2.1 i hi)
            simp [ρT] at h1
          have := mem_falsifiedClause_pos.mp (hs2.1 i hi)
          exact mem_falsifiedClause_pos.mpr (by simpa [ρT, hne] using this)
        · have hne : i ≠ z := fun heq => by subst heq; exact hz2 hi
          have := mem_falsifiedClause_neg.mp (hs2.2 i hi)
          exact mem_falsifiedClause_neg.mpr (by simpa [ρT, hne] using this)
    · refine ⟨t₁, hv1, hr1, fun w hw => List.mem_cons_of_mem _ (hrv1 w hw),
        fun i hi => ?_, fun i hi => ?_⟩
      · have hne : i ≠ z := fun heq => by subst heq; exact hz1 hi
        have := mem_falsifiedClause_pos.mp (hs1.1 i hi)
        exact mem_falsifiedClause_pos.mpr (by simpa [ρF, hne] using this)
      · have hne : i ≠ z := fun heq => by
          subst heq
          have h1 := mem_falsifiedClause_neg.mp (hs1.2 i hi)
          simp [ρF] at h1
        have := mem_falsifiedClause_neg.mp (hs1.2 i hi)
        exact mem_falsifiedClause_neg.mpr (by simpa [ρF, hne] using this)

/-- **Lemma 2.1 (Regular Tree-Like Resolution of Implicates):** any non-tautological implicate `C`
of `φ : Fin m → HClause n` has a subclause `D ⊆ C` derivable from `φ` by a regular tree-like
resolution derivation `T` (both as `IdxResTree` and `PNP.BussK14.IsRegRTL`) resolving no variable
occurring in `C`. -/
theorem lemma2_1_regTreeRes_of_implicate {m n : Nat} (φ : Fin m → HClause n) (hφ : ∀ i, (φ i).WF)
    {C : HClause n} (hCwf : C.WF) (himp : ∀ v : BoolVec n, (∀ i, (φ i).eval v = true) → C.eval v = true) :
    ∃ t : IdxResTree m n, t.Valid φ ∧ t.IsRegularFrom (clauseVars C) ∧
      clauseSubsumes (t.root φ) C ∧
      BussK14.IsRegRTL (List.ofFn fun i => (φ i).toBussClause)
        (t.toBussTree φ) (t.root φ).toBussClause := by
  let ρ₀ : PartialAssign n := fun i =>
    if C.pos.contains i then some false else if C.neg.contains i then some true else none
  let rem := (List.finRange n).filter (fun i => !clauseHasVar C i)
  have hnd : rem.Nodup := (List.nodup_finRange n).filter _
  have hdom : ∀ i, i ∈ rem ↔ ρ₀ i = none := fun i => by
    dsimp only [rem, ρ₀]
    rw [List.mem_filter]
    constructor
    · intro ⟨_, hnv⟩
      have hcf : clauseHasVar C i = false := by
        cases h : clauseHasVar C i; rfl; simp [h] at hnv
      obtain ⟨hnp, hnn⟩ := clauseHasVar_eq_false_iff.mp hcf
      simp [List.contains_eq_mem, hnp, hnn]
    · intro hρ
      refine ⟨List.mem_finRange i, ?_⟩
      by_cases hp : i ∈ C.pos
      · simp [List.contains_eq_mem, hp] at hρ
      · by_cases hn : i ∈ C.neg
        · simp [List.contains_eq_mem, hp, hn] at hρ
        · have hcf := clauseHasVar_eq_false_iff.mpr ⟨hp, hn⟩
          simp [hcf]
  have hunsat : ∀ v : BoolVec n, (∀ i b, ρ₀ i = some b → v i = b) →
      ∃ i : Fin m, (φ i).eval v = false := by
    intro v hv
    by_cases hall : ∀ i, (φ i).eval v = true
    · exfalso
      have hct := himp v hall
      rcases HClause.eval_eq_true_iff.mp hct with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
      · have hρ : ρ₀ i = some false := by simp [ρ₀, List.contains_eq_mem, hi]
        have hf := hv i false hρ; rw [hf] at hvi; cases hvi
      · have hnp : i ∉ C.pos := fun hp' => hCwf.2.2 i hp' hi
        have hρ : ρ₀ i = some true := by simp [ρ₀, List.contains_eq_mem, hnp, hi]
        have hf := hv i true hρ; rw [hf] at hvi; cases hvi
    · exact Classical.byContradiction fun hnone => hall fun i => by
        cases he : (φ i).eval v; exact absurd ⟨i, he⟩ hnone; rfl
  obtain ⟨t, hv, hr0, hrv, hsub⟩ := lemma2_1_aux φ hφ rem ρ₀ hnd hdom hunsat
  have hfc_sub : clauseSubsumes (falsifiedClause ρ₀) C := by
    constructor
    · intro i hi
      have hρ := mem_falsifiedClause_pos.mp hi
      dsimp only [ρ₀] at hρ
      by_cases hp : i ∈ C.pos
      · exact hp
      · by_cases hn : i ∈ C.neg <;> simp [List.contains_eq_mem, hp, hn] at hρ
    · intro i hi
      have hρ := mem_falsifiedClause_neg.mp hi
      dsimp only [ρ₀] at hρ
      by_cases hp : i ∈ C.pos
      · simp [List.contains_eq_mem, hp] at hρ
      · by_cases hn : i ∈ C.neg
        · exact hn
        · simp [List.contains_eq_mem, hp, hn] at hρ
  have hsubC : clauseSubsumes (t.root φ) C := clauseSubsumes_trans hsub hfc_sub
  have hregC : t.IsRegularFrom (clauseVars C) :=
    IdxResTree.isRegularFrom_of_disjoint hr0 fun w hw hm => by
      have h1 := List.mem_filter.mp (hrv w hw) |>.2
      have h2 := clauseHasVar_eq_true_iff.mpr (mem_clauseVars_iff.mp hm)
      rw [h2] at h1; cases h1
  have hregR : t.IsRegularFrom (clauseVars (t.root φ)) :=
    hregC.mono fun v hv' => mem_clauseVars_iff.mpr (by
      rcases mem_clauseVars_iff.mp hv' with hp | hn
      · exact Or.inl (hsubC.1 v hp)
      · exact Or.inr (hsubC.2 v hn))
  exact ⟨t, hv, hregC, hsubC, IdxResTree.toBussTree_isRegRTL φ t hv hregR⟩

/-- **Lemma 2.1 (Prime Implicate Completeness):** every prime implicate `C` of `φ` can be derived
(up to `clauseEqv`) by a regular tree-like resolution derivation `T` from `φ`. -/
theorem lemma2_1_prime_implicate {m n : Nat} (φ : Fin m → HClause n) (hφ : ∀ i, (φ i).WF)
    {C : HClause n} (hp : IsPrimeImplicate (fun v => CNF.eval (List.ofFn φ) v) C) :
    ∃ t : IdxResTree m n, t.Valid φ ∧ t.IsRegularFrom (clauseVars C) ∧
      clauseEqv (t.root φ) C ∧
      BussK14.IsRegRTL (List.ofFn fun i => (φ i).toBussClause)
        (t.toBussTree φ) C.toBussClause := by
  have himp : ∀ v : BoolVec n, (∀ i, (φ i).eval v = true) → C.eval v = true := fun v hall =>
    hp.1.2 v (cnf_eval_eq_true_iff.mpr fun c hc => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; exact hall i)
  obtain ⟨t, hv, hreg, hsub, hbuss⟩ := lemma2_1_regTreeRes_of_implicate φ hφ hp.1.1 himp
  have hroot_imp : IsImplicate (fun v => CNF.eval (List.ofFn φ) v) (t.root φ) := by
    refine ⟨t.root_WF hv, fun v hv_cnf => t.sound hv fun idx _ => ?_⟩
    exact cnf_eval_eq_true_iff.mp hv_cnf (φ idx) (List.mem_ofFn.mpr ⟨idx, rfl⟩)
  have hback := isPrimeImplicate_minimal hp hroot_imp hsub
  have heqv : clauseEqv (t.root φ) C := clauseEqv_iff_subsumes.mpr ⟨hsub, hback⟩
  have heqvB : BussK14.Clause.Eqv (t.toBussTree φ).root C.toBussClause := by
    rw [IdxResTree.toBussTree_root]
    intro l
    rw [mem_toBussClause_iff, mem_toBussClause_iff]
    exact ⟨fun hl => by
        rcases hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exact Or.inl ⟨i, (heqv.1 i).mp hi, rfl⟩
        · exact Or.inr ⟨i, (heqv.2 i).mp hi, rfl⟩,
      fun hl => by
        rcases hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exact Or.inl ⟨i, (heqv.1 i).mpr hi, rfl⟩
        · exact Or.inr ⟨i, (heqv.2 i).mpr hi, rfl⟩⟩
  exact ⟨t, hv, hreg, heqv, hbuss.1,
    (IdxResTree.toBussTree_regular φ (clauseVars C) t hreg).mono (fun v hv' => by
      obtain ⟨l, hl, rfl⟩ := BussK14.mem_vars_iff.mp hv'
      rcases mem_toBussClause_iff.mp hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact List.mem_map.mpr ⟨i, mem_clauseVars_iff.mpr (Or.inl hi), rfl⟩
      · exact List.mem_map.mpr ⟨i, mem_clauseVars_iff.mpr (Or.inr hi), rfl⟩),
    heqvB⟩

/-! ## Section 3: Matched CNF Formulas and Trivial Satisfiability -/

/-- A bipartite matching from active clause indices (`active : Fin m → Bool`) to variables
(`Fin n`) satisfying incidence `adj : Fin m → Fin n → Bool`. -/
def IsPartialBipMatching {m n : Nat} (adj : Fin m → Fin n → Bool)
    (active : Fin m → Bool) (M : Fin m → Fin n) : Prop :=
  (∀ i : Fin m, active i = true → adj i (M i) = true) ∧
  (∀ i₁ i₂ : Fin m, active i₁ = true → active i₂ = true → M i₁ = M i₂ → i₁ = i₂)

/-- A full bipartite matching on `Fin m` into `Fin n` with adjacency `adj`. -/
def IsBipMatching {m n : Nat} (adj : Fin m → Fin n → Bool) (M : Fin m → Fin n) : Prop :=
  (∀ i : Fin m, adj i (M i) = true) ∧ Function.Injective M

/-- Equivalence between `IsBipMatching` and `IsPartialBipMatching` with `active = allOnes`. -/
theorem isBipMatching_iff_partial {m n : Nat} (adj : Fin m → Fin n → Bool) (M : Fin m → Fin n) :
    IsBipMatching adj M ↔ IsPartialBipMatching adj (fun _ => true) M :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun i _ => h1 i, fun _ _ _ _ h => h2 h⟩,
   fun ⟨h1, h2⟩ => ⟨fun i => h1 i rfl, fun _ _ h => h2 _ _ rfl rfl h⟩⟩

/-- Incidence matrix of an indexed CNF `φ : Fin m → HClause n`. -/
def icnfAdj {m n : Nat} (φ : Fin m → HClause n) : Fin m → Fin n → Bool :=
  fun i j => clauseHasVar (φ i) j

/-- `M` is a matching for indexed CNF `φ : Fin m → HClause n`. -/
def IsICNFMatching {m n : Nat} (φ : Fin m → HClause n) (M : Fin m → Fin n) : Prop :=
  IsBipMatching (icnfAdj φ) M

/-- Decidable check for `IsICNFMatching`. -/
instance instDecidableIsICNFMatching {m n : Nat} (φ : Fin m → HClause n) (M : Fin m → Fin n) :
    Decidable (IsICNFMatching φ M) :=
  inferInstanceAs (Decidable ((∀ i : Fin m, icnfAdj φ i (M i) = true) ∧
    (∀ i₁ i₂ : Fin m, M i₁ = M i₂ → i₁ = i₂)))

/-- Indexed CNF `φ` is matched iff its incidence graph has a matching covering all clauses. -/
def IsMatchedICNF {m n : Nat} (φ : Fin m → HClause n) : Prop :=
  ∃ M : Fin m → Fin n, IsICNFMatching φ M

/-- List-based CNF `φ : CNF n` is matched iff its indexed clause family `fun i => φ[i]` is matched. -/
def IsMatchedCNF {n : Nat} (φ : CNF n) : Prop :=
  IsMatchedICNF (fun i : Fin φ.length => φ[i.val])

/-- Trivial satisfiability of any matched indexed CNF: assign each matched variable `M i` to
satisfy clause `i` (requiring well-formedness / non-tautology). -/
theorem isMatchedICNF_sat {m n : Nat} {φ : Fin m → HClause n} (hφ : ∀ i, (φ i).WF)
    {M : Fin m → Fin n} (hM : IsICNFMatching φ M) :
    ∃ v : BoolVec n, ∀ i : Fin m, (φ i).eval v = true := by
  let v : BoolVec n := fun j =>
    (List.finRange m).any (fun i => decide (M i = j) && (φ i).pos.contains j)
  refine ⟨v, fun i => ?_⟩
  have hvar : clauseHasVar (φ i) (M i) = true := hM.1 i
  rcases clauseHasVar_eq_true_iff.mp hvar with hp | hn
  · have hvi : v (M i) = true := by
      dsimp only [v]
      exact List.any_eq_true.mpr ⟨i, List.mem_finRange i,
        by simp [List.contains_eq_mem, hp]⟩
    exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨M i, hp, hvi⟩)
  · have hvi : v (M i) = false := by
      cases hv : v (M i)
      · rfl
      · exfalso
        dsimp only [v] at hv
        obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hk
        have hki : k = i := hM.2 hk.1
        subst hki
        exact (hφ k).2.2 (M k) hk.2 hn
    exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨M i, hn, hvi⟩)

/-- Every matched well-formed `CNF n` is satisfiable. -/
theorem isMatchedCNF_sat {n : Nat} {φ : CNF n} (hwf : φ.WF) (hm : IsMatchedCNF φ) :
    ∃ v : BoolVec n, φ.eval v = true := by
  obtain ⟨M, hM⟩ := hm
  obtain ⟨v, hv⟩ := isMatchedICNF_sat (fun i => hwf φ[i.val] (List.getElem_mem i.isLt)) hM
  refine ⟨v, cnf_eval_eq_true_iff.mpr fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  exact hv ⟨k, hk⟩

/-- Every sublist of a matched CNF is matched (restriction of the matching). -/
theorem isMatchedCNF_of_sublist {n : Nat} {φ ψ : CNF n}
    (hsub : ψ.Sublist φ) (hm : IsMatchedCNF φ) : IsMatchedCNF ψ := by
  suffices hmap : ∀ {l₁ l₂ : CNF n}, l₁.Sublist l₂ →
      ∃ f : Fin l₁.length → Fin l₂.length,
        Function.Injective f ∧ ∀ i : Fin l₁.length, l₁[i.val] = l₂[(f i).val] by
    obtain ⟨f, hf_inj, hf_eq⟩ := hmap hsub
    obtain ⟨M, hM⟩ := hm
    refine ⟨fun i => M (f i), fun i => ?_, fun i₁ i₂ he => hf_inj (hM.2 he)⟩
    dsimp only [icnfAdj]
    rw [hf_eq i]
    exact hM.1 (f i)
  intro l₁ l₂ hs
  induction hs with
  | slnil => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons _ _ ih =>
    obtain ⟨f, hinj, heq⟩ := ih
    exact ⟨fun i => (f i).succ, fun _ _ h => hinj (Fin.succ_inj.mp h), fun i => heq i⟩
  | cons_cons _ _ ih =>
    obtain ⟨f, hinj, heq⟩ := ih
    refine ⟨Fin.cases 0 (fun i => (f i).succ), ?_, Fin.cases rfl (fun i => heq i)⟩
    intro i₁ i₂ he
    cases i₁ using Fin.cases <;> cases i₂ using Fin.cases
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ] at he; exact absurd he (Fin.succ_ne_zero _).symm
    · simp only [Fin.cases_zero, Fin.cases_succ] at he; exact absurd he (Fin.succ_ne_zero _)
    · simp only [Fin.cases_succ] at he; exact congrArg Fin.succ (hinj (Fin.succ_inj.mp he))

/-- Erasing an index from a matched CNF yields a matched CNF. -/
theorem isMatchedCNF_eraseIdx {n : Nat} {φ : CNF n} (k : Nat) (hm : IsMatchedCNF φ) :
    IsMatchedCNF (φ.eraseIdx k) :=
  isMatchedCNF_of_sublist (List.eraseIdx_sublist φ k) hm

/-- Filtering clauses from a matched CNF preserves matchedness. -/
theorem isMatchedCNF_filter {n : Nat} {φ : CNF n} (p : HClause n → Bool) (hm : IsMatchedCNF φ) :
    IsMatchedCNF (φ.filter p) :=
  isMatchedCNF_of_sublist List.filter_sublist hm

end PNP.CepekGK14
