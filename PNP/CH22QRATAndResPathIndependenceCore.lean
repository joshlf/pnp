/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantifiedRATProofSystemCore
import PNP.QuantifiedFregeGCore

/-!
# Chew–Heule (`CH '22`) Full `QRAT + EUR`, Resolution-Path Independence, & `G` QBF Instantiation Core

This module lays the core infrastructure for formalizing Leroy Chew and Marijn J. H. Heule,
*Relating Existing Powerful Proof Systems for QBF*, SAT 2022, LIPIcs Vol. 236, pp. 10:1–10:22
(`doi:10.4230/LIPIcs.SAT.2022.10`) and ECCC TR20-159:

1. **Full `QRAT` Calculus (`ATA`, `ATE`, `QRATA`, `QRATE`, `QRATU`, `UR`, `EUR`) &
   Resolution-Path Fixpoints (`Section 1`):**
   - Extends `PNP.QuantifiedRATProofSystemCore` (`QClause`, `rupCheck`, `atCheck`, `outerPart`,
     `hasQRAT`) with computable resolution-path fixpoints `resPathLits` and `resPathClauses`
     (`Def 6`), Extended Universal Reduction `eurCheck` (`Def 7`, normalized to `∀u`), and unified
     `FullQRATStep`, `FullQRATRefutation` (false QBFs), and `FullQRATTrueProof` (true QBFs).
   - Proves fixpoint closure, path-reversal disjointness (`L₁ ∩ ¬L₂ = ∅`), entry-literal
     uniqueness on overlapping clauses `ϕ₁ ∩ ϕ₂`, non-membership bounds for `ϕ₁ \ ϕ₂` and
     `ϕ₂ \ ϕ₁`, and the `EUR` fixpoint bijection `C(ϕ ∧ (C ∨ l), {C ∨ l}, S) ↔ C(ϕ ∧ C, {C}, S)`.
2. **Locally-Nameless `PCNF → QForm` Encoder (`Section 2`):**
   - Encodes literals, clauses, matrices, and quantifier prefixes into
     `PNP.QuantifiedFregeG.QForm` via `closeOne`, proving exact Boolean equivalence
     `qEval ρ (wrapPrefix P (matrixToQForm M)) = evalPrefixAux P M ρ` and substitution
     identities `openQ 0 B (closeOne 0 v φ) = substOneFVar v B φ`.
3. **`FullGProof` Combinators (`Section 3`):**
   - Builds `FullGProof` (`GDAGProofBound none`) primitive line constructors, unary/binary
     composition helpers, linear-line general structural closure (`fullGStruct`), n-ary
     conjunction/disjunction combinators (`fullGConjRList`, `fullGDisjLList`,
     `fullGConjProjMem`, `fullGDisjInjMem`), and double-negation bridges (`fullGDNElim`,
     `fullGDNIntro`) directly on live `PNP.QuantifiedFregeG.FullGProof` (linear-line
     `gDag_allL_qbf`, `gDag_exR_qbf`, and prefix Lemmas 12–15 follow in
     `PNP.CH22GQuantifierRulesCore`).
-/

set_option autoImplicit false

namespace PNP.CH22QRAT

open PNP.QBFProofComplexityCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QuantifiedFregeG

/-! ## Section 1: Resolution-Path Fixpoints and Full `QRAT` (`ATA/E`, `QRATA/E/U`, `EUR`) -/

/-- Existential variables appearing strictly to the right of `u` in prefix `P`. -/
def innerExistVars (P : Prefix) (u : Nat) : Nat → Bool :=
  fun v => isExistVar P v && decide (levelOf P u < levelOf P v)

/-- All `S`-literals initially appearing in clauses of `χ`. -/
def resPathInitLits (χ : List QClause) (S : Nat → Bool) : List QLit :=
  qratDedup ((χ.flatMap fun C => C).filter fun k => S k.var)

/-- One saturation round of resolution-path outgoing `S`-literals over matrix `ϕ`. -/
def resPathStepLits (ϕ : List QClause) (S : Nat → Bool) (L : List QLit) : List QLit :=
  qratDedup (L ++ ϕ.flatMap fun D =>
    (L.filter fun p => decide (qlitNeg p ∈ D)).flatMap fun p =>
      D.filter fun q => decide (q ≠ qlitNeg p) && S q.var)

/-- Deduplicated universe of all literals appearing anywhere in `ϕ` or `χ`. -/
def resPathUniverseLits (ϕ χ : List QClause) : List QLit :=
  qratDedup (χ.flatMap (fun C => C) ++ ϕ.flatMap (fun D => D))

/-- Iterated `resPathStepLits` for `n` steps from initial literal set `L₀`. -/
def resPathIterLits (ϕ : List QClause) (S : Nat → Bool) (L₀ : List QLit) : Nat → List QLit
  | 0 => L₀
  | n + 1 => resPathStepLits ϕ S (resPathIterLits ϕ S L₀ n)

/-- Resolution-path outgoing `S`-literal fixpoint `L(ϕ, χ, S)` (`SAT 2022`, Def. 6). -/
def resPathLits (ϕ χ : List QClause) (S : Nat → Bool) : List QLit :=
  resPathIterLits ϕ S (resPathInitLits χ S) (resPathUniverseLits ϕ χ).length

/-- Resolution-path reachable clause set `C(ϕ, χ, S)` (`SAT 2022`, Def. 6). -/
def resPathClauses (ϕ χ : List QClause) (S : Nat → Bool) : List QClause :=
  let L := resPathLits ϕ χ S
  qratDedup (χ ++ ϕ.filter fun D => L.any fun p => decide (qlitNeg p ∈ D))

/-- Every literal in `resPathInitLits χ S` satisfies `S`. -/
theorem resPathInitLits_S {χ : List QClause} {S : Nat → Bool} {q : QLit}
    (hq : q ∈ resPathInitLits χ S) : S q.var = true := by
  unfold resPathInitLits at hq
  rw [mem_qratDedup, List.mem_filter] at hq
  exact hq.2

/-- Membership characterization for `resPathInitLits`. -/
theorem mem_resPathInitLits_iff {χ : List QClause} {S : Nat → Bool} {q : QLit} :
    q ∈ resPathInitLits χ S ↔ ∃ D ∈ χ, q ∈ D ∧ S q.var = true := by
  unfold resPathInitLits
  rw [mem_qratDedup, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨⟨D, hD, hqD⟩, hS⟩
    exact ⟨D, hD, hqD, hS⟩
  · rintro ⟨D, hD, hqD, hS⟩
    exact ⟨⟨D, hD, hqD⟩, hS⟩

/-- Every literal in `resPathInitLits χ S` lies in `resPathUniverseLits ϕ χ`. -/
theorem resPathInitLits_sub_universe (ϕ χ : List QClause) (S : Nat → Bool) {q : QLit}
    (hq : q ∈ resPathInitLits χ S) : q ∈ resPathUniverseLits ϕ χ := by
  obtain ⟨D, hD, hqD, _⟩ := mem_resPathInitLits_iff.mp hq
  unfold resPathUniverseLits
  rw [mem_qratDedup, List.mem_append, List.mem_flatMap]
  exact Or.inl ⟨D, hD, hqD⟩

/-- `resPathInitLits χ S` is duplicate-free. -/
theorem resPathInitLits_nodup (χ : List QClause) (S : Nat → Bool) :
    (resPathInitLits χ S).Nodup :=
  nodup_qratDedup _

/-- `resPathStepLits ϕ S L` is duplicate-free. -/
theorem resPathStepLits_nodup (ϕ : List QClause) (S : Nat → Bool) (L : List QLit) :
    (resPathStepLits ϕ S L).Nodup :=
  nodup_qratDedup _

/-- `resPathStepLits` is monotone in `L` for membership. -/
theorem mem_resPathStepLits_self {ϕ : List QClause} {S : Nat → Bool} {L : List QLit} {q : QLit}
    (hq : q ∈ L) : q ∈ resPathStepLits ϕ S L := by
  unfold resPathStepLits
  rw [mem_qratDedup]
  exact List.mem_append_left _ hq

/-- Membership characterization for `resPathStepLits ϕ S L`. -/
theorem mem_resPathStepLits_iff {ϕ : List QClause} {S : Nat → Bool} {L : List QLit} {q : QLit} :
    q ∈ resPathStepLits ϕ S L ↔
      q ∈ L ∨ ∃ D ∈ ϕ, ∃ p ∈ L, qlitNeg p ∈ D ∧ q ∈ D ∧ q ≠ qlitNeg p ∧ S q.var = true := by
  unfold resPathStepLits
  rw [mem_qratDedup, List.mem_append]
  constructor
  · rintro (hq | hflat)
    · exact Or.inl hq
    · rw [List.mem_flatMap] at hflat
      obtain ⟨D, hD, hflat2⟩ := hflat
      rw [List.mem_flatMap] at hflat2
      obtain ⟨p, hp, hqfil⟩ := hflat2
      rw [List.mem_filter, decide_eq_true_eq] at hp
      rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hqfil
      exact Or.inr ⟨D, hD, p, hp.1, hp.2, hqfil.1, hqfil.2.1, hqfil.2.2⟩
  · rintro (hq | ⟨D, hD, p, hp, hpD, hqD, hne, hS⟩)
    · exact Or.inl hq
    · refine Or.inr (List.mem_flatMap.mpr ⟨D, hD, List.mem_flatMap.mpr ⟨p, ?_, ?_⟩⟩)
      · exact List.mem_filter.mpr ⟨hp, decide_eq_true hpD⟩
      · exact List.mem_filter.mpr ⟨hqD, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hne, hS⟩⟩

/-- `resPathStepLits` preserves membership in `resPathUniverseLits ϕ χ` and predicate `S`. -/
theorem resPathStepLits_inv {ϕ χ : List QClause} {S : Nat → Bool} {L : List QLit}
    (hU : ∀ x ∈ L, x ∈ resPathUniverseLits ϕ χ) (hS : ∀ x ∈ L, S x.var = true) :
    (∀ x ∈ resPathStepLits ϕ S L, x ∈ resPathUniverseLits ϕ χ) ∧
    (∀ x ∈ resPathStepLits ϕ S L, S x.var = true) := by
  constructor
  · intro x hx
    rcases mem_resPathStepLits_iff.mp hx with h | ⟨D, hD, _, _, _, hxD, _, _⟩
    · exact hU x h
    · unfold resPathUniverseLits
      rw [mem_qratDedup, List.mem_append]
      exact Or.inr (List.mem_flatMap.mpr ⟨D, hD, hxD⟩)
  · intro x hx
    rcases mem_resPathStepLits_iff.mp hx with h | ⟨_, _, _, _, _, _, _, hSx⟩
    · exact hS x h
    · exact hSx

/-- Invariants of `resPathIterLits` across all iteration counts `t`. -/
theorem resPathIterLits_inv (ϕ χ : List QClause) (S : Nat → Bool) :
    ∀ t : Nat,
      (resPathIterLits ϕ S (resPathInitLits χ S) t).Nodup ∧
      (∀ x ∈ resPathIterLits ϕ S (resPathInitLits χ S) t, x ∈ resPathUniverseLits ϕ χ) ∧
      (∀ x ∈ resPathIterLits ϕ S (resPathInitLits χ S) t, S x.var = true) := by
  intro t
  induction t with
  | zero =>
      exact ⟨resPathInitLits_nodup χ S,
        fun x hx => resPathInitLits_sub_universe ϕ χ S hx,
        fun x hx => resPathInitLits_S hx⟩
  | succ t ih =>
      have hinv := resPathStepLits_inv ih.2.1 ih.2.2
      exact ⟨resPathStepLits_nodup ϕ S _, hinv.1, hinv.2⟩

/-- Monotonicity of `resPathIterLits` across steps `t ≤ t'`. -/
theorem resPathIterLits_mono {ϕ χ : List QClause} {S : Nat → Bool} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) {q : QLit} (hq : q ∈ resPathIterLits ϕ S (resPathInitLits χ S) t₁) :
    q ∈ resPathIterLits ϕ S (resPathInitLits χ S) t₂ := by
  induction hle with
  | refl => exact hq
  | step _ ih => exact mem_resPathStepLits_self ih

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      have hx2 : x ∈ l₂ := hsub x List.mem_cons_self
      have hsub2 : ∀ y ∈ xs, y ∈ l₂.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun heq => hx (by subst heq; exact hy))).mpr
          (hsub y (List.mem_cons_of_mem _ hy))
      have ih := nodup_length_le_of_subset hxs hsub2
      have hlen : (l₂.erase x).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem hx2]
        have hp : 0 < l₂.length := List.length_pos_of_mem hx2
        omega
      simp only [List.length_cons]
      omega

private theorem nodup_strict_growth {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) {z : α} (hz2 : z ∈ l₂) (hz1 : z ∉ l₁) :
    l₁.length < l₂.length := by
  have hnd : (z :: l₁).Nodup := List.nodup_cons.mpr ⟨hz1, h1⟩
  have hsub' : ∀ x ∈ z :: l₁, x ∈ l₂ := fun x hx =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ hz2) (hsub x)
  have hle := nodup_length_le_of_subset hnd hsub'
  simp only [List.length_cons] at hle
  omega

/-- Once `resPathIterLits` stabilizes at step `t` (`step(L_t) ⊆ L_t`), every later iterate
has the exact same literal set. -/
theorem resPathIterLits_stable_of_subset {ϕ χ : List QClause} {S : Nat → Bool} {t : Nat}
    (hsub : ∀ q ∈ resPathIterLits ϕ S (resPathInitLits χ S) (t + 1),
      q ∈ resPathIterLits ϕ S (resPathInitLits χ S) t) :
    ∀ k q, q ∈ resPathIterLits ϕ S (resPathInitLits χ S) (t + k) →
      q ∈ resPathIterLits ϕ S (resPathInitLits χ S) t := by
  intro k
  induction k with
  | zero => intro q hq; exact hq
  | succ k ih =>
      intro q hq
      rw [← Nat.add_assoc] at hq
      rcases mem_resPathStepLits_iff.mp hq with h | ⟨D, hD, p, hp, hpD, hqD, hne, hS⟩
      · exact ih q h
      · exact hsub q (mem_resPathStepLits_iff.mpr (Or.inr ⟨D, hD, p, ih p hp, hpD, hqD, hne, hS⟩))

/-- By pigeonhole on `resPathUniverseLits ϕ χ`, `resPathLits ϕ χ S` has already stabilized at
step `(resPathUniverseLits ϕ χ).length`. -/
theorem resPathLits_step_subset (ϕ χ : List QClause) (S : Nat → Bool) :
    ∀ q ∈ resPathStepLits ϕ S (resPathLits ϕ χ S), q ∈ resPathLits ϕ χ S := by
  let U := resPathUniverseLits ϕ χ
  let iter := resPathIterLits ϕ S (resPathInitLits χ S)
  by_cases hst : ∃ t ≤ U.length, ∀ q ∈ iter (t + 1), q ∈ iter t
  · obtain ⟨t, hle, hsub⟩ := hst
    intro q hq
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hq' : q ∈ iter (t + (k + 1)) := by
      change q ∈ iter (U.length + 1) at hq
      rw [hk, Nat.add_assoc] at hq
      exact hq
    have hqt := resPathIterLits_stable_of_subset hsub (k + 1) q hq'
    exact resPathIterLits_mono hle hqt
  · exfalso
    have hgrow : ∀ t ≤ U.length, (iter t).length < (iter (t + 1)).length := by
      intro t ht
      have hex : ∃ z ∈ iter (t + 1), z ∉ iter t := by
        by_contra hnone
        exact hst ⟨t, ht, fun z hz => by
          by_contra hzn
          exact hnone ⟨z, hz, hzn⟩⟩
      obtain ⟨z, hz1, hz0⟩ := hex
      exact nodup_strict_growth (resPathIterLits_inv ϕ χ S t).1
        (fun x hx => mem_resPathStepLits_self hx) hz1 hz0
    have hge : ∀ t ≤ U.length + 1, t ≤ (iter t).length := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
          intro ht
          have h1 := ih (by omega)
          have h2 := hgrow t (by omega)
          omega
    have hleU := nodup_length_le_of_subset (resPathIterLits_inv ϕ χ S (U.length + 1)).1
      (resPathIterLits_inv ϕ χ S (U.length + 1)).2.1
    have hgeU := hge (U.length + 1) (Nat.le_refl _)
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self U.length) hgeU) (Nat.not_lt_of_le hleU)

/-- Every literal of `resPathLits ϕ χ S` satisfies `S`. -/
theorem mem_resPathLits_S {ϕ χ : List QClause} {S : Nat → Bool} {q : QLit}
    (hq : q ∈ resPathLits ϕ χ S) : S q.var = true :=
  (resPathIterLits_inv ϕ χ S (resPathUniverseLits ϕ χ).length).2.2 q hq

/-- Every `S`-literal in any initial clause `D ∈ χ` lies in `resPathLits ϕ χ S`. -/
theorem mem_resPathLits_of_init {ϕ χ : List QClause} {S : Nat → Bool} {D : QClause} {q : QLit}
    (hD : D ∈ χ) (hq : q ∈ D) (hS : S q.var = true) : q ∈ resPathLits ϕ χ S :=
  resPathIterLits_mono (Nat.zero_le _) (mem_resPathInitLits_iff.mpr ⟨D, hD, hq, hS⟩)

/-- **Fixpoint closure of `resPathLits`:** if `p ∈ resPathLits ϕ χ S`, `D ∈ ϕ`, and `¬p ∈ D`, then
every `S`-literal `q ∈ D` with `q ≠ ¬p` lies in `resPathLits ϕ χ S`. -/
theorem resPathLits_closed {ϕ χ : List QClause} {S : Nat → Bool} {p q : QLit} {D : QClause}
    (hp : p ∈ resPathLits ϕ χ S) (hD : D ∈ ϕ) (hpD : qlitNeg p ∈ D) (hqD : q ∈ D)
    (hne : q ≠ qlitNeg p) (hS : S q.var = true) : q ∈ resPathLits ϕ χ S :=
  resPathLits_step_subset ϕ χ S q
    (mem_resPathStepLits_iff.mpr (Or.inr ⟨D, hD, p, hp, hpD, hqD, hne, hS⟩))

/-- **Induction principle for `resPathLits ϕ χ S`:** any property holding on initial `S`-literals
of `χ` and preserved by resolution transitions across `ϕ` holds for all `q ∈ resPathLits ϕ χ S`. -/
theorem resPathLits_ind {ϕ χ : List QClause} {S : Nat → Bool} (P : QLit → Prop)
    (hbase : ∀ D ∈ χ, ∀ q ∈ D, S q.var = true → P q)
    (hstep : ∀ D ∈ ϕ, ∀ p q, P p → S p.var = true → qlitNeg p ∈ D → q ∈ D →
      q ≠ qlitNeg p → S q.var = true → P q) :
    ∀ q ∈ resPathLits ϕ χ S, P q := by
  have hind : ∀ t, ∀ q ∈ resPathIterLits ϕ S (resPathInitLits χ S) t, P q := by
    intro t
    induction t with
    | zero =>
        intro q hq
        obtain ⟨D, hD, hqD, hS⟩ := mem_resPathInitLits_iff.mp hq
        exact hbase D hD q hqD hS
    | succ t ih =>
        intro q hq
        rcases mem_resPathStepLits_iff.mp hq with h | ⟨D, hD, p, hp, hpD, hqD, hne, hS⟩
        · exact ih q h
        · have hpS := (resPathIterLits_inv ϕ χ S t).2.2 p hp
          exact hstep D hD p q (ih p hp) hpS hpD hqD hne hS
  exact hind (resPathUniverseLits ϕ χ).length

/-- Membership characterization for `resPathClauses ϕ χ S`. -/
theorem resPathClauses_iff {ϕ χ : List QClause} {S : Nat → Bool} {D : QClause} :
    D ∈ resPathClauses ϕ χ S ↔
      D ∈ χ ∨ (D ∈ ϕ ∧ ∃ p ∈ resPathLits ϕ χ S, qlitNeg p ∈ D) := by
  unfold resPathClauses
  rw [mem_qratDedup, List.mem_append, List.mem_filter, List.any_eq_true]
  constructor
  · rintro (h | ⟨hD, p, hp, hmem⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hD, p, hp, of_decide_eq_true hmem⟩
  · rintro (h | ⟨hD, p, hp, hmem⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hD, ⟨p, hp, decide_eq_true hmem⟩⟩

/-- Every clause of `χ` lies in `resPathClauses ϕ χ S`. -/
theorem mem_resPathClauses_of_mem_chi {ϕ χ : List QClause} {S : Nat → Bool} {D : QClause}
    (hD : D ∈ χ) : D ∈ resPathClauses ϕ χ S :=
  resPathClauses_iff.mpr (Or.inl hD)

/-- Every clause of `resPathClauses ϕ χ S` lies in `ϕ` whenever `χ ⊆ ϕ`. -/
theorem mem_phi_of_mem_resPathClauses {ϕ χ : List QClause} {S : Nat → Bool}
    (hsub : ∀ c ∈ χ, c ∈ ϕ) {D : QClause} (hD : D ∈ resPathClauses ϕ χ S) : D ∈ ϕ := by
  rcases resPathClauses_iff.mp hD with h | ⟨h, _⟩
  · exact hsub D h
  · exact h

/-- **Resolution-Path Disjointness (`L₁ ∩ ¬L₂ = ∅`):** if `ϕ₁ = C(ϕ, χ₁, S)` and
`χ₂ = ϕ \ ϕ₁`, then no literal `p ∈ L(ϕ, χ₁, S)` has `¬p ∈ L(ϕ, χ₂, S)`. -/
theorem resPath_lits_disjoint_neg (ϕ χ₁ : List QClause) (S : Nat → Bool) :
    let ϕ₁ := resPathClauses ϕ χ₁ S
    let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
    let L₁ := resPathLits ϕ χ₁ S
    let L₂ := resPathLits ϕ χ₂ S
    ∀ p ∈ L₁, qlitNeg p ∉ L₂ := by
  intro ϕ₁ χ₂ L₁ L₂
  have h2not1 : ∀ r ∈ L₂, qlitNeg r ∉ L₁ := by
    refine resPathLits_ind (fun r => qlitNeg r ∉ L₁) ?_ ?_
    · intro E hE r hrE _ hneg
      rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hE
      have hE1 : E ∈ ϕ₁ := resPathClauses_iff.mpr
        (Or.inr ⟨hE.1, qlitNeg r, hneg, by simpa only [qlitNeg_qlitNeg] using hrE⟩)
      exact hE.2 hE1
    · intro E hE p r ih hpS hpE hrE hne _ hneg
      have hrE' : qlitNeg (qlitNeg r) ∈ E := by simpa only [qlitNeg_qlitNeg] using hrE
      have hne' : qlitNeg p ≠ qlitNeg (qlitNeg r) := by
        rw [qlitNeg_qlitNeg]
        exact fun heq => hne heq.symm
      have hql : qlitNeg p ∈ L₁ :=
        resPathLits_closed hneg hE hrE' hpE hne' (by simpa only [qlitNeg_var] using hpS)
      exact ih hql
  intro p hp hneg
  exact h2not1 (qlitNeg p) hneg (by simpa only [qlitNeg_qlitNeg] using hp)

/-- Every `S`-literal of a clause `D ∈ ϕ₁` satisfies `k ∈ L₁ ∨ ¬k ∈ L₁`. -/
theorem resPath_phi1_clause_lits (ϕ χ : List QClause) (S : Nat → Bool)
    {D : QClause} (hD : D ∈ resPathClauses ϕ χ S) {k : QLit} (hkD : k ∈ D) (hS : S k.var = true) :
    k ∈ resPathLits ϕ χ S ∨ qlitNeg k ∈ resPathLits ϕ χ S := by
  rcases resPathClauses_iff.mp hD with hχ | ⟨_, p, hp, hpD⟩
  · exact Or.inl (mem_resPathLits_of_init hχ hkD hS)
  · by_cases hkp : k = qlitNeg p
    · rw [hkp, qlitNeg_qlitNeg]
      exact Or.inr hp
    · exact Or.inl (resPathLits_closed hp (by assumption) hpD hkD hkp hS)

/-- **`[CH22-E1]` Repair (`ϕ₁ \ ϕ₂` bound):** for every clause `D ∈ ϕ₁ \ ϕ₂` and every
`S`-literal `k ∈ D`, `¬k ∉ L₂`. -/
theorem resPath_phi1_diff_phi2_not_neg_l2 (ϕ χ₁ : List QClause) (S : Nat → Bool)
    (hsub : ∀ c ∈ χ₁, c ∈ ϕ) :
    let ϕ₁ := resPathClauses ϕ χ₁ S
    let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
    let ϕ₂ := resPathClauses ϕ χ₂ S
    let L₂ := resPathLits ϕ χ₂ S
    ∀ D ∈ ϕ₁, D ∉ ϕ₂ → ∀ k ∈ D, S k.var = true → qlitNeg k ∉ L₂ := by
  intro ϕ₁ χ₂ ϕ₂ L₂ D hD1 hD2 k hkD _ hkL2
  have hDphi : D ∈ ϕ := mem_phi_of_mem_resPathClauses hsub hD1
  exact hD2 (resPathClauses_iff.mpr
    (Or.inr ⟨hDphi, qlitNeg k, hkL2, by simpa only [qlitNeg_qlitNeg] using hkD⟩))

/-- **`[CH22-E1]` Symmetric Repair (`ϕ₂ \ ϕ₁` bound):** for every clause `D ∈ ϕ₂ \ ϕ₁` and
every `S`-literal `k ∈ D`, `¬k ∉ L₁`. -/
theorem resPath_phi2_diff_phi1_not_neg_l1 (ϕ χ₁ : List QClause) (S : Nat → Bool) :
    let ϕ₁ := resPathClauses ϕ χ₁ S
    let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
    let ϕ₂ := resPathClauses ϕ χ₂ S
    let L₁ := resPathLits ϕ χ₁ S
    ∀ D ∈ ϕ₂, D ∉ ϕ₁ → ∀ k ∈ D, S k.var = true → qlitNeg k ∉ L₁ := by
  intro ϕ₁ χ₂ ϕ₂ L₁ D hD2 hD1 k hkD _ hkL1
  have hDphi : D ∈ ϕ := mem_phi_of_mem_resPathClauses
    (fun c hc => (List.mem_filter.mp hc).1) hD2
  exact hD1 (resPathClauses_iff.mpr
    (Or.inr ⟨hDphi, qlitNeg k, hkL1, by simpa only [qlitNeg_qlitNeg] using hkD⟩))

/-- **Unique Entry Literal on Overlapping Clauses (`SAT 2022`, §5.1):** if `D ∈ ϕ₁ ∩ ϕ₂`,
there exists `z ∈ D` with `S z.var = true` and `¬z ∈ L₁ ∩ L₂`, and every other `S`-literal
`k ∈ D` (`k ≠ z`) lies in `L₁ ∩ L₂`. -/
theorem resPath_overlap_entry_lit (ϕ χ₁ : List QClause) (S : Nat → Bool) :
    let ϕ₁ := resPathClauses ϕ χ₁ S
    let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
    let ϕ₂ := resPathClauses ϕ χ₂ S
    let L₁ := resPathLits ϕ χ₁ S
    let L₂ := resPathLits ϕ χ₂ S
    ∀ D ∈ ϕ₁, D ∈ ϕ₂ →
      ∃ z ∈ D, S z.var = true ∧ qlitNeg z ∈ L₁ ∧ qlitNeg z ∈ L₂ ∧
        ∀ k ∈ D, S k.var = true → k ≠ z → k ∈ L₁ ∧ k ∈ L₂ := by
  intro ϕ₁ χ₂ ϕ₂ L₁ L₂ D hD1 hD2
  have hdisj := resPath_lits_disjoint_neg ϕ χ₁ S
  have hnot_chi2 : D ∉ χ₂ := fun hc => by
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact hc.2 hD1
  have hnot_chi1 : D ∉ χ₁ := fun hc => by
    rcases resPathClauses_iff.mp hD2 with h2 | ⟨_, p₂, hp2, hp2D⟩
    · exact hnot_chi2 h2
    · have hS2 : S (qlitNeg p₂).var = true := by
        simpa only [qlitNeg_var] using mem_resPathLits_S hp2
      have h1 : qlitNeg p₂ ∈ L₁ := mem_resPathLits_of_init hc hp2D hS2
      exact hdisj (qlitNeg p₂) h1 (by simpa only [qlitNeg_qlitNeg] using hp2)
  rcases resPathClauses_iff.mp hD1 with h1 | ⟨hDphi1, p₁, hp1, hp1D⟩
  · exact absurd h1 hnot_chi1
  · rcases resPathClauses_iff.mp hD2 with h2 | ⟨_, p₂, hp2, hp2D⟩
    · exact absurd h2 hnot_chi2
    · let z₁ := qlitNeg p₁
      let z₂ := qlitNeg p₂
      have hSz1 : S z₁.var = true := by
        simpa only [z₁, qlitNeg_var] using mem_resPathLits_S hp1
      have hSz2 : S z₂.var = true := by
        simpa only [z₂, qlitNeg_var] using mem_resPathLits_S hp2
      have hz_eq : z₁ = z₂ := by
        by_contra hne
        have hz2L1 : z₂ ∈ L₁ := resPathLits_closed hp1 hDphi1 hp1D hp2D (fun heq => hne heq.symm) hSz2
        exact hdisj z₂ hz2L1 (by simpa only [z₂, qlitNeg_qlitNeg] using hp2)
      refine ⟨z₁, hp1D, hSz1, by simpa only [z₁, qlitNeg_qlitNeg] using hp1,
        by simpa only [z₁, hz_eq, z₂, qlitNeg_qlitNeg] using hp2, fun k hkD hSk hkne => ?_⟩
      refine ⟨resPathLits_closed hp1 hDphi1 hp1D hkD hkne hSk,
        resPathLits_closed hp2 hDphi1 hp2D hkD ?_ hSk⟩
      intro hke
      apply hkne
      calc k = z₂ := hke
        _ = z₁ := hz_eq.symm

/-- **`[CH22-E2]` `EUR` Fixpoint Equivalence on `resPathLits`:** removing a literal `l`
outside `S` from clause `C₀` preserves `resPathLits` identically. -/
theorem eur_resPathLits_iff (F₀ : List QClause) (C₀ : QClause) (l : QLit) (S : Nat → Bool)
    (hlS : S l.var = false) :
    let C := reduceLit C₀ l
    ∀ q : QLit, q ∈ resPathLits (F₀ ++ [C₀]) [C₀] S ↔ q ∈ resPathLits (F₀ ++ [C]) [C] S := by
  intro C
  have hC_sub : ∀ {x : QLit}, x ∈ C₀ → S x.var = true → x ∈ C := by
    intro x hx hSx
    refine mem_reduceLit.mpr ⟨hx, fun heq => ?_⟩
    rw [heq, hlS] at hSx
    cases hSx
  have hC_sub' : ∀ {x : QLit}, x ∈ C → S x.var = true → x ∈ C₀ :=
    fun hx _ => (mem_reduceLit.mp hx).1
  have hneg_S : ∀ {p : QLit}, S p.var = true → (qlitNeg p ∈ C₀ ↔ qlitNeg p ∈ C) := by
    intro p hSp
    constructor
    · intro hp
      exact hC_sub hp (by simpa only [qlitNeg_var] using hSp)
    · intro hp
      exact hC_sub' hp (by simpa only [qlitNeg_var] using hSp)
  intro q
  constructor
  · refine resPathLits_ind (fun q => q ∈ resPathLits (F₀ ++ [C]) [C] S) ?_ ?_ q
    · intro D hD q hqD hSq
      rw [List.mem_singleton.mp hD] at hqD
      exact mem_resPathLits_of_init List.mem_cons_self (hC_sub hqD hSq) hSq
    · intro D hD p q hp hpS hpD hqD hne hSq
      rcases List.mem_append.mp hD with hDF | hDC
      · exact resPathLits_closed hp (List.mem_append_left _ hDF) hpD hqD hne hSq
      · rw [List.mem_singleton.mp hDC] at hpD hqD
        exact resPathLits_closed hp (List.mem_append_right _ List.mem_cons_self)
          ((hneg_S hpS).mp hpD) (hC_sub hqD hSq) hne hSq
  · refine resPathLits_ind (fun q => q ∈ resPathLits (F₀ ++ [C₀]) [C₀] S) ?_ ?_ q
    · intro D hD q hqD hSq
      rw [List.mem_singleton.mp hD] at hqD
      exact mem_resPathLits_of_init List.mem_cons_self (hC_sub' hqD hSq) hSq
    · intro D hD p q hp hpS hpD hqD hne hSq
      rcases List.mem_append.mp hD with hDF | hDC
      · exact resPathLits_closed hp (List.mem_append_left _ hDF) hpD hqD hne hSq
      · rw [List.mem_singleton.mp hDC] at hpD hqD
        exact resPathLits_closed hp (List.mem_append_right _ List.mem_cons_self)
          ((hneg_S hpS).mpr hpD) (hC_sub' hqD hSq) hne hSq

/-- **`[CH22-E2]` `EUR` Clause-Set Fixpoint Correspondence:** `C₀ ∈ C₁` and `C ∈ C₂`, every
clause `D ∈ C₂ \ {C}` lies in `C₁`, and every clause `D ∈ C₁ \ {C₀}` lies in `C₂` (valid even
under duplicate clauses in `F₀`). -/
theorem eur_resPathClauses_bijection (F₀ : List QClause) (C₀ : QClause) (l : QLit) (S : Nat → Bool)
    (hlS : S l.var = false) :
    let C := reduceLit C₀ l
    let C₁ := resPathClauses (F₀ ++ [C₀]) [C₀] S
    let C₂ := resPathClauses (F₀ ++ [C]) [C] S
    (C₀ ∈ C₁ ∧ C ∈ C₂) ∧
    (∀ D ∈ C₂, D ≠ C → D ∈ C₁) ∧
    (∀ D ∈ C₁, D ≠ C₀ → D ∈ C₂) := by
  intro C C₁ C₂
  have hLeq := eur_resPathLits_iff F₀ C₀ l S hlS
  refine ⟨⟨mem_resPathClauses_of_mem_chi List.mem_cons_self,
      mem_resPathClauses_of_mem_chi List.mem_cons_self⟩, ?_, ?_⟩
  · intro D hD hne
    rcases resPathClauses_iff.mp hD with hsing | ⟨hDF, p, hp, hpD⟩
    · exact absurd (List.mem_singleton.mp hsing) hne
    · rcases List.mem_append.mp hDF with hDF₀ | hDC
      · exact resPathClauses_iff.mpr
          (Or.inr ⟨List.mem_append_left _ hDF₀, p, (hLeq p).mpr hp, hpD⟩)
      · exact absurd (List.mem_singleton.mp hDC) hne
  · intro D hD hne
    rcases resPathClauses_iff.mp hD with hsing | ⟨hDF, p, hp, hpD⟩
    · exact absurd (List.mem_singleton.mp hsing) hne
    · rcases List.mem_append.mp hDF with hDF₀ | hDC₀
      · exact resPathClauses_iff.mpr
          (Or.inr ⟨List.mem_append_left _ hDF₀, p, (hLeq p).mp hp, hpD⟩)
      · exact absurd (List.mem_singleton.mp hDC₀) hne

/-- Extended Universal Reduction (`EUR`) side condition (`SAT 2022`, Def. 7): `C₀ ∈ F`, `l` is
universal in `P`, `¬l ∉ C₀`, and no clause of `C(F' , [reduceLit C₀ l], innerExistVars P l.var)`
contains `¬l`, where `F' = F.erase C₀ ++ [reduceLit C₀ l]`. -/
def eurCheck (P : Prefix) (F : List QClause) (C₀ : QClause) (l : QLit) : Bool :=
  let C := reduceLit C₀ l
  decide (C₀ ∈ F) && isUnivVar P l.var && !decide (qlitNeg l ∈ C₀) &&
    (resPathClauses (F.erase C₀ ++ [C]) [C] (innerExistVars P l.var)).all fun D =>
      !decide (qlitNeg l ∈ D)

/-- Standard Universal Reduction (`UR`) always satisfies `eurCheck` (`UR ≤ EUR`). -/
theorem univRed_implies_eurCheck {P : Prefix} {F : List QClause} {C₀ : QClause} {l : QLit}
    (hCF : C₀ ∈ F) (huniv : quantOf P l.var = some .univ) (hnl : qlitNeg l ∉ C₀)
    (hok : univRedOk P C₀ l = true) : eurCheck P F C₀ l = true := by
  let C := reduceLit C₀ l
  have hinit0 : resPathInitLits [C] (innerExistVars P l.var) = [] := by
    unfold resPathInitLits
    have hf : (([C] : List QClause).flatMap fun c => c).filter
        (fun k => innerExistVars P l.var k.var) = [] := by
      refine List.filter_eq_nil_iff.mpr fun k hk => ?_
      rw [List.mem_flatMap] at hk
      obtain ⟨c, hc, hkc⟩ := hk
      rw [List.mem_singleton.mp hc] at hkc
      have hkc0 : k ∈ C₀ := (mem_reduceLit.mp hkc).1
      have hk_ok := List.all_eq_true.mp hok k hkc0
      simp only [innerExistVars, isExistVar, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rintro ⟨hke, hlt⟩
      simp only [hke, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hk_ok
      omega
    rw [hf]
    rfl
  have hL0 : resPathLits (F.erase C₀ ++ [C]) [C] (innerExistVars P l.var) = [] := by
    by_contra hne
    have hmem : ∀ q ∈ resPathLits (F.erase C₀ ++ [C]) [C] (innerExistVars P l.var), False :=
      resPathLits_ind (fun _ => False)
        (fun D hD q hqD hS => by
          have := mem_resPathInitLits_iff.mpr ⟨D, hD, hqD, hS⟩
          rw [hinit0] at this
          cases this)
        (fun _ _ _ _ ih => False.elim ih)
    cases hL : resPathLits (F.erase C₀ ++ [C]) [C] (innerExistVars P l.var) with
    | nil => exact hne hL
    | cons q _ => exact hmem q (by rw [hL]; exact List.mem_cons_self)
  have hC0 : resPathClauses (F.erase C₀ ++ [C]) [C] (innerExistVars P l.var) = [C] := by
    unfold resPathClauses
    dsimp only
    rw [hL0]
    have hnil : (F.erase C₀ ++ [C]).filter (fun D => ([ ] : List QLit).any
        (fun p => decide (qlitNeg p ∈ D))) = [] := by
      simp
    rw [hnil, List.append_nil]
    rfl
  unfold eurCheck
  simp only [isUnivVar, huniv, beq_self_eq_true, decide_eq_true hCF,
    decide_eq_false hnl, Bool.not_false, Bool.true_and]
  change (resPathClauses (F.erase C₀ ++ [C]) [C] (innerExistVars P l.var)).all
      (fun D => !decide (qlitNeg l ∈ D)) = true
  rw [hC0]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact fun hmem => hnl (mem_reduceLit.mp hmem).1

/-- Unified full `QRAT` inference step (`SAT 2022` §3.1, Defs. 2, 3, 5, 7, §6): covers refutation
rules (`atAdd`, `qratAdd`, `qratUniv`, `univRed`, `eur`, `delete`) and truth-proof rules
(`atElim`, `qratElim`, `clauseAdd`). -/
inductive FullQRATStep where
  | atAdd (C : QClause) (hints : List QClause)
  | atElim (C : QClause) (hints : List QClause)
  | qratAdd (C : QClause) (l : QLit) (H : List (QClause × List QClause))
  | qratElim (C : QClause) (l : QLit) (H : List (QClause × List QClause))
  | qratUniv (C : QClause) (l : QLit) (H : List (QClause × List QClause))
  | univRed (C : QClause) (l : QLit)
  | eur (C : QClause) (l : QLit)
  | delete (C : QClause)
  | clauseAdd (C : QClause)

/-- Check whether step `s` is valid in **false-QBF refutation mode** over `(P, F)` and return the
updated matrix (`ATA`, `QRATA`, `QRATU`, `UR`, `EUR`, `delete`). -/
def FullQRATStep.applyRefute (P : Prefix) (F : List QClause) : FullQRATStep → Option (List QClause)
  | .atAdd C hs => if atCheck F C hs then some (F ++ [C]) else none
  | .qratAdd C l H =>
      if (quantOf P l.var == some .exist) && decide (l ∈ C) && hasQRAT P F C l H
      then some (F ++ [C]) else none
  | .qratUniv C l H =>
      if decide (C ∈ F) && (quantOf P l.var == some .univ) && !decide (qlitNeg l ∈ C) &&
          hasQRAT P F (reduceLit C l) l H
      then some (F ++ [reduceLit C l]) else none
  | .univRed C l =>
      if decide (C ∈ F) && (quantOf P l.var == some .univ) && !decide (qlitNeg l ∈ C) &&
          univRedOk P C l
      then some (F ++ [reduceLit C l]) else none
  | .eur C l =>
      if eurCheck P F C l then some (F.erase C ++ [reduceLit C l]) else none
  | .delete C => some (F.erase C)
  | .atElim C hs =>
      if decide (C ∈ F) && atCheck (F.erase C) C hs then some (F.erase C) else none
  | .qratElim C l H =>
      if decide (C ∈ F) && (quantOf P l.var == some .exist) && decide (l ∈ C) &&
          hasQRAT P (F.erase C) C l H
      then some (F.erase C) else none
  | .clauseAdd _ => none

/-- Check whether step `s` is valid in **true-QBF proof mode** over `(P, F)` and return the
updated matrix (`ATE`, `QRATE`, `clauseAdd`). -/
def FullQRATStep.applyTrue (P : Prefix) (F : List QClause) : FullQRATStep → Option (List QClause)
  | .atElim C hs =>
      if decide (C ∈ F) && atCheck (F.erase C) C hs then some (F.erase C) else none
  | .qratElim C l H =>
      if decide (C ∈ F) && (quantOf P l.var == some .exist) && decide (l ∈ C) &&
          hasQRAT P (F.erase C) C l H
      then some (F.erase C) else none
  | .clauseAdd C => some (F ++ [C])
  | .atAdd _ _ | .qratAdd _ _ _ | .qratUniv _ _ _ | .univRed _ _ | .eur _ _ | .delete _ => none

/-- Execute a list of `FullQRATStep`s in refutation mode. -/
def runFullQRATRefute (P : Prefix) : List QClause → List FullQRATStep → Option (List QClause)
  | F, [] => some F
  | F, s :: ss =>
      match s.applyRefute P F with
      | some F' => runFullQRATRefute P F' ss
      | none => none

/-- Execute a list of `FullQRATStep`s in true-QBF proof mode. -/
def runFullQRATTrue (P : Prefix) : List QClause → List FullQRATStep → Option (List QClause)
  | F, [] => some F
  | F, s :: ss =>
      match s.applyTrue P F with
      | some F' => runFullQRATTrue P F' ss
      | none => none

/-- Refutation predicate for `FullQRATRefutation`: derives the empty clause `[]`. -/
def fullQRATRefutes (P : Prefix) (F : List QClause) (ss : List FullQRATStep) : Bool :=
  match runFullQRATRefute P F ss with
  | some F' => decide ([] ∈ F')
  | none => false

/-- True-QBF proof predicate for `FullQRATTrueProof`: reduces the matrix to `[]` (`⊤`). -/
def fullQRATProvesTrue (P : Prefix) (F : List QClause) (ss : List FullQRATStep) : Bool :=
  match runFullQRATTrue P F ss with
  | some [] => true
  | _ => false

/-- **Full `QRAT + EUR` Refutation (`FullQRATRefutation Φ`):** allows arbitrary existential
prefix extension `isExistPrefixExt Φ.qprefix extPrefix` and all refutation rules including `EUR`. -/
structure FullQRATRefutation (Φ : PCNF) where
  extPrefix : Prefix
  prefix_nodup : (prefixVars extPrefix).Nodup
  prefix_ext : isExistPrefixExt Φ.qprefix extPrefix = true
  steps : List FullQRATStep
  refutes : fullQRATRefutes extPrefix Φ.matrix steps = true

/-- Step count of a `FullQRATRefutation`. -/
def FullQRATRefutation.size {Φ : PCNF} (π : FullQRATRefutation Φ) : Nat :=
  π.steps.length

/-- **Full `QRAT` True-QBF Proof (`FullQRATTrueProof Φ`):** derives the empty CNF `[]` from
`Φ.matrix` using `ATE`, `QRATE`, and clause addition over an existential prefix extension. -/
structure FullQRATTrueProof (Φ : PCNF) where
  extPrefix : Prefix
  prefix_nodup : (prefixVars extPrefix).Nodup
  prefix_ext : isExistPrefixExt Φ.qprefix extPrefix = true
  steps : List FullQRATStep
  proves : fullQRATProvesTrue extPrefix Φ.matrix steps = true

/-- Step count of a `FullQRATTrueProof`. -/
def FullQRATTrueProof.size {Φ : PCNF} (π : FullQRATTrueProof Φ) : Nat :=
  π.steps.length

/-- Embed a legacy `QRATStep` from `PNP.QuantifiedRATProofSystemCore` into `FullQRATStep`. -/
def qratStepToFullStep : QRATStep → FullQRATStep
  | .atAdd C hs => .atAdd C hs
  | .qratAdd C l H => .qratAdd C l H
  | .qratElim C l H => .qratElim C l H
  | .qratUniv C l H => .qratUniv C l H
  | .univRed C l => .univRed C l
  | .delete C => .delete C

/-- Every legacy `QRATStep` execution matches `qratStepToFullStep.applyRefute` identically. -/
theorem qratStep_apply_eq_full (P : Prefix) (F : List QClause) (s : QRATStep) :
    (qratStepToFullStep s).applyRefute P F = s.apply P F := by
  cases s <;> rfl

/-- Running mapped legacy `QRATStep`s in `runFullQRATRefute` matches `runQRAT` identically. -/
theorem runQRAT_eq_runFullQRATRefute (P : Prefix) (F : List QClause) (ss : List QRATStep) :
    runFullQRATRefute P F (ss.map qratStepToFullStep) = runQRAT P F ss := by
  induction ss generalizing F with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, runFullQRATRefute, runQRAT, qratStep_apply_eq_full]
      cases s.apply P F with
      | none => rfl
      | some F' => exact ih F'

/-- Embed any `ExtQRATProof Φ` into `FullQRATRefutation Φ` with identical step count. -/
def extQRATToFull {Φ : PCNF} (π : ExtQRATProof Φ) : FullQRATRefutation Φ where
  extPrefix := π.extPrefix
  prefix_nodup := π.prefix_nodup
  prefix_ext := π.prefix_ext
  steps := π.steps.map qratStepToFullStep
  refutes := by
    have h := π.refutes
    unfold fullQRATRefutes
    rw [runQRAT_eq_runFullQRATRefute]
    exact h

/-- `extQRATToFull` preserves proof size identically. -/
theorem extQRATToFull_size {Φ : PCNF} (π : ExtQRATProof Φ) :
    (extQRATToFull π).size = π.size := by
  simp only [FullQRATRefutation.size, extQRATToFull, ExtQRATProof.size, List.length_map]

/-- Embed any `PaddedQRATProof Φ` into `FullQRATRefutation Φ` with identical step count. -/
def paddedQRATToFull {Φ : PCNF} (π : PaddedQRATProof Φ) : FullQRATRefutation Φ :=
  extQRATToFull π.toExtQRAT

/-- `paddedQRATToFull` preserves proof size identically. -/
theorem paddedQRATToFull_size {Φ : PCNF} (π : PaddedQRATProof Φ) :
    (paddedQRATToFull π).size = π.size := by
  rw [paddedQRATToFull, extQRATToFull_size, PaddedQRATProof.toExtQRAT_size]

/-- Embed any `QRATProof Φ` into `FullQRATRefutation Φ` with identical step count. -/
def qratToFull {Φ : PCNF} (π : QRATProof Φ) : FullQRATRefutation Φ :=
  extQRATToFull π.toExtQRAT

/-- `qratToFull` preserves proof size identically. -/
theorem qratToFull_size {Φ : PCNF} (π : QRATProof Φ) :
    (qratToFull π).size = π.size := by
  rw [qratToFull, extQRATToFull_size, QRATProof.toExtQRAT_size]


/-! ## Section 2: Locally-Nameless `PCNF → QForm` Encoder and Semantic Equivalence -/

/-- Compile a `QLit` into a quantifier-free `QForm` literal (`fvar v` or `neg (fvar v)`). -/
def qlitToQForm (l : QLit) : QForm :=
  if l.sign then .fvar l.var else .neg (.fvar l.var)

/-- Compile a `QClause` into a finite disjunction `qDisj` of `QForm` literals. -/
def qclauseToQForm (c : QClause) : QForm :=
  qDisj (c.map qlitToQForm)

/-- Compile a clause matrix into a finite conjunction `qConj` of compiled clauses. -/
def matrixToQForm (M : List QClause) : QForm :=
  qConj (M.map qclauseToQForm)

/-- Bind free variable `v` with quantifier `q` at de Bruijn index `0` using `closeOne`. -/
def bindQuant (q : Quant) (v : Nat) (φ : QForm) : QForm :=
  match q with
  | .exist => .ex (closeOne 0 v φ)
  | .univ => .all (closeOne 0 v φ)

/-- Wrap a quantifier prefix `P` around a locally closed formula `φ` from outermost to innermost. -/
def wrapPrefix (P : Prefix) (φ : QForm) : QForm :=
  match P with
  | [] => φ
  | (q, v) :: rest => bindQuant q v (wrapPrefix rest φ)

/-- Compile a `PCNF` formula `Φ` into a locally closed `QForm`. -/
def pcnfToQForm (Φ : PCNF) : QForm :=
  wrapPrefix Φ.qprefix (matrixToQForm Φ.matrix)

/-- Every `qlitToQForm l` is quantifier-free (`IsQFree`). -/
theorem isQFree_qlitToQForm (l : QLit) : IsQFree (qlitToQForm l) = true := by
  cases hs : l.sign <;> simp [qlitToQForm, hs, IsQFree, noQuant, lcQ]

/-- Every `qclauseToQForm c` is quantifier-free (`IsQFree`). -/
theorem isQFree_qclauseToQForm (c : QClause) : IsQFree (qclauseToQForm c) = true := by
  refine isQFree_qDisj ?_
  intro φ hφ
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
  exact isQFree_qlitToQForm l

/-- Every `matrixToQForm M` is quantifier-free (`IsQFree`). -/
theorem isQFree_matrixToQForm (M : List QClause) : IsQFree (matrixToQForm M) = true := by
  refine isQFree_qConj ?_
  intro φ hφ
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
  exact isQFree_qclauseToQForm c

/-- Local closure `lcQ 0` follows from `IsQFree`. -/
theorem lcQ_of_isQFree {φ : QForm} (h : IsQFree φ = true) : lcQ 0 φ = true := by
  simp only [IsQFree, Bool.and_eq_true] at h
  exact h.2

/-- Every `qlitToQForm l` is locally closed (`lcQ 0`). -/
theorem lcQ_qlitToQForm (l : QLit) : lcQ 0 (qlitToQForm l) = true :=
  lcQ_of_isQFree (isQFree_qlitToQForm l)

/-- Every `qclauseToQForm c` is locally closed (`lcQ 0`). -/
theorem lcQ_qclauseToQForm (c : QClause) : lcQ 0 (qclauseToQForm c) = true :=
  lcQ_of_isQFree (isQFree_qclauseToQForm c)

/-- Every `matrixToQForm M` is locally closed (`lcQ 0`). -/
theorem lcQ_matrixToQForm (M : List QClause) : lcQ 0 (matrixToQForm M) = true :=
  lcQ_of_isQFree (isQFree_matrixToQForm M)

/-- Every list of `QForm`s satisfying `lcQ 0` makes `qConj fs` satisfy `lcQ 0`. -/
theorem lcQ_qConj {fs : List QForm} (h : ∀ f ∈ fs, lcQ 0 f = true) : lcQ 0 (qConj fs) = true := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [qConj, lcQ, Bool.and_eq_true]
      exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- Every list of `QForm`s satisfying `lcQ 0` makes `qDisj fs` satisfy `lcQ 0`. -/
theorem lcQ_qDisj {fs : List QForm} (h : ∀ f ∈ fs, lcQ 0 f = true) : lcQ 0 (qDisj fs) = true := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [qDisj, lcQ, Bool.and_eq_true]
      exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- `bindQuant q v` preserves local closure `lcQ 0`. -/
theorem lcQ_bindQuant (q : Quant) (v : Nat) {φ : QForm} (h : lcQ 0 φ = true) :
    lcQ 0 (bindQuant q v φ) = true := by
  cases q <;> exact lcQ_closeOne v 0 φ h

/-- `wrapPrefix P` preserves local closure `lcQ 0`. -/
theorem lcQ_wrapPrefix (P : Prefix) {φ : QForm} (h : lcQ 0 φ = true) :
    lcQ 0 (wrapPrefix P φ) = true := by
  induction P with
  | nil => exact h
  | cons hd rest ih => exact lcQ_bindQuant hd.1 hd.2 ih

/-- Every `pcnfToQForm Φ` is locally closed (`lcQ 0`). -/
theorem lcQ_pcnfToQForm (Φ : PCNF) : lcQ 0 (pcnfToQForm Φ) = true :=
  lcQ_wrapPrefix Φ.qprefix (lcQ_matrixToQForm Φ.matrix)

/-- Size of a compiled literal is at most `2`. -/
theorem qSize_qlitToQForm_le (l : QLit) : qSize (qlitToQForm l) ≤ 2 := by
  cases hs : l.sign <;> simp [qlitToQForm, hs, qSize]

/-- `qListSize (c.map qlitToQForm) ≤ 2 * c.length`. -/
theorem qListSize_map_qlitToQForm_le (c : QClause) :
    qListSize (c.map qlitToQForm) ≤ 2 * c.length := by
  induction c with
  | nil => simp [qListSize]
  | cons l ls ih =>
      have hl := qSize_qlitToQForm_le l
      simp only [List.map_cons, qListSize, List.length_cons]
      omega

/-- Size of `qclauseToQForm c` is at most `3 * c.length + 1`. -/
theorem qSize_qclauseToQForm_le (c : QClause) :
    qSize (qclauseToQForm c) ≤ 3 * c.length + 1 := by
  rw [qclauseToQForm, qSize_qDisj, List.length_map]
  have h := qListSize_map_qlitToQForm_le c
  omega

/-- `closeOne` preserves `qSize` identically. -/
theorem qSize_closeOne (k v : Nat) : ∀ φ : QForm, qSize (closeOne k v φ) = qSize φ
  | .bot | .top | .bvar _ => rfl
  | .fvar u => by dsimp only [closeOne]; split <;> rfl
  | .neg φ => congrArg (· + 1) (qSize_closeOne k v φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [closeOne, qSize, qSize_closeOne k v φ, qSize_closeOne k v ψ]
  | .ex body | .all body => congrArg (· + 1) (qSize_closeOne (k + 1) v body)

/-- `bindQuant q v φ` adds `1` to `qSize φ`. -/
theorem qSize_bindQuant (q : Quant) (v : Nat) (φ : QForm) :
    qSize (bindQuant q v φ) = qSize φ + 1 := by
  cases q <;> simp only [bindQuant, qSize, qSize_closeOne]

/-- `wrapPrefix P φ` adds `P.length` to `qSize φ`. -/
theorem qSize_wrapPrefix (P : Prefix) (φ : QForm) :
    qSize (wrapPrefix P φ) = qSize φ + P.length := by
  induction P with
  | nil => simp [wrapPrefix]
  | cons hd rest ih =>
      simp only [wrapPrefix, qSize_bindQuant, ih, List.length_cons]
      omega

/-- Strict upper bound on all free variable indices appearing in `φ`. -/
def maxFreeQ : QForm → Nat
  | .bot | .top | .bvar _ => 0
  | .fvar v => v + 1
  | .neg φ | .ex φ | .all φ => maxFreeQ φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => max (maxFreeQ φ) (maxFreeQ ψ)

/-- If `maxFreeQ φ ≤ u`, then `u` does not appear free in `φ`. -/
theorem usesVarQ_false_of_maxFreeQ_le {u : Nat} :
    ∀ φ : QForm, maxFreeQ φ ≤ u → usesVarQ u φ = false
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar v, h => by
      dsimp only [maxFreeQ] at h
      have hne : v ≠ u := by omega
      simp [usesVarQ, hne]
  | .neg φ, h | .ex φ, h | .all φ, h => usesVarQ_false_of_maxFreeQ_le φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [maxFreeQ, Nat.max_le] at h
      simp only [usesVarQ, usesVarQ_false_of_maxFreeQ_le φ h.1,
        usesVarQ_false_of_maxFreeQ_le ψ h.2, Bool.or_self]

/-- Opening with `B` preserves `maxFreeQ ≤ max (maxFreeQ B) (maxFreeQ φ)`. -/
theorem maxFreeQ_openQ_le (k : Nat) (B : QForm) :
    ∀ φ : QForm, maxFreeQ (openQ k B φ) ≤ max (maxFreeQ B) (maxFreeQ φ)
  | .bot | .top | .fvar _ => by simp only [openQ, maxFreeQ]; exact Nat.le_max_right _ _
  | .bvar m => by
      dsimp only [openQ]
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
  | .neg φ | .ex φ | .all φ => maxFreeQ_openQ_le _ B φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have h1 := maxFreeQ_openQ_le k B φ
      have h2 := maxFreeQ_openQ_le k B ψ
      simp only [openQ, maxFreeQ]
      omega

/-- Single free-variable substitution preserves `maxFreeQ ≤ max (maxFreeQ B) (maxFreeQ φ)`. -/
theorem maxFreeQ_substOneFVar_le (x : Nat) (B : QForm) :
    ∀ φ : QForm, maxFreeQ (substOneFVar x B φ) ≤ max (maxFreeQ B) (maxFreeQ φ)
  | .bot | .top | .bvar _ => by simp [substOneFVar, substFVar, maxFreeQ]
  | .fvar v => by
      dsimp only [substOneFVar, substFVar]
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
  | .neg φ | .ex φ | .all φ => maxFreeQ_substOneFVar_le x B φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have h1 := maxFreeQ_substOneFVar_le x B φ
      have h2 := maxFreeQ_substOneFVar_le x B ψ
      simp only [substOneFVar, substFVar, maxFreeQ] at h1 h2 ⊢
      omega

/-- `qSize (openQ k (.fvar q) φ) = qSize φ` identically. -/
theorem qSize_openQ_fvar (k q : Nat) : ∀ φ : QForm, qSize (openQ k (.fvar q) φ) = qSize φ
  | .bot | .top | .fvar _ => rfl
  | .bvar m => by dsimp only [openQ]; split <;> rfl
  | .neg φ | .ex φ | .all φ => congrArg (· + 1) (qSize_openQ_fvar _ q φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [openQ, qSize, qSize_openQ_fvar k q φ, qSize_openQ_fvar k q ψ]

/-- Opening `closeOne k v φ` with `B` equals `substOneFVar v B φ` whenever `lcQ k φ = true`. -/
theorem openQ_closeOne_eq_substOneFVar (v : Nat) (B : QForm) :
    ∀ (k : Nat) (φ : QForm), lcQ k φ = true →
      openQ k B (closeOne k v φ) = substOneFVar v B φ
  | _, .bot, _ | _, .top, _ => rfl
  | k, .fvar u, _ => by
      dsimp only [closeOne, substOneFVar, substFVar]
      split
      · next h => subst h; simp [openQ]
      · simp [openQ]
  | k, .bvar m, h => by
      have hm : m < k := of_decide_eq_true h
      have hne : m ≠ k := by omega
      simp [closeOne, openQ, hne, substOneFVar, substFVar]
  | k, .neg φ, h => congrArg QForm.neg (openQ_closeOne_eq_substOneFVar v B k φ h)
  | k, .and φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.and (openQ_closeOne_eq_substOneFVar v B k φ h.1)
        (openQ_closeOne_eq_substOneFVar v B k ψ h.2)
  | k, .or φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.or (openQ_closeOne_eq_substOneFVar v B k φ h.1)
        (openQ_closeOne_eq_substOneFVar v B k ψ h.2)
  | k, .imp φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.imp (openQ_closeOne_eq_substOneFVar v B k φ h.1)
        (openQ_closeOne_eq_substOneFVar v B k ψ h.2)
  | k, .ex body, h => congrArg QForm.ex (openQ_closeOne_eq_substOneFVar v B (k + 1) body h)
  | k, .all body, h => congrArg QForm.all (openQ_closeOne_eq_substOneFVar v B (k + 1) body h)

/-- Opening at `.fvar q` commutes with `substOneFVar x B` when `q ≠ x` and `lcQ 0 B = true`. -/
theorem openQ_fvar_substOneFVar_comm {x q : Nat} {B : QForm} (hne : q ≠ x)
    (hB : lcQ 0 B = true) :
    ∀ (k : Nat) (φ : QForm),
      openQ k (.fvar q) (substOneFVar x B φ) = substOneFVar x B (openQ k (.fvar q) φ)
  | _, .bot | _, .top => rfl
  | k, .bvar m => by
      dsimp only [substOneFVar, substFVar, openQ]
      split
      · simp [substFVar, hne]
      · rfl
  | k, .fvar v => by
      dsimp only [substOneFVar, substFVar, openQ]
      split
      · exact openQ_id_of_lcQ (Nat.zero_le k) (.fvar q) B hB
      · rfl
  | k, .neg φ => congrArg QForm.neg (openQ_fvar_substOneFVar_comm hne hB k φ)
  | k, .and φ ψ => congrArg₂ QForm.and (openQ_fvar_substOneFVar_comm hne hB k φ)
      (openQ_fvar_substOneFVar_comm hne hB k ψ)
  | k, .or φ ψ => congrArg₂ QForm.or (openQ_fvar_substOneFVar_comm hne hB k φ)
      (openQ_fvar_substOneFVar_comm hne hB k ψ)
  | k, .imp φ ψ => congrArg₂ QForm.imp (openQ_fvar_substOneFVar_comm hne hB k φ)
      (openQ_fvar_substOneFVar_comm hne hB k ψ)
  | k, .ex body => congrArg QForm.ex (openQ_fvar_substOneFVar_comm hne hB (k + 1) body)
  | k, .all body => congrArg QForm.all (openQ_fvar_substOneFVar_comm hne hB (k + 1) body)

/-- `substOneFVar` preserves `usesVarQ false` at variables `q` avoiding `B` and `φ` (or `q = x`). -/
theorem usesVarQ_substOneFVar_false {x q : Nat} {B : QForm}
    (hqB : usesVarQ q B = false) (φ : QForm) (hqφ : q = x ∨ usesVarQ q φ = false) :
    usesVarQ q (substOneFVar x B φ) = false := by
  induction φ with
  | bot | top | bvar _ => rfl
  | fvar v =>
      dsimp only [substOneFVar, substFVar, usesVarQ]
      split
      · exact hqB
      · next hne =>
          rcases hqφ with rfl | h
          · simp [usesVarQ, hne]
          · exact h
  | neg φ ih | ex φ ih | all φ ih =>
      exact ih (by simpa only [usesVarQ] using hqφ)
  | and α β ih1 ih2 | or α β ih1 ih2 | imp α β ih1 ih2 =>
      rcases hqφ with rfl | h
      · simp only [substOneFVar, substFVar, usesVarQ, Bool.or_eq_false_iff]
        exact ⟨ih1 (Or.inl rfl), ih2 (Or.inl rfl)⟩
      · simp only [usesVarQ, Bool.or_eq_false_iff] at h
        simp only [substOneFVar, substFVar, usesVarQ, Bool.or_eq_false_iff]
        exact ⟨ih1 (Or.inr h.1), ih2 (Or.inr h.2)⟩

/-- Substituting for a variable `x` that does not appear free in `φ` is the identity. -/
theorem substOneFVar_eq_self_of_not_usesVarQ {x : Nat} {B : QForm} :
    ∀ φ : QForm, usesVarQ x φ = false → substOneFVar x B φ = φ
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar v, h => by
      have hne : v ≠ x := by simpa [usesVarQ, decide_eq_false_iff_not] using h
      simp [substOneFVar, substFVar, hne]
  | .neg φ, h => congrArg QForm.neg (substOneFVar_eq_self_of_not_usesVarQ φ h)
  | .ex φ, h => congrArg QForm.ex (substOneFVar_eq_self_of_not_usesVarQ φ h)
  | .all φ, h => congrArg QForm.all (substOneFVar_eq_self_of_not_usesVarQ φ h)
  | .and φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.and (substOneFVar_eq_self_of_not_usesVarQ φ h.1)
        (substOneFVar_eq_self_of_not_usesVarQ ψ h.2)
  | .or φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.or (substOneFVar_eq_self_of_not_usesVarQ φ h.1)
        (substOneFVar_eq_self_of_not_usesVarQ ψ h.2)
  | .imp φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.imp (substOneFVar_eq_self_of_not_usesVarQ φ h.1)
        (substOneFVar_eq_self_of_not_usesVarQ ψ h.2)

/-- `substOneFVar x B (openQ k (.fvar x) A) = openQ k B A` when `x` is not free in `A`
and `lcQ (k + 1) A = true`. -/
theorem substOneFVar_openQ_fresh {x : Nat} {B : QForm} :
    ∀ (k : Nat) (A : QForm), usesVarQ x A = false → lcQ (k + 1) A = true →
      substOneFVar x B (openQ k (.fvar x) A) = openQ k B A
  | _, .bot, _, _ | _, .top, _, _ => rfl
  | k, .fvar v, h, _ => by
      have hne : v ≠ x := by simpa [usesVarQ, decide_eq_false_iff_not] using h
      simp [openQ, substOneFVar, substFVar, hne]
  | k, .bvar m, _, _ => by
      dsimp only [openQ]
      split <;> simp [substOneFVar, substFVar]
  | k, .neg φ, h, hlc => congrArg QForm.neg (substOneFVar_openQ_fresh k φ h hlc)
  | k, .and φ ψ, h, hlc => by
      simp only [usesVarQ, Bool.or_eq_false_iff, lcQ, Bool.and_eq_true] at h hlc
      exact congrArg₂ QForm.and (substOneFVar_openQ_fresh k φ h.1 hlc.1)
        (substOneFVar_openQ_fresh k ψ h.2 hlc.2)
  | k, .or φ ψ, h, hlc => by
      simp only [usesVarQ, Bool.or_eq_false_iff, lcQ, Bool.and_eq_true] at h hlc
      exact congrArg₂ QForm.or (substOneFVar_openQ_fresh k φ h.1 hlc.1)
        (substOneFVar_openQ_fresh k ψ h.2 hlc.2)
  | k, .imp φ ψ, h, hlc => by
      simp only [usesVarQ, Bool.or_eq_false_iff, lcQ, Bool.and_eq_true] at h hlc
      exact congrArg₂ QForm.imp (substOneFVar_openQ_fresh k φ h.1 hlc.1)
        (substOneFVar_openQ_fresh k ψ h.2 hlc.2)
  | k, .ex body, h, hlc => congrArg QForm.ex (substOneFVar_openQ_fresh (k + 1) body h hlc)
  | k, .all body, h, hlc => congrArg QForm.all (substOneFVar_openQ_fresh (k + 1) body h hlc)

/-- Closing variable `v` in a formula without free `v` is the identity. -/
theorem closeOne_eq_self_of_not_usesVarQ {v : Nat} :
    ∀ (k : Nat) (φ : QForm), usesVarQ v φ = false → closeOne k v φ = φ
  | _, .bot, _ | _, .top, _ | _, .bvar _, _ => rfl
  | k, .fvar u, h => by
      have hne : u ≠ v := by simpa [usesVarQ, decide_eq_false_iff_not] using h
      simp [closeOne, hne]
  | k, .neg φ, h => congrArg QForm.neg (closeOne_eq_self_of_not_usesVarQ k φ h)
  | k, .ex φ, h => congrArg QForm.ex (closeOne_eq_self_of_not_usesVarQ (k + 1) φ h)
  | k, .all φ, h => congrArg QForm.all (closeOne_eq_self_of_not_usesVarQ (k + 1) φ h)
  | k, .and φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.and (closeOne_eq_self_of_not_usesVarQ k φ h.1)
        (closeOne_eq_self_of_not_usesVarQ k ψ h.2)
  | k, .or φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.or (closeOne_eq_self_of_not_usesVarQ k φ h.1)
        (closeOne_eq_self_of_not_usesVarQ k ψ h.2)
  | k, .imp φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ QForm.imp (closeOne_eq_self_of_not_usesVarQ k φ h.1)
        (closeOne_eq_self_of_not_usesVarQ k ψ h.2)

/-- `closeOne k v` commutes with `substOneFVar x B` when `v ≠ x` and `usesVarQ v B = false`. -/
theorem closeOne_substOneFVar_comm {v x : Nat} {B : QForm} (hne : v ≠ x)
    (hvB : usesVarQ v B = false) :
    ∀ (k : Nat) (φ : QForm),
      closeOne k v (substOneFVar x B φ) = substOneFVar x B (closeOne k v φ)
  | _, .bot | _, .top | _, .bvar _ => rfl
  | k, .fvar u => by
      dsimp only [substOneFVar, substFVar, closeOne]
      by_cases hux : u = x
      · rw [hux]
        have hvx : x ≠ v := hne.symm
        simp only [↓reduceIte, hvx, substFVar]
        exact closeOne_eq_self_of_not_usesVarQ k B hvB
      · by_cases huv : u = v
        · simp [huv, hne, closeOne, substFVar]
        · simp [hux, huv, closeOne, substFVar]
  | k, .neg φ => congrArg QForm.neg (closeOne_substOneFVar_comm hne hvB k φ)
  | k, .ex φ => congrArg QForm.ex (closeOne_substOneFVar_comm hne hvB (k + 1) φ)
  | k, .all φ => congrArg QForm.all (closeOne_substOneFVar_comm hne hvB (k + 1) φ)
  | k, .and φ ψ => congrArg₂ QForm.and (closeOne_substOneFVar_comm hne hvB k φ)
      (closeOne_substOneFVar_comm hne hvB k ψ)
  | k, .or φ ψ => congrArg₂ QForm.or (closeOne_substOneFVar_comm hne hvB k φ)
      (closeOne_substOneFVar_comm hne hvB k ψ)
  | k, .imp φ ψ => congrArg₂ QForm.imp (closeOne_substOneFVar_comm hne hvB k φ)
      (closeOne_substOneFVar_comm hne hvB k ψ)

/-- `wrapPrefix P` commutes with `substOneFVar x B` when `x ∉ prefixVars P` and `B` has no
free occurrences of variables in `prefixVars P`. -/
theorem substOneFVar_wrapPrefix_comm {P : Prefix} {x : Nat} {B : QForm}
    (hxP : x ∉ prefixVars P) (hBP : ∀ v ∈ prefixVars P, usesVarQ v B = false) (φ : QForm) :
    wrapPrefix P (substOneFVar x B φ) = substOneFVar x B (wrapPrefix P φ) := by
  induction P with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      have hxv : v ≠ x := fun heq => hxP (heq ▸ List.mem_cons_self)
      have hx_rest : x ∉ prefixVars rest := fun hm => hxP (List.mem_cons_of_mem _ hm)
      have hB_v : usesVarQ v B = false := hBP v List.mem_cons_self
      have hB_rest : ∀ w ∈ prefixVars rest, usesVarQ w B = false :=
        fun w hw => hBP w (List.mem_cons_of_mem _ hw)
      have hsub := ih hx_rest hB_rest
      cases q
      · simp only [wrapPrefix, bindQuant, hsub, closeOne_substOneFVar_comm hxv hB_v 0]
        rfl
      · simp only [wrapPrefix, bindQuant, hsub, closeOne_substOneFVar_comm hxv hB_v 0]
        rfl

/-- Variable `q` is free in `wrapPrefix P φ` iff `q ∉ prefixVars P` and `q` is free in `φ`. -/
theorem usesVarQ_wrapPrefix (P : Prefix) (q : Nat) (φ : QForm) :
    usesVarQ q (wrapPrefix P φ) = (if q ∈ prefixVars P then false else usesVarQ q φ) := by
  induction P with
  | nil => simp [wrapPrefix, prefixVars]
  | cons hd rest ih =>
      rcases hd with ⟨quant, v⟩
      have hclose : usesVarQ q (bindQuant quant v (wrapPrefix rest φ)) =
          (if q = v then false else usesVarQ q (wrapPrefix rest φ)) := by
        cases quant <;> simp only [bindQuant, usesVarQ, usesVarQ_closeOne]
      rw [wrapPrefix, hclose, ih]
      by_cases hqv : q = v <;> by_cases hqr : q ∈ prefixVars rest <;>
        simp [prefixVars, hqv, hqr]

/-- Free-variable occurrence in `qlitToQForm l` characterizes `l.var`. -/
theorem usesVarQ_qlitToQForm (q : Nat) (l : QLit) :
    usesVarQ q (qlitToQForm l) = decide (l.var = q) := by
  cases hs : l.sign <;> simp [qlitToQForm, hs, usesVarQ]

/-- Free-variable occurrence in `qclauseToQForm c` characterizes variable membership in `c`. -/
theorem usesVarQ_qclauseToQForm (q : Nat) (c : QClause) :
    usesVarQ q (qclauseToQForm c) = c.any (fun l => decide (l.var = q)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [qclauseToQForm, List.map_cons, qDisj, usesVarQ, usesVarQ_qlitToQForm]
      exact congrArg (decide (l.var = q) || ·) ih

/-- Free-variable occurrence in `matrixToQForm M` characterizes variable membership in `M`. -/
theorem usesVarQ_matrixToQForm (q : Nat) (M : List QClause) :
    usesVarQ q (matrixToQForm M) = M.any (fun c => c.any (fun l => decide (l.var = q))) := by
  induction M with
  | nil => rfl
  | cons c cs ih =>
      simp only [matrixToQForm, List.map_cons, qConj, usesVarQ, usesVarQ_qclauseToQForm]
      exact congrArg (c.any (fun l => decide (l.var = q)) || ·) ih

/-- Semantic equivalence of `qlitToQForm` and `QLit.eval`. -/
theorem qEval_qlitToQForm (ρ : Nat → Bool) (l : QLit) :
    qEval ρ (qlitToQForm l) = l.eval ρ := by
  cases hs : l.sign <;> simp [qlitToQForm, hs, qEval, evalQ, QLit.eval]

/-- Semantic equivalence of `qclauseToQForm` and `QClause.eval`. -/
theorem qEval_qclauseToQForm (ρ : Nat → Bool) (c : QClause) :
    qEval ρ (qclauseToQForm c) = c.eval ρ := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [qclauseToQForm, List.map_cons, qDisj, qEval, evalQ] at ih ⊢
      rw [ih, show evalQ [] ρ (qlitToQForm l) = qEval ρ (qlitToQForm l) from rfl,
        qEval_qlitToQForm]
      rfl

/-- Semantic equivalence of `matrixToQForm` and `evalMatrix`. -/
theorem qEval_matrixToQForm (ρ : Nat → Bool) (M : List QClause) :
    qEval ρ (matrixToQForm M) = evalMatrix M ρ := by
  induction M with
  | nil => rfl
  | cons c cs ih =>
      simp only [matrixToQForm, List.map_cons, qConj, qEval, evalQ] at ih ⊢
      rw [ih, show evalQ [] ρ (qclauseToQForm c) = qEval ρ (qclauseToQForm c) from rfl,
        qEval_qclauseToQForm]
      rfl

/-- Semantic evaluation of `closeOne β.length v φ` matches updating `ρ` at `v := b`. -/
theorem evalQ_closeOne (v : Nat) (b : Bool) :
    ∀ (φ : QForm) (β : List Bool) (ρ : Nat → Bool), lcQ β.length φ = true →
      evalQ (β ++ [b]) ρ (closeOne β.length v φ) = evalQ β (updateEnv ρ v b) φ
  | .bot, _, _, _ => rfl
  | .top, _, _, _ => rfl
  | .fvar u, β, ρ, _ => by
      dsimp only [closeOne]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, evalQ, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some, updateEnv_self]
      · simp only [huv, ↓reduceIte, evalQ, updateEnv_ne _ huv]
  | .bvar m, β, ρ, h => by
      have hm : m < β.length := of_decide_eq_true h
      simp only [closeOne, evalQ, List.getD_eq_getElem?_getD, List.getElem?_append_left hm]
  | .neg φ, β, ρ, h => congrArg Bool.not (evalQ_closeOne v b φ β ρ h)
  | .and φ ψ, β, ρ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ Bool.and (evalQ_closeOne v b φ β ρ h.1) (evalQ_closeOne v b ψ β ρ h.2)
  | .or φ ψ, β, ρ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ Bool.or (evalQ_closeOne v b φ β ρ h.1) (evalQ_closeOne v b ψ β ρ h.2)
  | .imp φ ψ, β, ρ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ (fun x y => !x || y)
        (evalQ_closeOne v b φ β ρ h.1) (evalQ_closeOne v b ψ β ρ h.2)
  | .ex body, β, ρ, h =>
      congrArg₂ Bool.or
        (evalQ_closeOne v b body (false :: β) ρ h)
        (evalQ_closeOne v b body (true :: β) ρ h)
  | .all body, β, ρ, h =>
      congrArg₂ Bool.and
        (evalQ_closeOne v b body (false :: β) ρ h)
        (evalQ_closeOne v b body (true :: β) ρ h)

/-- Semantic evaluation of `bindQuant`. -/
theorem qEval_bindQuant (q : Quant) (v : Nat) (ρ : Nat → Bool) {φ : QForm} (h : lcQ 0 φ = true) :
    qEval ρ (bindQuant q v φ) =
      match q with
      | .exist => qEval (updateEnv ρ v false) φ || qEval (updateEnv ρ v true) φ
      | .univ => qEval (updateEnv ρ v false) φ && qEval (updateEnv ρ v true) φ := by
  have hF : evalQ [false] ρ (closeOne 0 v φ) = evalQ [] (updateEnv ρ v false) φ := by
    simpa only [List.nil_append, List.length_nil] using evalQ_closeOne v false φ [] ρ h
  have hT : evalQ [true] ρ (closeOne 0 v φ) = evalQ [] (updateEnv ρ v true) φ := by
    simpa only [List.nil_append, List.length_nil] using evalQ_closeOne v true φ [] ρ h
  cases q <;> simp only [bindQuant, qEval, evalQ, hF, hT]

/-- Semantic equivalence of `wrapPrefix P (matrixToQForm M)` and `evalPrefixAux P M ρ`. -/
theorem qEval_wrapPrefix (P : Prefix) (M : List QClause) (ρ : Nat → Bool) :
    qEval ρ (wrapPrefix P (matrixToQForm M)) = evalPrefixAux P M ρ := by
  induction P generalizing ρ with
  | nil => exact qEval_matrixToQForm ρ M
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      have hlc : lcQ 0 (wrapPrefix rest (matrixToQForm M)) = true :=
        lcQ_wrapPrefix rest (lcQ_matrixToQForm M)
      rw [wrapPrefix, qEval_bindQuant q v ρ hlc, ih, ih]
      cases q <;> rfl

/-- Exact semantic equivalence between `pcnfToQForm Φ` and `evalPCNF Φ` under any environment `ρ`. -/
theorem qEval_pcnfToQForm (Φ : PCNF) (ρ : Nat → Bool) :
    qEval ρ (pcnfToQForm Φ) = evalPCNF Φ := by
  rw [pcnfToQForm, qEval_wrapPrefix, evalPCNF]
  exact evalPrefixAux_congr Φ.qprefix Φ.matrix fun c hc l hl hnin =>
    False.elim (hnin (Φ.wf_matrix c hc l hl))


/-! ## Section 3: `FullGProof` Primitive and Structural Combinators -/

/-- Every line in a valid `GDAGLine` list under `bound := none` consists solely of locally
closed formulas (`lcQ 0`). -/
theorem fullG_all_lcQ_lines (prev : List (List QForm × List QForm)) :
    ∀ ls : List GDAGLine, gDagLinesValid none prev ls = true →
      ∀ ln ∈ ls, (∀ γ ∈ ln.lhs, lcQ 0 γ = true) ∧ (∀ δ ∈ ln.rhs, lcQ 0 δ = true)
  | [], _, _, h => by cases h
  | ln :: rest, hv, x, hx => by
      simp only [gDagLinesValid, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hx with rfl | hrest
      · have hln := hv.1
        dsimp only [GDAGLine.isValid, lineFormulasAllowed] at hln
        simp only [Bool.and_eq_true, List.all_eq_true] at hln
        exact hln.1
      · exact fullG_all_lcQ_lines (prev ++ [(ln.lhs, ln.rhs)]) rest hv.2 x hrest

/-- Every formula in the conclusion sequent of a `FullGProof Γ Δ` is locally closed (`lcQ 0`). -/
theorem fullGProof_all_lcQ {Γ Δ : List QForm} (π : FullGProof Γ Δ) :
    (∀ γ ∈ Γ, lcQ 0 γ = true) ∧ (∀ δ ∈ Δ, lcQ 0 δ = true) := by
  have hlt : π.lines.length - 1 < π.lines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
  have hmem : π.lines.getD (π.lines.length - 1) ⟨[], [], .botL⟩ ∈ π.lines := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have h := fullG_all_lcQ_lines [] π.lines π.valid _ hmem
  have hl := π.last_eq
  rw [hl.1, hl.2] at h
  exact h

/-- Sequent conclusion pair `(lhs, rhs)` tracked by `GDAGLine.isValid`. -/
abbrev FSeqPair := List QForm × List QForm

/-- Map a list of `GDAGLine`s to its list of conclusion sequent pairs. -/
abbrev fLinePairs (l : List GDAGLine) : List FSeqPair :=
  l.map fun x => (x.lhs, x.rhs)

private def fgdlU (lhs rhs : List QForm) (l : List GDAGLine) (mk : Nat → GDAGRule) :
    List GDAGLine :=
  l ++ [⟨lhs, rhs, mk (l.length - 1)⟩]

private def fgdlB (lhs rhs : List QForm) (l₁ l₂ : List GDAGLine) (mk : Nat → Nat → GDAGRule) :
    List GDAGLine :=
  l₁ ++ l₂.map (shiftLineIndices l₁.length) ++
    [⟨lhs, rhs, mk (l₁.length - 1) (l₁.length + (l₂.length - 1))⟩]

private theorem fg_snoc_ne_last (xs : List GDAGLine) (lhs rhs : List QForm) (r : GDAGRule) :
    xs ++ [(⟨lhs, rhs, r⟩ : GDAGLine)] ≠ [] ∧
    let z := (xs ++ [(⟨lhs, rhs, r⟩ : GDAGLine)]).getD
      ((xs ++ [(⟨lhs, rhs, r⟩ : GDAGLine)]).length - 1) ⟨[], [], .botL⟩
    z.lhs = lhs ∧ z.rhs = rhs := by
  refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
  rw [List.getD_eq_getElem?_getD, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  exact ⟨rfl, rfl⟩

/-- Lookup of line `k < l.length` in `fLinePairs l`. -/
theorem fLinePairs_getD {l : List GDAGLine} {k : Nat} (hk : k < l.length) :
    (fLinePairs l).getD k ([], []) = ((l.getD k ⟨[], [], .botL⟩).lhs, (l.getD k ⟨[], [], .botL⟩).rhs) := by
  simp only [fLinePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]

private theorem fgdlU_valid_raw {lhs rhs Γ Δ : List QForm} {l : List GDAGLine}
    (hv : gDagLinesValid none [] l = true) (hne : l ≠ [])
    (hlast : (l.getD (l.length - 1) ⟨[], [], .botL⟩).lhs = Γ ∧
      (l.getD (l.length - 1) ⟨[], [], .botL⟩).rhs = Δ)
    (mk : Nat → GDAGRule)
    (hmk : ∀ idx, idx < (fLinePairs l).length → (fLinePairs l).getD idx ([], []) = (Γ, Δ) →
      (GDAGLine.mk lhs rhs (mk idx)).isValid none (fLinePairs l) = true) :
    gDagLinesValid none [] (fgdlU lhs rhs l mk) = true := by
  have hlt : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hs : (fLinePairs l).getD (l.length - 1) ([], []) = (Γ, Δ) :=
    (fLinePairs_getD hlt).trans (Prod.ext hlast.1 hlast.2)
  simpa only [fgdlU, gDagLinesValid_append, hv, Bool.true_and, gDagLinesValid, Bool.and_true,
    List.nil_append] using hmk _ (by simpa only [List.length_map] using hlt) hs

private theorem fgdlB_valid_raw {lhs rhs Γ₁ Δ₁ Γ₂ Δ₂ : List QForm} {l₁ l₂ : List GDAGLine}
    (hv₁ : gDagLinesValid none [] l₁ = true) (hne₁ : l₁ ≠ [])
    (hl₁ : (l₁.getD (l₁.length - 1) ⟨[], [], .botL⟩).lhs = Γ₁ ∧
      (l₁.getD (l₁.length - 1) ⟨[], [], .botL⟩).rhs = Δ₁)
    (hv₂ : gDagLinesValid none [] l₂ = true) (hne₂ : l₂ ≠ [])
    (hl₂ : (l₂.getD (l₂.length - 1) ⟨[], [], .botL⟩).lhs = Γ₂ ∧
      (l₂.getD (l₂.length - 1) ⟨[], [], .botL⟩).rhs = Δ₂)
    (mk : Nat → Nat → GDAGRule)
    (hmk : ∀ idx₁ idx₂, idx₁ < l₁.length → idx₂ < l₂.length →
      (fLinePairs l₁ ++ fLinePairs (l₂.map (shiftLineIndices l₁.length))).getD idx₁ ([], []) = (Γ₁, Δ₁) →
      (fLinePairs l₁ ++ fLinePairs (l₂.map (shiftLineIndices l₁.length))).getD
        (l₁.length + idx₂) ([], []) = (Γ₂, Δ₂) →
      (GDAGLine.mk lhs rhs (mk idx₁ (l₁.length + idx₂))).isValid none
        (fLinePairs l₁ ++ fLinePairs (l₂.map (shiftLineIndices l₁.length))) = true) :
    gDagLinesValid none [] (fgdlB lhs rhs l₁ l₂ mk) = true := by
  let off := l₁.length
  let idx₁ := l₁.length - 1
  have hlt1 : idx₁ < l₁.length := Nat.sub_lt (List.length_pos_of_ne_nil hne₁) Nat.zero_lt_one
  have hlt2 : l₂.length - 1 < l₂.length := Nat.sub_lt (List.length_pos_of_ne_nil hne₂) Nat.zero_lt_one
  let prev₁ := fLinePairs l₁
  let prev₂ := fLinePairs (l₂.map (shiftLineIndices off))
  have hs1 : (prev₁ ++ prev₂).getD idx₁ ([], []) = (Γ₁, Δ₁) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [prev₁, List.length_map]; exact hlt1),
      ← List.getD_eq_getElem?_getD]
    exact (fLinePairs_getD hlt1).trans (Prod.ext hl₁.1 hl₁.2)
  have hs2 : (prev₁ ++ prev₂).getD (off + (l₂.length - 1)) ([], []) = (Γ₂, Δ₂) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [prev₁, off, List.length_map]; omega),
      show off + (l₂.length - 1) - prev₁.length = l₂.length - 1 by
        simp only [prev₁, off, List.length_map, Nat.add_sub_cancel_left],
      ← List.getD_eq_getElem?_getD]
    have h2a := hl₂.1; have h2b := hl₂.2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at h2a h2b
    simpa only [prev₂, fLinePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt2, Option.map_some, Option.getD_some,
      shiftLineIndices] using Prod.ext h2a h2b
  rw [fgdlB, List.append_assoc, gDagLinesValid_append, hv₁, Bool.true_and]
  have hsh := gDagLinesValid_shift_append none prev₁ [] l₂ hv₂
  simp only [List.append_nil, show prev₁.length = off from List.length_map _] at hsh
  rw [gDagLinesValid_append]
  simp only [List.nil_append]
  change (gDagLinesValid none prev₁ (l₂.map (shiftLineIndices off)) && _) = true
  rw [hsh, Bool.true_and]
  simp only [gDagLinesValid, Bool.and_true]
  simpa only [prev₁, prev₂, off, List.map_append] using hmk idx₁ (l₂.length - 1) hlt1 hlt2 hs1 hs2

/-- Append one unary rule line to a `FullGProof`. -/
def fullGAppendUnary (lhs rhs : List QForm) (hL : ∀ γ ∈ lhs, lcQ 0 γ = true)
    (hR : ∀ δ ∈ rhs, lcQ 0 δ = true) {Γ Δ : List QForm} (p : FullGProof Γ Δ)
    (mkRule : Nat → GDAGRule)
    (hmk : ∀ idx, idx < p.lines.length → (fLinePairs p.lines).getD idx ([], []) = (Γ, Δ) →
      (GDAGLine.mk lhs rhs (mkRule idx)).isValid none (fLinePairs p.lines) = true) :
    FullGProof lhs rhs :=
  { lines := fgdlU lhs rhs p.lines mkRule
    valid := by
      have _ := hL; have _ := hR
      exact fgdlU_valid_raw p.valid p.nonempty p.last_eq mkRule fun idx hlt hs =>
        hmk idx (by simpa only [List.length_map] using hlt) hs
    nonempty := (fg_snoc_ne_last p.lines lhs rhs _).1
    last_eq := (fg_snoc_ne_last p.lines lhs rhs _).2 }

/-- Size identity for `fullGAppendUnary`. -/
theorem fullGAppendUnary_size {lhs rhs : List QForm} {hL : ∀ γ ∈ lhs, lcQ 0 γ = true}
    {hR : ∀ δ ∈ rhs, lcQ 0 δ = true} {Γ Δ : List QForm} {p : FullGProof Γ Δ}
    {mkRule : Nat → GDAGRule}
    {hmk : ∀ idx, idx < p.lines.length → (fLinePairs p.lines).getD idx ([], []) = (Γ, Δ) →
      (GDAGLine.mk lhs rhs (mkRule idx)).isValid none (fLinePairs p.lines) = true} :
    gDagSize (fullGAppendUnary lhs rhs hL hR p mkRule hmk) = gDagSize p + seqSize lhs rhs := by
  simp only [fullGAppendUnary, gDagSize, fgdlU, gDagLinesSize_append, gDagLinesSize, Nat.add_zero]

/-- Combine two `FullGProof` derivations with a binary rule line. -/
def fullGAppendBinary (lhs rhs : List QForm) (hL : ∀ γ ∈ lhs, lcQ 0 γ = true)
    (hR : ∀ δ ∈ rhs, lcQ 0 δ = true) {Γ₁ Δ₁ Γ₂ Δ₂ : List QForm}
    (p₁ : FullGProof Γ₁ Δ₁) (p₂ : FullGProof Γ₂ Δ₂)
    (mkRule : Nat → Nat → GDAGRule)
    (hmk : ∀ idx₁ idx₂, idx₁ < p₁.lines.length → idx₂ < p₂.lines.length →
      (fLinePairs p₁.lines ++ fLinePairs (p₂.lines.map (shiftLineIndices p₁.lines.length))).getD
        idx₁ ([], []) = (Γ₁, Δ₁) →
      (fLinePairs p₁.lines ++ fLinePairs (p₂.lines.map (shiftLineIndices p₁.lines.length))).getD
        (p₁.lines.length + idx₂) ([], []) = (Γ₂, Δ₂) →
      (GDAGLine.mk lhs rhs (mkRule idx₁ (p₁.lines.length + idx₂))).isValid none
        (fLinePairs p₁.lines ++ fLinePairs (p₂.lines.map (shiftLineIndices p₁.lines.length))) = true) :
    FullGProof lhs rhs :=
  { lines := fgdlB lhs rhs p₁.lines p₂.lines mkRule
    valid := by
      have _ := hL; have _ := hR
      exact fgdlB_valid_raw p₁.valid p₁.nonempty p₁.last_eq p₂.valid p₂.nonempty p₂.last_eq mkRule hmk
    nonempty := (fg_snoc_ne_last (p₁.lines ++ p₂.lines.map (shiftLineIndices p₁.lines.length))
      lhs rhs _).1
    last_eq := (fg_snoc_ne_last (p₁.lines ++ p₂.lines.map (shiftLineIndices p₁.lines.length))
      lhs rhs _).2 }

/-- Size identity for `fullGAppendBinary`. -/
theorem fullGAppendBinary_size {lhs rhs : List QForm} {hL : ∀ γ ∈ lhs, lcQ 0 γ = true}
    {hR : ∀ δ ∈ rhs, lcQ 0 δ = true} {Γ₁ Δ₁ Γ₂ Δ₂ : List QForm}
    {p₁ : FullGProof Γ₁ Δ₁} {p₂ : FullGProof Γ₂ Δ₂}
    {mkRule : Nat → Nat → GDAGRule}
    {hmk : ∀ idx₁ idx₂, idx₁ < p₁.lines.length → idx₂ < p₂.lines.length →
      (fLinePairs p₁.lines ++ fLinePairs (p₂.lines.map (shiftLineIndices p₁.lines.length))).getD
        idx₁ ([], []) = (Γ₁, Δ₁) →
      (fLinePairs p₁.lines ++ fLinePairs (p₂.lines.map (shiftLineIndices p₁.lines.length))).getD
        (p₁.lines.length + idx₂) ([], []) = (Γ₂, Δ₂) →
      (GDAGLine.mk lhs rhs (mkRule idx₁ (p₁.lines.length + idx₂))).isValid none
        (fLinePairs p₁.lines ++ fLinePairs (p₂.lines.map (shiftLineIndices p₁.lines.length))) = true} :
    gDagSize (fullGAppendBinary lhs rhs hL hR p₁ p₂ mkRule hmk) =
      gDagSize p₁ + gDagSize p₂ + seqSize lhs rhs := by
  simp only [fullGAppendBinary, gDagSize, fgdlB, gDagLinesSize_append,
    gDagLinesSize_map_shift, gDagLinesSize, Nat.add_zero]

/-- Characterization of `lineFormulasAllowed none`. -/
theorem lineFormulasAllowed_none_iff {lhs rhs : List QForm} :
    lineFormulasAllowed none lhs rhs = true ↔
      (∀ γ ∈ lhs, lcQ 0 γ = true) ∧ (∀ δ ∈ rhs, lcQ 0 δ = true) := by
  simp only [lineFormulasAllowed, Bool.and_eq_true, List.all_eq_true]

/-- Cast the antecedent list of a `FullGProof` along propositional equality. -/
def fullGCastL {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂) (d : FullGProof Γ₁ Δ) : FullGProof Γ₂ Δ :=
  h ▸ d

/-- Cast the succedent list of a `FullGProof` along propositional equality. -/
def fullGCastR {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂) (d : FullGProof Γ Δ₁) : FullGProof Γ Δ₂ :=
  h ▸ d

/-- `fullGCastL` preserves `gDagSize` identically. -/
@[simp] theorem fullGCastL_size {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂) (d : FullGProof Γ₁ Δ) :
    gDagSize (fullGCastL h d) = gDagSize d := by
  subst h; rfl

/-- `fullGCastR` preserves `gDagSize` identically. -/
@[simp] theorem fullGCastR_size {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂) (d : FullGProof Γ Δ₁) :
    gDagSize (fullGCastR h d) = gDagSize d := by
  subst h; rfl

/-- General membership axiom in `FullGProof`: `Γ ⊢ Δ` whenever `A ∈ Γ` and `A ∈ Δ`. -/
def fullGAxMem (A : QForm) {Γ Δ : List QForm} (hL : A ∈ Γ) (hR : A ∈ Δ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    FullGProof Γ Δ where
  lines := [⟨Γ, Δ, .ax A⟩]
  valid := by
    simp only [gDagLinesValid, Bool.and_true, GDAGLine.isValid, lineFormulasAllowed_none_iff.mpr ⟨hΓ, hΔ⟩,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hL, hR⟩
  nonempty := List.cons_ne_nil _ _
  last_eq := ⟨rfl, rfl⟩

/-- Size of `fullGAxMem`. -/
@[simp] theorem fullGAxMem_size (A : QForm) {Γ Δ : List QForm} (hL : A ∈ Γ) (hR : A ∈ Δ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    gDagSize (fullGAxMem A hL hR hΓ hΔ) = seqSize Γ Δ := by
  simp [fullGAxMem, gDagSize, gDagLinesSize]

/-- Identity axiom `[A] ⊢ [A]` in `FullGProof`. -/
def fullGAx (A : QForm) (hA : lcQ 0 A = true) : FullGProof [A] [A] :=
  fullGAxMem A List.mem_cons_self List.mem_cons_self
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hA)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hA)

/-- Bottom-left axiom in `FullGProof`. -/
def fullGBotL {Γ Δ : List QForm} (hbot : QForm.bot ∈ Γ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) : FullGProof Γ Δ where
  lines := [⟨Γ, Δ, .botL⟩]
  valid := by
    simp only [gDagLinesValid, Bool.and_true, GDAGLine.isValid, lineFormulasAllowed_none_iff.mpr ⟨hΓ, hΔ⟩,
      Bool.true_and, decide_eq_true_eq]
    exact hbot
  nonempty := List.cons_ne_nil _ _
  last_eq := ⟨rfl, rfl⟩

/-- Top-right axiom in `FullGProof`. -/
def fullGTopR {Γ Δ : List QForm} (htop : QForm.top ∈ Δ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) : FullGProof Γ Δ where
  lines := [⟨Γ, Δ, .topR⟩]
  valid := by
    simp only [gDagLinesValid, Bool.and_true, GDAGLine.isValid, lineFormulasAllowed_none_iff.mpr ⟨hΓ, hΔ⟩,
      Bool.true_and, decide_eq_true_eq]
    exact htop
  nonempty := List.cons_ne_nil _ _
  last_eq := ⟨rfl, rfl⟩

/-- Size of `fullGBotL`. -/
@[simp] theorem fullGBotL_size {Γ Δ : List QForm} (hbot : QForm.bot ∈ Γ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    gDagSize (fullGBotL hbot hΓ hΔ) = seqSize Γ Δ := by
  simp [fullGBotL, gDagSize, gDagLinesSize]

/-- Size of `fullGTopR`. -/
@[simp] theorem fullGTopR_size {Γ Δ : List QForm} (htop : QForm.top ∈ Δ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    gDagSize (fullGTopR htop hΓ hΔ) = seqSize Γ Δ := by
  simp [fullGTopR, gDagSize, gDagLinesSize]

/-- Left weakening rule in `FullGProof`. -/
def fullGWeakenL {Γ Δ : List QForm} (A : QForm) (hA : lcQ 0 A = true) (d : FullGProof Γ Δ) :
    FullGProof (A :: Γ) Δ :=
  fullGAppendUnary (A :: Γ) Δ
    (fun γ h => (List.mem_cons.mp h).elim (· ▸ hA) ((fullGProof_all_lcQ d).1 γ))
    (fullGProof_all_lcQ d).2 d (.weakenL · A)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr ⟨fun γ h =>
        (List.mem_cons.mp h).elim (· ▸ hA) ((fullGProof_all_lcQ d).1 γ),
        (fullGProof_all_lcQ d).2⟩, hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGWeakenL`. -/
@[simp] theorem fullGWeakenL_size {Γ Δ : List QForm} (A : QForm) (hA : lcQ 0 A = true)
    (d : FullGProof Γ Δ) :
    gDagSize (fullGWeakenL A hA d) = gDagSize d + seqSize (A :: Γ) Δ :=
  fullGAppendUnary_size

/-- Right weakening rule in `FullGProof`. -/
def fullGWeakenR {Γ Δ : List QForm} (A : QForm) (hA : lcQ 0 A = true) (d : FullGProof Γ Δ) :
    FullGProof Γ (A :: Δ) :=
  fullGAppendUnary Γ (A :: Δ)
    (fullGProof_all_lcQ d).1
    (fun δ h => (List.mem_cons.mp h).elim (· ▸ hA) ((fullGProof_all_lcQ d).2 δ))
    d (.weakenR · A)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr ⟨(fullGProof_all_lcQ d).1,
        fun δ h => (List.mem_cons.mp h).elim (· ▸ hA) ((fullGProof_all_lcQ d).2 δ)⟩, hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGWeakenR`. -/
@[simp] theorem fullGWeakenR_size {Γ Δ : List QForm} (A : QForm) (hA : lcQ 0 A = true)
    (d : FullGProof Γ Δ) :
    gDagSize (fullGWeakenR A hA d) = gDagSize d + seqSize Γ (A :: Δ) :=
  fullGAppendUnary_size

/-- Left contraction rule in `FullGProof`. -/
def fullGContractL {Γ Δ : List QForm} (A : QForm) (d : FullGProof (A :: A :: Γ) Δ) :
    FullGProof (A :: Γ) Δ :=
  fullGAppendUnary (A :: Γ) Δ
    (fun γ h => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ h))
    (fullGProof_all_lcQ d).2 d (.contractL · A)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨fun γ h => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ h), (fullGProof_all_lcQ d).2⟩,
        hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGContractL`. -/
@[simp] theorem fullGContractL_size {Γ Δ : List QForm} (A : QForm) (d : FullGProof (A :: A :: Γ) Δ) :
    gDagSize (fullGContractL A d) = gDagSize d + seqSize (A :: Γ) Δ :=
  fullGAppendUnary_size

/-- Right contraction rule in `FullGProof`. -/
def fullGContractR {Γ Δ : List QForm} (A : QForm) (d : FullGProof Γ (A :: A :: Δ)) :
    FullGProof Γ (A :: Δ) :=
  fullGAppendUnary Γ (A :: Δ)
    (fullGProof_all_lcQ d).1
    (fun δ h => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ h))
    d (.contractR · A)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨(fullGProof_all_lcQ d).1, fun δ h => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ h)⟩,
        hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGContractR`. -/
@[simp] theorem fullGContractR_size {Γ Δ : List QForm} (A : QForm) (d : FullGProof Γ (A :: A :: Δ)) :
    gDagSize (fullGContractR A d) = gDagSize d + seqSize Γ (A :: Δ) :=
  fullGAppendUnary_size

/-- Left exchange rule in `FullGProof`. -/
def fullGExchangeL {Γ₁ Γ₂ Δ : List QForm} (A B : QForm)
    (d : FullGProof (Γ₁ ++ A :: B :: Γ₂) Δ) : FullGProof (Γ₁ ++ B :: A :: Γ₂) Δ :=
  fullGAppendUnary (Γ₁ ++ B :: A :: Γ₂) Δ
    (fun γ h => (fullGProof_all_lcQ d).1 γ (by
      simp only [List.mem_append, List.mem_cons] at h ⊢; tauto))
    (fullGProof_all_lcQ d).2 d (.exchangeL · Γ₁ Γ₂ A B)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨fun γ h => (fullGProof_all_lcQ d).1 γ (by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto),
         (fullGProof_all_lcQ d).2⟩, hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGExchangeL`. -/
@[simp] theorem fullGExchangeL_size {Γ₁ Γ₂ Δ : List QForm} (A B : QForm)
    (d : FullGProof (Γ₁ ++ A :: B :: Γ₂) Δ) :
    gDagSize (fullGExchangeL A B d) = gDagSize d + seqSize (Γ₁ ++ B :: A :: Γ₂) Δ :=
  fullGAppendUnary_size

/-- Right exchange rule in `FullGProof`. -/
def fullGExchangeR {Γ Δ₁ Δ₂ : List QForm} (A B : QForm)
    (d : FullGProof Γ (Δ₁ ++ A :: B :: Δ₂)) : FullGProof Γ (Δ₁ ++ B :: A :: Δ₂) :=
  fullGAppendUnary Γ (Δ₁ ++ B :: A :: Δ₂)
    (fullGProof_all_lcQ d).1
    (fun δ h => (fullGProof_all_lcQ d).2 δ (by
      simp only [List.mem_append, List.mem_cons] at h ⊢; tauto))
    d (.exchangeR · Δ₁ Δ₂ A B)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨(fullGProof_all_lcQ d).1,
         fun δ h => (fullGProof_all_lcQ d).2 δ (by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)⟩,
        hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGExchangeR`. -/
@[simp] theorem fullGExchangeR_size {Γ Δ₁ Δ₂ : List QForm} (A B : QForm)
    (d : FullGProof Γ (Δ₁ ++ A :: B :: Δ₂)) :
    gDagSize (fullGExchangeR A B d) = gDagSize d + seqSize Γ (Δ₁ ++ B :: A :: Δ₂) :=
  fullGAppendUnary_size

/-- Negation-left rule in `FullGProof`. -/
def fullGNegL {Γ Δ : List QForm} (A : QForm) (d : FullGProof Γ (A :: Δ)) :
    FullGProof (.neg A :: Γ) Δ :=
  let hL : ∀ γ ∈ (.neg A :: Γ), lcQ 0 γ = true := fun γ h =>
    (List.mem_cons.mp h).elim (fun h => h ▸ (fullGProof_all_lcQ d).2 A List.mem_cons_self)
      ((fullGProof_all_lcQ d).1 γ)
  let hR : ∀ δ ∈ Δ, lcQ 0 δ = true := fun δ h =>
    (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ h)
  fullGAppendUnary (.neg A :: Γ) Δ hL hR d (.negL · A)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGNegL`. -/
@[simp] theorem fullGNegL_size {Γ Δ : List QForm} (A : QForm) (d : FullGProof Γ (A :: Δ)) :
    gDagSize (fullGNegL A d) = gDagSize d + seqSize (.neg A :: Γ) Δ := by
  dsimp only [fullGNegL]; exact fullGAppendUnary_size

/-- Negation-right rule in `FullGProof`. -/
def fullGNegR {Γ Δ : List QForm} (A : QForm) (d : FullGProof (A :: Γ) Δ) :
    FullGProof Γ (.neg A :: Δ) :=
  let hL : ∀ γ ∈ Γ, lcQ 0 γ = true := fun γ h =>
    (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ h)
  let hR : ∀ δ ∈ (.neg A :: Δ), lcQ 0 δ = true := fun δ h =>
    (List.mem_cons.mp h).elim (fun h => h ▸ (fullGProof_all_lcQ d).1 A List.mem_cons_self)
      ((fullGProof_all_lcQ d).2 δ)
  fullGAppendUnary Γ (.neg A :: Δ) hL hR d (.negR · A)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGNegR`. -/
@[simp] theorem fullGNegR_size {Γ Δ : List QForm} (A : QForm) (d : FullGProof (A :: Γ) Δ) :
    gDagSize (fullGNegR A d) = gDagSize d + seqSize Γ (.neg A :: Δ) := by
  dsimp only [fullGNegR]; exact fullGAppendUnary_size

/-- Conjunction-left rule in `FullGProof`. -/
def fullGAndL {Γ Δ : List QForm} (A B : QForm) (d : FullGProof (A :: B :: Γ) Δ) :
    FullGProof (.and A B :: Γ) Δ :=
  fullGAppendUnary (.and A B :: Γ) Δ
    (fun γ h => (List.mem_cons.mp h).elim (fun h => by
      subst h; simp only [lcQ, Bool.and_eq_true]
      exact ⟨(fullGProof_all_lcQ d).1 A List.mem_cons_self,
        (fullGProof_all_lcQ d).1 B (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
      (fun hΓ => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΓ))))
    (fullGProof_all_lcQ d).2 d (.andL · A B)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨fun γ h => (List.mem_cons.mp h).elim (fun h => by
          subst h; simp only [lcQ, Bool.and_eq_true]
          exact ⟨(fullGProof_all_lcQ d).1 A List.mem_cons_self,
            (fullGProof_all_lcQ d).1 B (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
          (fun hΓ => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΓ))),
         (fullGProof_all_lcQ d).2⟩, hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGAndL`. -/
@[simp] theorem fullGAndL_size {Γ Δ : List QForm} (A B : QForm) (d : FullGProof (A :: B :: Γ) Δ) :
    gDagSize (fullGAndL A B d) = gDagSize d + seqSize (.and A B :: Γ) Δ :=
  fullGAppendUnary_size

/-- Conjunction-right rule in `FullGProof`. -/
def fullGAndR {Γ Δ : List QForm} (A B : QForm)
    (d₁ : FullGProof Γ (A :: Δ)) (d₂ : FullGProof Γ (B :: Δ)) :
    FullGProof Γ (.and A B :: Δ) :=
  fullGAppendBinary Γ (.and A B :: Δ)
    (fullGProof_all_lcQ d₁).1
    (fun δ h => (List.mem_cons.mp h).elim (fun h => by
      subst h; simp only [lcQ, Bool.and_eq_true]
      exact ⟨(fullGProof_all_lcQ d₁).2 A List.mem_cons_self,
        (fullGProof_all_lcQ d₂).2 B List.mem_cons_self⟩)
      (fun hΔ => (fullGProof_all_lcQ d₁).2 δ (List.mem_cons_of_mem _ hΔ)))
    d₁ d₂ (.andR · · A B)
    (fun idx₁ idx₂ hlt1 hlt2 hs1 hs2 => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨(fullGProof_all_lcQ d₁).1,
         fun δ h => (List.mem_cons.mp h).elim (fun h => by
          subst h; simp only [lcQ, Bool.and_eq_true]
          exact ⟨(fullGProof_all_lcQ d₁).2 A List.mem_cons_self,
            (fullGProof_all_lcQ d₂).2 B List.mem_cons_self⟩)
          (fun hΔ => (fullGProof_all_lcQ d₁).2 δ (List.mem_cons_of_mem _ hΔ))⟩, hs1, hs2]
      simp [fLinePairs, Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right _ _),
        Nat.add_lt_add_left hlt2 _])

/-- Size identity for `fullGAndR`. -/
@[simp] theorem fullGAndR_size {Γ Δ : List QForm} (A B : QForm)
    (d₁ : FullGProof Γ (A :: Δ)) (d₂ : FullGProof Γ (B :: Δ)) :
    gDagSize (fullGAndR A B d₁ d₂) = gDagSize d₁ + gDagSize d₂ + seqSize Γ (.and A B :: Δ) :=
  fullGAppendBinary_size

/-- Disjunction-left rule in `FullGProof`. -/
def fullGOrL {Γ Δ : List QForm} (A B : QForm)
    (d₁ : FullGProof (A :: Γ) Δ) (d₂ : FullGProof (B :: Γ) Δ) :
    FullGProof (.or A B :: Γ) Δ :=
  fullGAppendBinary (.or A B :: Γ) Δ
    (fun γ h => (List.mem_cons.mp h).elim (fun h => by
      subst h; simp only [lcQ, Bool.and_eq_true]
      exact ⟨(fullGProof_all_lcQ d₁).1 A List.mem_cons_self,
        (fullGProof_all_lcQ d₂).1 B List.mem_cons_self⟩)
      (fun hΓ => (fullGProof_all_lcQ d₁).1 γ (List.mem_cons_of_mem _ hΓ)))
    (fullGProof_all_lcQ d₁).2 d₁ d₂ (.orL · · A B)
    (fun idx₁ idx₂ hlt1 hlt2 hs1 hs2 => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨fun γ h => (List.mem_cons.mp h).elim (fun h => by
          subst h; simp only [lcQ, Bool.and_eq_true]
          exact ⟨(fullGProof_all_lcQ d₁).1 A List.mem_cons_self,
            (fullGProof_all_lcQ d₂).1 B List.mem_cons_self⟩)
          (fun hΓ => (fullGProof_all_lcQ d₁).1 γ (List.mem_cons_of_mem _ hΓ)),
         (fullGProof_all_lcQ d₁).2⟩, hs1, hs2]
      simp [fLinePairs, Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right _ _),
        Nat.add_lt_add_left hlt2 _])

/-- Size identity for `fullGOrL`. -/
@[simp] theorem fullGOrL_size {Γ Δ : List QForm} (A B : QForm)
    (d₁ : FullGProof (A :: Γ) Δ) (d₂ : FullGProof (B :: Γ) Δ) :
    gDagSize (fullGOrL A B d₁ d₂) = gDagSize d₁ + gDagSize d₂ + seqSize (.or A B :: Γ) Δ :=
  fullGAppendBinary_size

/-- Disjunction-right rule in `FullGProof`. -/
def fullGOrR {Γ Δ : List QForm} (A B : QForm) (d : FullGProof Γ (A :: B :: Δ)) :
    FullGProof Γ (.or A B :: Δ) :=
  fullGAppendUnary Γ (.or A B :: Δ)
    (fullGProof_all_lcQ d).1
    (fun δ h => (List.mem_cons.mp h).elim (fun h => by
      subst h; simp only [lcQ, Bool.and_eq_true]
      exact ⟨(fullGProof_all_lcQ d).2 A List.mem_cons_self,
        (fullGProof_all_lcQ d).2 B (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
      (fun hΔ => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΔ))))
    d (.orR · A B)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨(fullGProof_all_lcQ d).1,
         fun δ h => (List.mem_cons.mp h).elim (fun h => by
          subst h; simp only [lcQ, Bool.and_eq_true]
          exact ⟨(fullGProof_all_lcQ d).2 A List.mem_cons_self,
            (fullGProof_all_lcQ d).2 B (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
          (fun hΔ => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΔ)))⟩,
        hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGOrR`. -/
@[simp] theorem fullGOrR_size {Γ Δ : List QForm} (A B : QForm) (d : FullGProof Γ (A :: B :: Δ)) :
    gDagSize (fullGOrR A B d) = gDagSize d + seqSize Γ (.or A B :: Δ) :=
  fullGAppendUnary_size

/-- Implication-left rule in `FullGProof`. -/
def fullGImpL {Γ Δ : List QForm} (A B : QForm)
    (d₁ : FullGProof Γ (A :: Δ)) (d₂ : FullGProof (B :: Γ) Δ) :
    FullGProof (.imp A B :: Γ) Δ :=
  fullGAppendBinary (.imp A B :: Γ) Δ
    (fun γ h => (List.mem_cons.mp h).elim (fun h => by
      subst h; simp only [lcQ, Bool.and_eq_true]
      exact ⟨(fullGProof_all_lcQ d₁).2 A List.mem_cons_self,
        (fullGProof_all_lcQ d₂).1 B List.mem_cons_self⟩)
      ((fullGProof_all_lcQ d₁).1 γ))
    (fullGProof_all_lcQ d₂).2 d₁ d₂ (.impL · · A B)
    (fun idx₁ idx₂ hlt1 hlt2 hs1 hs2 => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨fun γ h => (List.mem_cons.mp h).elim (fun h => by
          subst h; simp only [lcQ, Bool.and_eq_true]
          exact ⟨(fullGProof_all_lcQ d₁).2 A List.mem_cons_self,
            (fullGProof_all_lcQ d₂).1 B List.mem_cons_self⟩)
          ((fullGProof_all_lcQ d₁).1 γ),
         (fullGProof_all_lcQ d₂).2⟩, hs1, hs2]
      simp [fLinePairs, Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right _ _),
        Nat.add_lt_add_left hlt2 _])

/-- Size identity for `fullGImpL`. -/
@[simp] theorem fullGImpL_size {Γ Δ : List QForm} (A B : QForm)
    (d₁ : FullGProof Γ (A :: Δ)) (d₂ : FullGProof (B :: Γ) Δ) :
    gDagSize (fullGImpL A B d₁ d₂) = gDagSize d₁ + gDagSize d₂ + seqSize (.imp A B :: Γ) Δ :=
  fullGAppendBinary_size

/-- Implication-right rule in `FullGProof`. -/
def fullGImpR {Γ Δ : List QForm} (A B : QForm) (d : FullGProof (A :: Γ) (B :: Δ)) :
    FullGProof Γ (.imp A B :: Δ) :=
  fullGAppendUnary Γ (.imp A B :: Δ)
    (fun γ h => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ h))
    (fun δ h => (List.mem_cons.mp h).elim (fun h => by
      subst h; simp only [lcQ, Bool.and_eq_true]
      exact ⟨(fullGProof_all_lcQ d).1 A List.mem_cons_self,
        (fullGProof_all_lcQ d).2 B List.mem_cons_self⟩)
      (fun hΔ => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ hΔ)))
    d (.impR · A B)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨fun γ h => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ h),
         fun δ h => (List.mem_cons.mp h).elim (fun h => by
          subst h; simp only [lcQ, Bool.and_eq_true]
          exact ⟨(fullGProof_all_lcQ d).1 A List.mem_cons_self,
            (fullGProof_all_lcQ d).2 B List.mem_cons_self⟩)
          (fun hΔ => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ hΔ))⟩, hs]
      simp [fLinePairs, hlt])

/-- Size identity for `fullGImpR`. -/
@[simp] theorem fullGImpR_size {Γ Δ : List QForm} (A B : QForm) (d : FullGProof (A :: Γ) (B :: Δ)) :
    gDagSize (fullGImpR A B d) = gDagSize d + seqSize Γ (.imp A B :: Δ) :=
  fullGAppendUnary_size

/-- Primitive existential-right rule in `FullGProof` (requires `IsQFree B = true`). -/
def fullGExR {Γ Δ : List QForm} (A B : QForm) (hB : IsQFree B = true) (hA : lcQ 1 A = true)
    (d : FullGProof Γ (openQ 0 B A :: Δ)) : FullGProof Γ (.ex A :: Δ) :=
  fullGAppendUnary Γ (.ex A :: Δ)
    (fullGProof_all_lcQ d).1
    (fun δ h => (List.mem_cons.mp h).elim (fun h => by subst h; exact hA)
      (fun hΔ => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ hΔ)))
    d (.exR · A B)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨(fullGProof_all_lcQ d).1,
         fun δ h => (List.mem_cons.mp h).elim (fun h => by subst h; exact hA)
          (fun hΔ => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ hΔ))⟩, hs]
      simp [fLinePairs, hlt, hB])

/-- Size identity for `fullGExR`. -/
@[simp] theorem fullGExR_size {Γ Δ : List QForm} (A B : QForm) (hB : IsQFree B = true)
    (hA : lcQ 1 A = true) (d : FullGProof Γ (openQ 0 B A :: Δ)) :
    gDagSize (fullGExR A B hB hA d) = gDagSize d + seqSize Γ (.ex A :: Δ) :=
  fullGAppendUnary_size

/-- Primitive existential-left rule in `FullGProof`. -/
def fullGExL {Γ Δ : List QForm} (A : QForm) (q : Nat)
    (hFresh : freshForSeq q Γ Δ A = true) (hA : lcQ 1 A = true)
    (d : FullGProof (openQ 0 (.fvar q) A :: Γ) Δ) : FullGProof (.ex A :: Γ) Δ :=
  fullGAppendUnary (.ex A :: Γ) Δ
    (fun γ h => (List.mem_cons.mp h).elim (fun h => by subst h; exact hA)
      (fun hΓ => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ hΓ)))
    (fullGProof_all_lcQ d).2 d (.exL · A q)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨fun γ h => (List.mem_cons.mp h).elim (fun h => by subst h; exact hA)
          (fun hΓ => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ hΓ)),
         (fullGProof_all_lcQ d).2⟩, hs]
      simp [fLinePairs, hlt, hFresh])

/-- Size identity for `fullGExL`. -/
@[simp] theorem fullGExL_size {Γ Δ : List QForm} (A : QForm) (q : Nat)
    (hFresh : freshForSeq q Γ Δ A = true) (hA : lcQ 1 A = true)
    (d : FullGProof (openQ 0 (.fvar q) A :: Γ) Δ) :
    gDagSize (fullGExL A q hFresh hA d) = gDagSize d + seqSize (.ex A :: Γ) Δ :=
  fullGAppendUnary_size

/-- Primitive universal-left rule in `FullGProof` (requires `IsQFree B = true`). -/
def fullGAllL {Γ Δ : List QForm} (A B : QForm) (hB : IsQFree B = true) (hA : lcQ 1 A = true)
    (d : FullGProof (openQ 0 B A :: Γ) Δ) : FullGProof (.all A :: Γ) Δ :=
  fullGAppendUnary (.all A :: Γ) Δ
    (fun γ h => (List.mem_cons.mp h).elim (fun h => by subst h; exact hA)
      (fun hΓ => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ hΓ)))
    (fullGProof_all_lcQ d).2 d (.allL · A B)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨fun γ h => (List.mem_cons.mp h).elim (fun h => by subst h; exact hA)
          (fun hΓ => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ hΓ)),
         (fullGProof_all_lcQ d).2⟩, hs]
      simp [fLinePairs, hlt, hB])

/-- Size identity for `fullGAllL`. -/
@[simp] theorem fullGAllL_size {Γ Δ : List QForm} (A B : QForm) (hB : IsQFree B = true)
    (hA : lcQ 1 A = true) (d : FullGProof (openQ 0 B A :: Γ) Δ) :
    gDagSize (fullGAllL A B hB hA d) = gDagSize d + seqSize (.all A :: Γ) Δ :=
  fullGAppendUnary_size

/-- Primitive universal-right rule in `FullGProof`. -/
def fullGAllR {Γ Δ : List QForm} (A : QForm) (q : Nat)
    (hFresh : freshForSeq q Γ Δ A = true) (hA : lcQ 1 A = true)
    (d : FullGProof Γ (openQ 0 (.fvar q) A :: Δ)) : FullGProof Γ (.all A :: Δ) :=
  fullGAppendUnary Γ (.all A :: Δ)
    (fullGProof_all_lcQ d).1
    (fun δ h => (List.mem_cons.mp h).elim (fun h => by subst h; exact hA)
      (fun hΔ => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ hΔ)))
    d (.allR · A q)
    (fun idx hlt hs => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨(fullGProof_all_lcQ d).1,
         fun δ h => (List.mem_cons.mp h).elim (fun h => by subst h; exact hA)
          (fun hΔ => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ hΔ))⟩, hs]
      simp [fLinePairs, hlt, hFresh])

/-- Size identity for `fullGAllR`. -/
@[simp] theorem fullGAllR_size {Γ Δ : List QForm} (A : QForm) (q : Nat)
    (hFresh : freshForSeq q Γ Δ A = true) (hA : lcQ 1 A = true)
    (d : FullGProof Γ (openQ 0 (.fvar q) A :: Δ)) :
    gDagSize (fullGAllR A q hFresh hA d) = gDagSize d + seqSize Γ (.all A :: Δ) :=
  fullGAppendUnary_size

/-- Unbounded cut rule in `FullGProof` (requires only `lcQ 0 A = true`). -/
def fullGCut {Γ Δ : List QForm} (A : QForm) (hA : lcQ 0 A = true)
    (d₁ : FullGProof Γ (A :: Δ)) (d₂ : FullGProof (A :: Γ) Δ) : FullGProof Γ Δ :=
  fullGAppendBinary Γ Δ (fullGProof_all_lcQ d₁).1 (fullGProof_all_lcQ d₂).2 d₁ d₂ (.cut · · A)
    (fun idx₁ idx₂ hlt1 hlt2 hs1 hs2 => by
      dsimp only [GDAGLine.isValid]
      rw [lineFormulasAllowed_none_iff.mpr
        ⟨(fullGProof_all_lcQ d₁).1, (fullGProof_all_lcQ d₂).2⟩, hs1, hs2]
      simp [fLinePairs, cutFormulaAllowed, hA,
        Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right _ _), Nat.add_lt_add_left hlt2 _])

/-- Size identity for `fullGCut`. -/
@[simp] theorem fullGCut_size {Γ Δ : List QForm} (A : QForm) (hA : lcQ 0 A = true)
    (d₁ : FullGProof Γ (A :: Δ)) (d₂ : FullGProof (A :: Γ) Δ) :
    gDagSize (fullGCut A hA d₁ d₂) = gDagSize d₁ + gDagSize d₂ + seqSize Γ Δ :=
  fullGAppendBinary_size

/-- Prepend a list of formulas onto the LHS of a `FullGProof`. -/
def fullGWeakenLList : (extra : List QForm) → {Γ Δ : List QForm} →
    (∀ f ∈ extra, lcQ 0 f = true) → FullGProof Γ Δ → FullGProof (extra ++ Γ) Δ
  | [], _, _, _, d => d
  | f :: fs, _, _, hex, d =>
      fullGWeakenL f (hex f List.mem_cons_self)
        (fullGWeakenLList fs (fun g hg => hex g (List.mem_cons_of_mem _ hg)) d)

/-- Linear size bound for `fullGWeakenLList`. -/
theorem fullGWeakenLList_size : (extra : List QForm) → {Γ Δ : List QForm} →
    (hex : ∀ f ∈ extra, lcQ 0 f = true) → (d : FullGProof Γ Δ) →
    gDagSize (fullGWeakenLList extra hex d) ≤
      gDagSize d + extra.length * seqSize (extra ++ Γ) Δ
  | [], _, _, _, d => by simp [fullGWeakenLList]
  | f :: fs, Γ, Δ, hex, d => by
      have ih := fullGWeakenLList_size fs (fun g hg => hex g (List.mem_cons_of_mem _ hg)) d
      dsimp only [fullGWeakenLList]
      rw [fullGWeakenL_size]
      have hsub : seqSize (fs ++ Γ) Δ ≤ seqSize (f :: (fs ++ Γ)) Δ := by
        simp only [seqSize, qListSize]; omega
      have hmul := Nat.mul_le_mul_left fs.length hsub
      have hlen : (f :: fs).length = fs.length + 1 := rfl
      have heq1 : seqSize ((f :: fs) ++ Γ) Δ = seqSize (f :: (fs ++ Γ)) Δ := rfl
      have heq2 : seqSize (f :: fs.append Γ) Δ = seqSize (f :: (fs ++ Γ)) Δ := rfl
      rw [hlen, heq1, heq2, Nat.add_mul, Nat.one_mul]
      omega

/-- Prepend a list of formulas onto the RHS of a `FullGProof`. -/
def fullGWeakenRList : (extra : List QForm) → {Γ Δ : List QForm} →
    (∀ f ∈ extra, lcQ 0 f = true) → FullGProof Γ Δ → FullGProof Γ (extra ++ Δ)
  | [], _, _, _, d => d
  | f :: fs, _, _, hex, d =>
      fullGWeakenR f (hex f List.mem_cons_self)
        (fullGWeakenRList fs (fun g hg => hex g (List.mem_cons_of_mem _ hg)) d)

/-- Linear size bound for `fullGWeakenRList`. -/
theorem fullGWeakenRList_size : (extra : List QForm) → {Γ Δ : List QForm} →
    (hex : ∀ f ∈ extra, lcQ 0 f = true) → (d : FullGProof Γ Δ) →
    gDagSize (fullGWeakenRList extra hex d) ≤
      gDagSize d + extra.length * seqSize Γ (extra ++ Δ)
  | [], _, _, _, d => by simp [fullGWeakenRList]
  | f :: fs, Γ, Δ, hex, d => by
      have ih := fullGWeakenRList_size fs (fun g hg => hex g (List.mem_cons_of_mem _ hg)) d
      dsimp only [fullGWeakenRList]
      rw [fullGWeakenR_size]
      have hsub : seqSize Γ (fs ++ Δ) ≤ seqSize Γ (f :: (fs ++ Δ)) := by
        simp only [seqSize, qListSize]; omega
      have hmul := Nat.mul_le_mul_left fs.length hsub
      have hlen : (f :: fs).length = fs.length + 1 := rfl
      have heq1 : seqSize Γ ((f :: fs) ++ Δ) = seqSize Γ (f :: (fs ++ Δ)) := rfl
      have heq2 : seqSize Γ (f :: fs.append Δ) = seqSize Γ (f :: (fs ++ Δ)) := rfl
      rw [hlen, heq1, heq2, Nat.add_mul, Nat.one_mul]
      omega

private def fullGStructR {Γ Δ' : List QForm} (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hΔ' : ∀ δ ∈ Δ', lcQ 0 δ = true) :
    ∀ (Δ : List QForm), (∀ δ ∈ Δ, δ ∈ Δ') → FullGProof Γ Δ → FullGProof Γ Δ'
  | [], _, d => fullGCastR (List.append_nil _) (fullGWeakenRList Δ' hΔ' d)
  | a :: rest, hsub, d =>
      have ha : a ∈ Δ' := hsub a List.mem_cons_self
      have ha_lc : lcQ 0 a = true := hΔ' a ha
      have hna_lc : lcQ 0 (.neg a) = true := ha_lc
      fullGCut (.neg a) hna_lc
        (fullGNegR a (fullGAxMem a List.mem_cons_self ha
          (fun γ h => (List.mem_cons.mp h).elim (· ▸ ha_lc) (hΓ γ)) hΔ'))
        (fullGStructR (fun γ h => (List.mem_cons.mp h).elim (· ▸ hna_lc) (hΓ γ)) hΔ' rest
          (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) (fullGNegL a d))

private theorem fullGStructR_size {Γ Δ' : List QForm} (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hΔ' : ∀ δ ∈ Δ', lcQ 0 δ = true) :
    ∀ (Δ : List QForm) (hsub : ∀ δ ∈ Δ, δ ∈ Δ') (d : FullGProof Γ Δ),
      gDagSize (fullGStructR hΓ hΔ' Δ hsub d) ≤
        gDagSize d + (4 * Δ.length + Δ'.length) *
          (qListSize Γ + qListSize Δ + qListSize Δ' + Δ.length + 2)
  | [], _, d => by
      have h := fullGWeakenRList_size Δ' hΔ' d
      have hle : seqSize Γ (Δ' ++ []) ≤ qListSize Γ + qListSize [] + qListSize Δ' + 0 + 2 := by
        simp only [seqSize, qListSize_append, qListSize]; omega
      have hm := Nat.mul_le_mul_left Δ'.length hle
      simpa only [fullGStructR, fullGCastR_size, List.length_nil, Nat.mul_zero, Nat.zero_add] using
        Nat.le_trans h (by omega)
  | a :: rest, hsub, d => by
      have ha : a ∈ Δ' := hsub a List.mem_cons_self
      have ha_lc : lcQ 0 a = true := hΔ' a ha
      have hna_lc : lcQ 0 (.neg a) = true := ha_lc
      have hΓ' : ∀ γ ∈ (.neg a :: Γ), lcQ 0 γ = true :=
        fun γ h => (List.mem_cons.mp h).elim (· ▸ hna_lc) (hΓ γ)
      have hih := fullGStructR_size hΓ' hΔ' rest
        (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) (fullGNegL a d)
      set S := qListSize Γ + qListSize (a :: rest) + qListSize Δ' + (a :: rest).length + 2
      have hd1 : gDagSize (fullGNegL a d) = gDagSize d + seqSize (.neg a :: Γ) rest :=
        fullGNegL_size a d
      have hs1 : seqSize (.neg a :: Γ) rest ≤ S := by
        simp only [S, seqSize, qListSize, qSize, List.length_cons]; omega
      have hs_ih : qListSize (.neg a :: Γ) + qListSize rest + qListSize Δ' + rest.length + 2 = S := by
        simp only [S, qListSize, qSize, List.length_cons]; omega
      have hs_ax : seqSize (a :: Γ) Δ' ≤ S := by
        simp only [S, seqSize, qListSize, List.length_cons]; omega
      have hs_nr : seqSize Γ (.neg a :: Δ') ≤ S := by
        simp only [S, seqSize, qListSize, qSize, List.length_cons]; omega
      have hs_c : seqSize Γ Δ' ≤ S := by
        simp only [S, seqSize, qListSize, List.length_cons]; omega
      rw [hs_ih] at hih
      have hcut : gDagSize (fullGStructR hΓ hΔ' (a :: rest) hsub d) =
          seqSize (a :: Γ) Δ' + seqSize Γ (.neg a :: Δ') +
            gDagSize (fullGStructR hΓ' hΔ' rest
              (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) (fullGNegL a d)) +
            seqSize Γ Δ' := by
        have hc := fullGCut_size (.neg a) hna_lc
          (fullGNegR a (fullGAxMem a List.mem_cons_self ha
            (fun γ h => (List.mem_cons.mp h).elim (· ▸ ha_lc) (hΓ γ)) hΔ'))
          (fullGStructR hΓ' hΔ' rest
            (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) (fullGNegL a d))
        rw [fullGNegR_size, fullGAxMem_size] at hc
        exact Eq.trans hc (by omega)
      have hlen_c : (a :: rest).length = rest.length + 1 := rfl
      have hmul : (4 * rest.length + Δ'.length) * S + 4 * S =
          (4 * (rest.length + 1) + Δ'.length) * S := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      rw [hd1] at hih
      calc gDagSize (fullGStructR hΓ hΔ' (a :: rest) hsub d)
          = seqSize (a :: Γ) Δ' + seqSize Γ (.neg a :: Δ') +
              gDagSize (fullGStructR hΓ' hΔ' rest
                (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) (fullGNegL a d)) +
              seqSize Γ Δ' := hcut
        _ ≤ S + S + (gDagSize d + S + (4 * rest.length + Δ'.length) * S) + S := by omega
        _ = gDagSize d + ((4 * rest.length + Δ'.length) * S + 4 * S) := by omega
        _ = gDagSize d + (4 * (rest.length + 1) + Δ'.length) * S := by rw [hmul]
        _ = gDagSize d + (4 * (a :: rest).length + Δ'.length) * S := by rw [hlen_c]

private def fullGStructL {Γ' Δ' : List QForm} (hΓ' : ∀ γ ∈ Γ', lcQ 0 γ = true)
    (hΔ' : ∀ δ ∈ Δ', lcQ 0 δ = true) :
    ∀ (Γ : List QForm), (∀ γ ∈ Γ, γ ∈ Γ') → FullGProof Γ Δ' → FullGProof Γ' Δ'
  | [], _, d => fullGCastL (List.append_nil _) (fullGWeakenLList Γ' hΓ' d)
  | a :: rest, hsub, d =>
      have ha : a ∈ Γ' := hsub a List.mem_cons_self
      have ha_lc : lcQ 0 a = true := hΓ' a ha
      have hna_lc : lcQ 0 (.neg a) = true := ha_lc
      fullGCut (.neg a) hna_lc
        (fullGStructL hΓ' (fun δ h => (List.mem_cons.mp h).elim (· ▸ hna_lc) (hΔ' δ)) rest
          (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) (fullGNegR a d))
        (fullGNegL a (fullGAxMem a ha List.mem_cons_self hΓ'
          (fun δ h => (List.mem_cons.mp h).elim (· ▸ ha_lc) (hΔ' δ))))

private theorem fullGStructL_size {Γ' Δ' : List QForm} (hΓ' : ∀ γ ∈ Γ', lcQ 0 γ = true)
    (hΔ' : ∀ δ ∈ Δ', lcQ 0 δ = true) :
    ∀ (Γ : List QForm) (hsub : ∀ γ ∈ Γ, γ ∈ Γ') (d : FullGProof Γ Δ'),
      gDagSize (fullGStructL hΓ' hΔ' Γ hsub d) ≤
        gDagSize d + (4 * Γ.length + Γ'.length) *
          (qListSize Γ + qListSize Γ' + qListSize Δ' + Γ.length + 2)
  | [], _, d => by
      have h := fullGWeakenLList_size Γ' hΓ' d
      have hle : seqSize (Γ' ++ []) Δ' ≤ qListSize [] + qListSize Γ' + qListSize Δ' + 0 + 2 := by
        simp only [seqSize, qListSize_append, qListSize]; omega
      have hm := Nat.mul_le_mul_left Γ'.length hle
      simpa only [fullGStructL, fullGCastL_size, List.length_nil, Nat.mul_zero, Nat.zero_add] using
        Nat.le_trans h (by omega)
  | a :: rest, hsub, d => by
      have ha : a ∈ Γ' := hsub a List.mem_cons_self
      have ha_lc : lcQ 0 a = true := hΓ' a ha
      have hna_lc : lcQ 0 (.neg a) = true := ha_lc
      have hΔ'' : ∀ δ ∈ (.neg a :: Δ'), lcQ 0 δ = true :=
        fun δ h => (List.mem_cons.mp h).elim (· ▸ hna_lc) (hΔ' δ)
      have hih := fullGStructL_size hΓ' hΔ'' rest
        (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) (fullGNegR a d)
      set S := qListSize (a :: rest) + qListSize Γ' + qListSize Δ' + (a :: rest).length + 2
      have hd1 : gDagSize (fullGNegR a d) = gDagSize d + seqSize rest (.neg a :: Δ') :=
        fullGNegR_size a d
      have hs1 : seqSize rest (.neg a :: Δ') ≤ S := by
        simp only [S, seqSize, qListSize, qSize, List.length_cons]; omega
      have hs_ih : qListSize rest + qListSize Γ' + qListSize (.neg a :: Δ') + rest.length + 2 = S := by
        simp only [S, qListSize, qSize, List.length_cons]; omega
      have hs_ax : seqSize Γ' (a :: Δ') ≤ S := by
        simp only [S, seqSize, qListSize, List.length_cons]; omega
      have hs_nl : seqSize (.neg a :: Γ') Δ' ≤ S := by
        simp only [S, seqSize, qListSize, qSize, List.length_cons]; omega
      have hs_c : seqSize Γ' Δ' ≤ S := by
        simp only [S, seqSize, qListSize, List.length_cons]; omega
      rw [hs_ih] at hih
      have hcut : gDagSize (fullGStructL hΓ' hΔ' (a :: rest) hsub d) =
          gDagSize (fullGStructL hΓ' hΔ'' rest
            (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) (fullGNegR a d)) +
            (seqSize Γ' (a :: Δ') + seqSize (.neg a :: Γ') Δ') + seqSize Γ' Δ' := by
        have hc := fullGCut_size (.neg a) hna_lc
          (fullGStructL hΓ' hΔ'' rest
            (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) (fullGNegR a d))
          (fullGNegL a (fullGAxMem a ha List.mem_cons_self hΓ'
            (fun δ h => (List.mem_cons.mp h).elim (· ▸ ha_lc) (hΔ' δ))))
        rw [fullGNegL_size, fullGAxMem_size] at hc
        exact Eq.trans hc (by omega)
      have hlen_c : (a :: rest).length = rest.length + 1 := rfl
      have hmul : (4 * rest.length + Γ'.length) * S + 4 * S =
          (4 * (rest.length + 1) + Γ'.length) * S := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      rw [hd1] at hih
      calc gDagSize (fullGStructL hΓ' hΔ' (a :: rest) hsub d)
          = gDagSize (fullGStructL hΓ' hΔ'' rest
              (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) (fullGNegR a d)) +
              (seqSize Γ' (a :: Δ') + seqSize (.neg a :: Γ') Δ') + seqSize Γ' Δ' := hcut
        _ ≤ (gDagSize d + S + (4 * rest.length + Γ'.length) * S) + (S + S) + S := by omega
        _ = gDagSize d + ((4 * rest.length + Γ'.length) * S + 4 * S) := by omega
        _ = gDagSize d + (4 * (rest.length + 1) + Γ'.length) * S := by rw [hmul]
        _ = gDagSize d + (4 * (a :: rest).length + Γ'.length) * S := by rw [hlen_c]

/-- General linear-line structural rule in `FullGProof` (`Γ ⊆ Γ'`, `Δ ⊆ Δ'`). -/
def fullGStruct {Γ Γ' Δ Δ' : List QForm} (hL : ∀ f ∈ Γ, f ∈ Γ') (hR : ∀ g ∈ Δ, g ∈ Δ')
    (hΓ' : ∀ f ∈ Γ', lcQ 0 f = true) (hΔ' : ∀ g ∈ Δ', lcQ 0 g = true)
    (d : FullGProof Γ Δ) : FullGProof Γ' Δ' :=
  fullGStructL hΓ' hΔ' Γ hL (fullGStructR (fullGProof_all_lcQ d).1 hΔ' Δ hR d)

/-- Explicit polynomial `gDagSize` bound for `fullGStruct`. -/
theorem fullGStruct_size {Γ Γ' Δ Δ' : List QForm} (hL : ∀ f ∈ Γ, f ∈ Γ')
    (hR : ∀ g ∈ Δ, g ∈ Δ') (hΓ' : ∀ f ∈ Γ', lcQ 0 f = true) (hΔ' : ∀ g ∈ Δ', lcQ 0 g = true)
    (d : FullGProof Γ Δ) :
    gDagSize (fullGStruct hL hR hΓ' hΔ' d) ≤
      gDagSize d + 4 * (Γ.length + Γ'.length + Δ.length + Δ'.length + 1) *
        (qListSize Γ + qListSize Γ' + qListSize Δ + qListSize Δ' + Γ.length + Δ.length + 4) := by
  dsimp only [fullGStruct]
  have h1 := fullGStructR_size (fullGProof_all_lcQ d).1 hΔ' Δ hR d
  have h2 := fullGStructL_size hΓ' hΔ' Γ hL (fullGStructR (fullGProof_all_lcQ d).1 hΔ' Δ hR d)
  set K := Γ.length + Γ'.length + Δ.length + Δ'.length + 1
  set S := qListSize Γ + qListSize Γ' + qListSize Δ + qListSize Δ' + Γ.length + Δ.length + 4
  have hs1 : qListSize Γ + qListSize Δ + qListSize Δ' + Δ.length + 2 ≤ S := by omega
  have hs2 : qListSize Γ + qListSize Γ' + qListSize Δ' + Γ.length + 2 ≤ S := by omega
  have b1 := Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs1) _)
  have b2 := Nat.le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs2) _)
  have hk : (4 * Δ.length + Δ'.length) + (4 * Γ.length + Γ'.length) ≤ 4 * K := by omega
  have hkm := Nat.mul_le_mul_right S hk
  rw [Nat.add_mul] at hkm
  omega

/-- Introduce `qConj fs` on the RHS from component proofs `Γ ⊢ f :: Δ` (`f ∈ fs`). -/
def fullGConjRList {Γ Δ : List QForm} (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    (fs : List QForm) → ((f : QForm) → f ∈ fs → FullGProof Γ (f :: Δ)) →
    FullGProof Γ (qConj fs :: Δ)
  | [], _ => fullGTopR List.mem_cons_self hΓ (fun δ h =>
      (List.mem_cons.mp h).elim (· ▸ rfl) (hΔ δ))
  | f :: rest, h =>
      fullGAndR f (qConj rest) (h f List.mem_cons_self)
        (fullGConjRList hΓ hΔ rest fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- Linear `gDagSize` bound for `fullGConjRList`. -/
theorem fullGConjRList_size {Γ Δ : List QForm} (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) (fs : List QForm) (B : Nat)
    (h : (f : QForm) → f ∈ fs → FullGProof Γ (f :: Δ))
    (hB : ∀ f (hf : f ∈ fs), gDagSize (h f hf) ≤ B) :
    gDagSize (fullGConjRList hΓ hΔ fs h) ≤
      (fs.length + 1) * (B + 2 * qListSize fs + seqSize Γ Δ + 4) := by
  induction fs with
  | nil => simp [fullGConjRList, fullGTopR, gDagSize, gDagLinesSize, seqSize, qListSize, qConj, qSize]; omega
  | cons f rest ih =>
      have hf := hB f List.mem_cons_self
      have hrest := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
        (fun g hg => hB g (List.mem_cons_of_mem _ hg))
      have hlen_le : ∀ xs : List QForm, xs.length ≤ qListSize xs := by
        intro xs; induction xs with
        | nil => simp [qListSize]
        | cons x xs' ihx =>
            have hx := qSize_pos x; simp only [qListSize, List.length_cons]; omega
      have hr := hlen_le rest
      have hand := fullGAndR_size f (qConj rest) (h f List.mem_cons_self)
        (fullGConjRList hΓ hΔ rest fun g hg => h g (List.mem_cons_of_mem _ hg))
      dsimp only [fullGConjRList]
      change gDagSize (fullGAndR f (qConj rest) _ _) ≤ _
      rw [hand]
      simp only [seqSize, qListSize, qSize, qSize_qConj, List.length_cons] at hrest ⊢
      set S := B + 2 * (qSize f + qListSize rest) + (qListSize Γ + qListSize Δ + 1) + 4
      have hSr : B + 2 * qListSize rest + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by omega
      have hr' := Nat.le_trans hrest (Nat.mul_le_mul_left (rest.length + 1) hSr)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Introduce `qDisj fs` on the LHS from component proofs `f :: Γ ⊢ Δ` (`f ∈ fs`). -/
def fullGDisjLList {Γ Δ : List QForm} (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    (fs : List QForm) → ((f : QForm) → f ∈ fs → FullGProof (f :: Γ) Δ) →
    FullGProof (qDisj fs :: Γ) Δ
  | [], _ => fullGBotL List.mem_cons_self (fun γ h =>
      (List.mem_cons.mp h).elim (· ▸ rfl) (hΓ γ)) hΔ
  | f :: rest, h =>
      fullGOrL f (qDisj rest) (h f List.mem_cons_self)
        (fullGDisjLList hΓ hΔ rest fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- Linear `gDagSize` bound for `fullGDisjLList`. -/
theorem fullGDisjLList_size {Γ Δ : List QForm} (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) (fs : List QForm) (B : Nat)
    (h : (f : QForm) → f ∈ fs → FullGProof (f :: Γ) Δ)
    (hB : ∀ f (hf : f ∈ fs), gDagSize (h f hf) ≤ B) :
    gDagSize (fullGDisjLList hΓ hΔ fs h) ≤
      (fs.length + 1) * (B + 2 * qListSize fs + seqSize Γ Δ + 4) := by
  induction fs with
  | nil => simp [fullGDisjLList, fullGBotL, gDagSize, gDagLinesSize, seqSize, qListSize, qDisj, qSize]; omega
  | cons f rest ih =>
      have hf := hB f List.mem_cons_self
      have hrest := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
        (fun g hg => hB g (List.mem_cons_of_mem _ hg))
      have hlen_le : ∀ xs : List QForm, xs.length ≤ qListSize xs := by
        intro xs; induction xs with
        | nil => simp [qListSize]
        | cons x xs' ihx =>
            have hx := qSize_pos x; simp only [qListSize, List.length_cons]; omega
      have hr := hlen_le rest
      have hor := fullGOrL_size f (qDisj rest) (h f List.mem_cons_self)
        (fullGDisjLList hΓ hΔ rest fun g hg => h g (List.mem_cons_of_mem _ hg))
      dsimp only [fullGDisjLList]
      change gDagSize (fullGOrL f (qDisj rest) _ _) ≤ _
      rw [hor]
      simp only [seqSize, qListSize, qSize, qSize_qDisj, List.length_cons] at hrest ⊢
      set S := B + 2 * (qSize f + qListSize rest) + (qListSize Γ + qListSize Δ + 1) + 4
      have hSr : B + 2 * qListSize rest + (qListSize Γ + qListSize Δ + 1) + 4 ≤ S := by omega
      have hr' := Nat.le_trans hrest (Nat.mul_le_mul_left (rest.length + 1) hSr)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Any member of a formula list has `qSize` bounded by `qListSize`. -/
theorem qSize_le_qListSize_of_mem {f : QForm} : ∀ {fs : List QForm}, f ∈ fs → qSize f ≤ qListSize fs
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h => by
      simp only [qListSize]
      rcases List.mem_cons.mp h with rfl | hx
      · omega
      · have ih := qSize_le_qListSize_of_mem hx
        omega

/-- Project a member `f ∈ fs` from `qConj fs` on the LHS (`[qConj fs] ⊢ [f]`). -/
def fullGConjProjMem : (fs : List QForm) → ∀ {f : QForm}, f ∈ fs →
    (∀ g ∈ fs, lcQ 0 g = true) → FullGProof [qConj fs] [f]
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | x :: rest, f, hmem, hlc =>
      if hfx : f = x then
        let _ := hfx
        have hlc_r : lcQ 0 (qConj rest) = true :=
          lcQ_qConj fun g hg => hlc g (List.mem_cons_of_mem _ hg)
        have hlc_x : lcQ 0 x = true := hlc x List.mem_cons_self
        fullGAndL x (qConj rest)
          (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (qConj rest) x
            (fullGWeakenL (qConj rest) hlc_r (hfx ▸ fullGAx x hlc_x)))
      else
        have hrest : f ∈ rest := (List.mem_cons.mp hmem).resolve_left hfx
        have hlc_x : lcQ 0 x = true := hlc x List.mem_cons_self
        fullGAndL x (qConj rest)
          (fullGWeakenL x hlc_x
            (fullGConjProjMem rest hrest fun g hg => hlc g (List.mem_cons_of_mem _ hg)))

/-- Linear size bound for `fullGConjProjMem`. -/
theorem fullGConjProjMem_size : (fs : List QForm) → ∀ {f : QForm} (hmem : f ∈ fs)
    (hlc : ∀ g ∈ fs, lcQ 0 g = true),
    gDagSize (fullGConjProjMem fs hmem hlc) ≤ 4 * (fs.length + 1) * (qListSize fs + fs.length + 4)
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | x :: rest, f, hmem, hlc => by
      by_cases hfx : f = x
      · have hdef : gDagSize (fullGConjProjMem (x :: rest) hmem hlc) =
            seqSize [qConj (x :: rest)] [f] + seqSize [x, qConj rest] [f] +
              seqSize [qConj rest, x] [f] + seqSize [x] [x] := by
          simp only [fullGConjProjMem, hfx, ↓reduceDIte]
          subst hfx
          have hc := fullGAndL_size f (qConj rest)
            (fullGExchangeL (Γ₁ := []) (Γ₂ := []) (qConj rest) f
              (fullGWeakenL (qConj rest)
                (lcQ_qConj fun g hg => hlc g (List.mem_cons_of_mem _ hg))
                (fullGAx f (hlc f List.mem_cons_self))))
          rw [fullGExchangeL_size, fullGWeakenL_size, fullGAx, fullGAxMem_size] at hc
          refine Eq.trans hc ?_
          simp only [List.nil_append, seqSize, qListSize, qSize, qSize_qConj, List.length_cons]
          omega
        subst hfx
        rw [hdef]
        simp only [seqSize, qListSize, qSize_qConj, List.length_cons]
        have h8 : 8 * (qSize f + qListSize rest + rest.length + 5) ≤
            4 * (rest.length + 1 + 1) * (qSize f + qListSize rest + (rest.length + 1) + 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · have hrest : f ∈ rest := (List.mem_cons.mp hmem).resolve_left hfx
        have ih := fullGConjProjMem_size rest hrest (fun g hg => hlc g (List.mem_cons_of_mem _ hg))
        have hf_le : qSize f ≤ qListSize rest := qSize_le_qListSize_of_mem hrest
        have hdef : gDagSize (fullGConjProjMem (x :: rest) hmem hlc) =
            gDagSize (fullGConjProjMem rest hrest fun g hg => hlc g (List.mem_cons_of_mem _ hg)) +
              seqSize [x, qConj rest] [f] + seqSize [qConj (x :: rest)] [f] := by
          simp only [fullGConjProjMem, hfx, ↓reduceDIte]
          have hc := fullGAndL_size x (qConj rest)
            (fullGWeakenL x (hlc x List.mem_cons_self)
              (fullGConjProjMem rest hrest fun g hg => hlc g (List.mem_cons_of_mem _ hg)))
          rw [fullGWeakenL_size] at hc
          refine Eq.trans hc ?_
          have hq : seqSize [.and x (qConj rest)] [f] = seqSize [qConj (x :: rest)] [f] := rfl
          rw [hq]
        rw [hdef]
        simp only [seqSize, qListSize, qSize_qConj, List.length_cons] at ih ⊢
        set S := qSize x + qListSize rest + (rest.length + 1) + 4
        have hSr : qListSize rest + rest.length + 4 ≤ S := by omega
        have ih' := Nat.le_trans ih (Nat.mul_le_mul_left (4 * (rest.length + 1)) hSr)
        have hstep : (qSize x + (qListSize rest + rest.length + 1) + qSize f + 1) +
            (qSize x + qListSize rest + (rest.length + 1) + qSize f + 1) ≤ 4 * S := by omega
        have hmul : 4 * (rest.length + 1) * S + 4 * S = 4 * (rest.length + 1 + 1) * S := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega

/-- Inject a member `f ∈ fs` into `qDisj fs` on the RHS (`[f] ⊢ [qDisj fs]`). -/
def fullGDisjInjMem : (fs : List QForm) → ∀ {f : QForm}, f ∈ fs →
    (∀ g ∈ fs, lcQ 0 g = true) → FullGProof [f] [qDisj fs]
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | x :: rest, f, hmem, hlc =>
      if hfx : f = x then
        let _ := hfx
        have hlc_r : lcQ 0 (qDisj rest) = true :=
          lcQ_qDisj fun g hg => hlc g (List.mem_cons_of_mem _ hg)
        have hlc_x : lcQ 0 x = true := hlc x List.mem_cons_self
        fullGOrR x (qDisj rest)
          (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (qDisj rest) x
            (fullGWeakenR (qDisj rest) hlc_r (hfx ▸ fullGAx x hlc_x)))
      else
        have hrest : f ∈ rest := (List.mem_cons.mp hmem).resolve_left hfx
        have hlc_x : lcQ 0 x = true := hlc x List.mem_cons_self
        fullGOrR x (qDisj rest)
          (fullGWeakenR x hlc_x
            (fullGDisjInjMem rest hrest fun g hg => hlc g (List.mem_cons_of_mem _ hg)))

/-- Linear size bound for `fullGDisjInjMem`. -/
theorem fullGDisjInjMem_size : (fs : List QForm) → ∀ {f : QForm} (hmem : f ∈ fs)
    (hlc : ∀ g ∈ fs, lcQ 0 g = true),
    gDagSize (fullGDisjInjMem fs hmem hlc) ≤ 4 * (fs.length + 1) * (qListSize fs + fs.length + 4)
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | x :: rest, f, hmem, hlc => by
      by_cases hfx : f = x
      · have hdef : gDagSize (fullGDisjInjMem (x :: rest) hmem hlc) =
            seqSize [f] [qDisj (x :: rest)] + seqSize [f] [x, qDisj rest] +
              seqSize [f] [qDisj rest, x] + seqSize [x] [x] := by
          simp only [fullGDisjInjMem, hfx, ↓reduceDIte]
          subst hfx
          have hc := fullGOrR_size f (qDisj rest)
            (fullGExchangeR (Δ₁ := []) (Δ₂ := []) (qDisj rest) f
              (fullGWeakenR (qDisj rest)
                (lcQ_qDisj fun g hg => hlc g (List.mem_cons_of_mem _ hg))
                (fullGAx f (hlc f List.mem_cons_self))))
          rw [fullGExchangeR_size, fullGWeakenR_size, fullGAx, fullGAxMem_size] at hc
          refine Eq.trans hc ?_
          simp only [List.nil_append, seqSize, qListSize, qSize, qSize_qDisj, List.length_cons]
          omega
        subst hfx
        rw [hdef]
        simp only [seqSize, qListSize, qSize_qDisj, List.length_cons]
        have h8 : 8 * (qSize f + qListSize rest + rest.length + 5) ≤
            4 * (rest.length + 1 + 1) * (qSize f + qListSize rest + (rest.length + 1) + 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · have hrest : f ∈ rest := (List.mem_cons.mp hmem).resolve_left hfx
        have ih := fullGDisjInjMem_size rest hrest (fun g hg => hlc g (List.mem_cons_of_mem _ hg))
        have hf_le : qSize f ≤ qListSize rest := qSize_le_qListSize_of_mem hrest
        have hdef : gDagSize (fullGDisjInjMem (x :: rest) hmem hlc) =
            gDagSize (fullGDisjInjMem rest hrest fun g hg => hlc g (List.mem_cons_of_mem _ hg)) +
              seqSize [f] [x, qDisj rest] + seqSize [f] [qDisj (x :: rest)] := by
          simp only [fullGDisjInjMem, hfx, ↓reduceDIte]
          have hc := fullGOrR_size x (qDisj rest)
            (fullGWeakenR x (hlc x List.mem_cons_self)
              (fullGDisjInjMem rest hrest fun g hg => hlc g (List.mem_cons_of_mem _ hg)))
          rw [fullGWeakenR_size] at hc
          refine Eq.trans hc ?_
          have hq : seqSize [f] [.or x (qDisj rest)] = seqSize [f] [qDisj (x :: rest)] := rfl
          rw [hq]
        rw [hdef]
        simp only [seqSize, qListSize, qSize_qDisj, List.length_cons] at ih ⊢
        set S := qSize x + qListSize rest + (rest.length + 1) + 4
        have hSr : qListSize rest + rest.length + 4 ≤ S := by omega
        have ih' := Nat.le_trans ih (Nat.mul_le_mul_left (4 * (rest.length + 1)) hSr)
        have hstep : (qSize f + (qSize x + (qListSize rest + rest.length + 1)) + 1) +
            (qSize f + (qSize x + qListSize rest + (rest.length + 1) + 1) + 1) ≤ 4 * S := by omega
        have hmul : 4 * (rest.length + 1) * S + 4 * S = 4 * (rest.length + 1 + 1) * S := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega

/-- Double-negation elimination `[.neg (.neg A)] ⊢ [A]` in `FullGProof`. -/
def fullGDNElim (A : QForm) (hA : lcQ 0 A = true) : FullGProof [.neg (.neg A)] [A] :=
  fullGNegL (.neg A) (fullGNegR A (fullGAx A hA))

/-- Size of `fullGDNElim`. -/
theorem fullGDNElim_size (A : QForm) (hA : lcQ 0 A = true) :
    gDagSize (fullGDNElim A hA) = 6 * qSize A + 6 := by
  simp [fullGDNElim, fullGNegL_size, fullGNegR_size, fullGAx, fullGAxMem_size,
    seqSize, qListSize, qSize]
  omega

/-- Double-negation introduction `[A] ⊢ [.neg (.neg A)]` in `FullGProof`. -/
def fullGDNIntro (A : QForm) (hA : lcQ 0 A = true) : FullGProof [A] [.neg (.neg A)] :=
  fullGNegR (.neg A) (fullGNegL A (fullGAx A hA))

/-- Size of `fullGDNIntro`. -/
theorem fullGDNIntro_size (A : QForm) (hA : lcQ 0 A = true) :
    gDagSize (fullGDNIntro A hA) = 6 * qSize A + 6 := by
  simp [fullGDNIntro, fullGNegR_size, fullGNegL_size, fullGAx, fullGAxMem_size,
    seqSize, qListSize, qSize]
  omega
