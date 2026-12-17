/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FeldmannRai21PDSTCore
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Primal-Dual Integrality of `(PDST)` in `ℚ ×ₗ ℤ` (Feldmann & Rai, IPEC 2021, Section 3)

Formalization of Section 3 (Lemmas 6–8 and Theorem 2) of Andreas Emil Feldmann and Ashutosh Rai,
*"On Extended Formulations For Parameterized Steiner Trees"*, IPEC 2021, LIPIcs Vol. 214,
Art. 18, pp. 18:1–18:16 (`doi:10.4230/LIPIcs.IPEC.2021.18`), strictly over `ℚ`, `ℤ`, and `ℕ`:

1. **Lexicographic Perturbation & Bellman–Ford (`Section 1`, `[FR21-E2]`):**
   Edges receive strictly positive weights `wLex e = (w e, 1) ∈ ℚ ×ₗ ℤ`, eliminating zero-weight
   ties while preserving rational edge weights on first-coordinate projection. Exact finite-step
   Bellman–Ford `distStep` / `distLex` / `distW` yields shortest simple walks and exact triangle
   inequalities.
2. **Dreyfus–Wagner Dual DP, Repaired Lemma 6 (`[FR21-E1]`), and Tight-Path Lemma 7 (`Section 2`):**
   Well-founded DP `zLex` over nonempty terminal subsets `T' ⊆ T`, repaired dual assignment
   `zLexFull` setting `z_t^{T'} = -z_v^{T'}` for `T' ≠ {t}` and `(t, v) ∈ E` (`[FR21-E1]`),
   first-coordinate projection `zDual` proving `lemma6_dual_feasible`, and exact path tightness
   (`lemma7_tight_singleton`, `lemma7_tight_composite`).
3. **Incoming-Edge Decomposition & Pigeonhole `u ≠ v` (`Section 3`, `[FR21-E2]`):**
   Every optimal `zLex` entry at a non-terminal vertex decomposes into pairwise-disjoint terminal
   blocks arriving along pairwise-distinct incoming edges (`decomp_length_le_inDeg`). Combining
   `inDeg r = 1` at the root and `inDeg v ≤ 2` at Steiner vertices with `outDeg v ≥ 1` forces
   `u ≠ v` at every call of `primSol` under all nonnegative weights `w : E → ℚ ≥ 0`.
4. **Repaired `primSol` (Lemma 8) and Theorem 2 (`Section 4`, `[FR21-E2, E8]`):**
   Disjoint subset-indexed primal reconstruction `primVars` / `primSol` yields a `{0, 1}`-binary
   optimal `(PDST)` solution satisfying exact complementary slackness with `zDual`, proving
   `theorem2_pdst_integrality`, `theorem2_general_dst_integrality` (via Appendix A Lemma 13), and
   `theorem2_undirected_steiner_integrality`.

All statements and proofs are exact over `ℚ`, `ℤ`, and `ℕ` with standard Lean axioms only.
-/

set_option autoImplicit false

open scoped BigOperators
open PNP.FeldmannRai21PDSTCore

namespace PNP.FeldmannRai21PrimalDualIntegralityTheorem

/-! ## Section 1: Lexicographic Weight Algebra `ℚ ×ₗ ℤ` and Bellman–Ford Shortest Paths -/

section LexWeightAndShortestPaths

/-- Lexicographically perturbed edge weight domain `ℚ ×ₗ ℤ`. -/
abbrev LexW : Type := ℚ ×ₗ ℤ

/-- Zero element `(0, 0)` of `LexW`. -/
def lexZero : LexW := toLex ((0 : ℚ), (0 : ℤ))

/-- Coordinatewise addition on `LexW`. -/
def lexAdd (a b : LexW) : LexW :=
  toLex ((ofLex a).1 + (ofLex b).1, (ofLex a).2 + (ofLex b).2)

/-- Coordinatewise negation on `LexW`. -/
def lexNeg (a : LexW) : LexW :=
  toLex (-(ofLex a).1, -(ofLex a).2)

/-- First-coordinate rational projection `π₁ : ℚ ×ₗ ℤ → ℚ`. -/
def lexFst (a : LexW) : ℚ := (ofLex a).1

/-- Sum of a list of `LexW` weights. -/
def lexListSum : List LexW → LexW
  | [] => lexZero
  | a :: l => lexAdd a (lexListSum l)

/-- Extensionality for `LexW`. -/
theorem lexW_ext {a b : LexW} (h1 : (ofLex a).1 = (ofLex b).1) (h2 : (ofLex a).2 = (ofLex b).2) :
    a = b :=
  ofLex.injective (Prod.ext h1 h2)

/-- Commutativity of `lexAdd`. -/
theorem lexAdd_comm (a b : LexW) : lexAdd a b = lexAdd b a :=
  lexW_ext (add_comm _ _) (add_comm _ _)

/-- Associativity of `lexAdd`. -/
theorem lexAdd_assoc (a b c : LexW) : lexAdd (lexAdd a b) c = lexAdd a (lexAdd b c) :=
  lexW_ext (add_assoc _ _ _) (add_assoc _ _ _)

/-- Right identity `lexAdd a lexZero = a`. -/
theorem lexAdd_zero (a : LexW) : lexAdd a lexZero = a :=
  lexW_ext (add_zero _) (add_zero _)

/-- Left identity `lexAdd lexZero a = a`. -/
theorem zero_lexAdd (a : LexW) : lexAdd lexZero a = a :=
  lexW_ext (zero_add _) (zero_add _)

/-- Additive inverse cancellation `lexAdd (lexNeg a) a = lexZero`. -/
theorem lexNeg_lexAdd (a : LexW) : lexAdd (lexNeg a) a = lexZero :=
  lexW_ext (neg_add_cancel _) (neg_add_cancel _)

/-- First coordinate of `lexZero` is `0`. -/
theorem lexFst_zero : lexFst lexZero = 0 := rfl

/-- First coordinate distributes over `lexAdd`. -/
theorem lexFst_add (a b : LexW) : lexFst (lexAdd a b) = lexFst a + lexFst b := rfl

/-- First coordinate commutes with `lexNeg`. -/
theorem lexFst_neg (a : LexW) : lexFst (lexNeg a) = -lexFst a := rfl

/-- First coordinate is monotone with respect to `≤` on `LexW`. -/
theorem lexFst_mono {a b : LexW} (h : a ≤ b) : lexFst a ≤ lexFst b :=
  Prod.Lex.monotone_fst a b h

/-- Monotonicity of `lexAdd` in both arguments. -/
theorem lexAdd_le_lexAdd {a₁ a₂ b₁ b₂ : LexW} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    lexAdd a₁ b₁ ≤ lexAdd a₂ b₂ := by
  rw [Prod.Lex.le_iff] at ha hb ⊢
  simp only [lexAdd, ofLex_toLex]
  rcases ha with ha1 | ⟨ha1, ha2⟩ <;> rcases hb with hb1 | ⟨hb1, hb2⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by omega⟩

/-- Strict-left monotonicity of `lexAdd`. -/
theorem lexAdd_lt_lexAdd_of_lt_of_le {a₁ a₂ b₁ b₂ : LexW} (ha : a₁ < a₂) (hb : b₁ ≤ b₂) :
    lexAdd a₁ b₁ < lexAdd a₂ b₂ := by
  rw [Prod.Lex.lt_iff] at ha ⊢; rw [Prod.Lex.le_iff] at hb
  simp only [lexAdd, ofLex_toLex]
  rcases ha with ha1 | ⟨ha1, ha2⟩ <;> rcases hb with hb1 | ⟨hb1, hb2⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by omega⟩

/-- Strict-right monotonicity of `lexAdd`. -/
theorem lexAdd_lt_lexAdd_of_le_of_lt {a₁ a₂ b₁ b₂ : LexW} (ha : a₁ ≤ a₂) (hb : b₁ < b₂) :
    lexAdd a₁ b₁ < lexAdd a₂ b₂ := by
  rw [lexAdd_comm a₁ b₁, lexAdd_comm a₂ b₂]
  exact lexAdd_lt_lexAdd_of_lt_of_le hb ha

/-- Left cancellation of `≤` under `lexAdd`. -/
theorem le_of_lexAdd_le_lexAdd_left {a b c : LexW} (h : lexAdd a b ≤ lexAdd a c) : b ≤ c := by
  have := lexAdd_le_lexAdd (le_refl (lexNeg a)) h
  rwa [← lexAdd_assoc, ← lexAdd_assoc, lexNeg_lexAdd, zero_lexAdd, zero_lexAdd] at this

/-- Right cancellation of `≤` under `lexAdd`. -/
theorem le_of_lexAdd_le_lexAdd_right {a b c : LexW} (h : lexAdd a c ≤ lexAdd b c) : a ≤ b := by
  rw [lexAdd_comm a c, lexAdd_comm b c] at h
  exact le_of_lexAdd_le_lexAdd_left h

/-- Adding a strictly positive weight strictly increases a `LexW` value. -/
theorem lt_lexAdd_of_pos_right (a : LexW) {b : LexW} (hb : lexZero < b) : a < lexAdd a b := by
  simpa only [lexAdd_zero] using lexAdd_lt_lexAdd_of_le_of_lt (le_refl a) hb

/-- `lexListSum` distributes over list append. -/
theorem lexListSum_append (l₁ l₂ : List LexW) :
    lexListSum (l₁ ++ l₂) = lexAdd (lexListSum l₁) (lexListSum l₂) := by
  induction l₁ with
  | nil => simp [lexListSum, zero_lexAdd]
  | cons a t ih => simp [lexListSum, ih, lexAdd_assoc]

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Strictly positive lexicographic edge weight `wLex I e = (I.w e, 1)` (`[FR21-E2]`). -/
def wLex (I : ReducedDSTInstance V) (e : V × V) : LexW := toLex (I.w e, (1 : ℤ))

/-- Every edge has strictly positive weight in `ℚ ×ₗ ℤ`. -/
theorem wLex_pos (I : ReducedDSTInstance V) (e : V × V) : lexZero < wLex I e := by
  rw [Prod.Lex.lt_iff]
  simp only [lexZero, wLex, ofLex_toLex]
  rcases lt_or_eq_of_le (I.w_nonneg e) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by omega⟩

/-- First-coordinate projection of `wLex I e` recovers `I.w e`. -/
theorem lexFst_wLex (I : ReducedDSTInstance V) (e : V × V) : lexFst (wLex I e) = I.w e := rfl

/-- Total lexicographic weight of a walk `p`. -/
def walkWeightLex (I : ReducedDSTInstance V) : List (V × V) → LexW
  | [] => lexZero
  | e :: p => lexAdd (wLex I e) (walkWeightLex I p)

/-- `walkWeightLex` distributes over walk concatenation. -/
theorem walkWeightLex_append (I : ReducedDSTInstance V) (p q : List (V × V)) :
    walkWeightLex I (p ++ q) = lexAdd (walkWeightLex I p) (walkWeightLex I q) := by
  induction p with
  | nil => simp [walkWeightLex, zero_lexAdd]
  | cons e r ih => simp [walkWeightLex, ih, lexAdd_assoc]

/-- Every walk has nonnegative lexicographic weight. -/
theorem walkWeightLex_nonneg (I : ReducedDSTInstance V) (p : List (V × V)) :
    lexZero ≤ walkWeightLex I p := by
  induction p with
  | nil => exact le_refl _
  | cons e r ih =>
    simpa only [walkWeightLex, zero_lexAdd] using
      lexAdd_le_lexAdd (wLex_pos I e).le ih

/-- Every nonempty walk has strictly positive lexicographic weight. -/
theorem walkWeightLex_pos_of_ne_nil (I : ReducedDSTInstance V) {p : List (V × V)} (hp : p ≠ []) :
    lexZero < walkWeightLex I p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons e r =>
    simpa only [walkWeightLex, zero_lexAdd] using
      lexAdd_lt_lexAdd_of_lt_of_le (wLex_pos I e) (walkWeightLex_nonneg I r)

/-- Shortcutting repeated vertices in any walk produces a simple walk of no greater `LexW` weight
and strictly fewer than `|V|` edges. -/
theorem exists_simple_le_weightLex (I : ReducedDSTInstance V) {u v : V} {p : List (V × V)}
    (hp : IsWalk I.G.edges u v p) :
    ∃ q : List (V × V), IsWalk I.G.edges u v q ∧ (walkVertices u q).Nodup ∧
      q.length < Fintype.card V ∧ walkWeightLex I q ≤ walkWeightLex I p := by
  suffices h : ∀ n (u v : V) (p : List (V × V)), p.length ≤ n → IsWalk I.G.edges u v p →
      ∃ q : List (V × V), IsWalk I.G.edges u v q ∧ (walkVertices u q).Nodup ∧
        walkWeightLex I q ≤ walkWeightLex I p by
    obtain ⟨q, hq, hnd, hle⟩ := h p.length u v p le_rfl hp
    exact ⟨q, hq, hnd, walkVertices_nodup_length_lt hnd, hle⟩
  intro n
  induction n with
  | zero =>
    intro u v p hlen hp
    cases p with
    | nil => cases hp; exact ⟨[], IsWalk.nil u, by simp [walkVertices], le_rfl⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro u v p hlen hp
    cases hp with
    | nil _ => exact ⟨[], IsWalk.nil u, by simp [walkVertices], le_rfl⟩
    | @cons u a v r he hr =>
      by_cases hu : u ∈ walkVertices a r
      · obtain ⟨p₁, p₂, heq, _, hp₂⟩ := hr.split_at_vertex hu
        have hp₂_len : p₂.length ≤ n := by
          have : p₂.length ≤ r.length := by rw [heq, List.length_append]; omega
          simp at hlen; omega
        obtain ⟨q, hq, hnd, hle⟩ := ih u v p₂ hp₂_len hp₂
        refine ⟨q, hq, hnd, hle.trans ?_⟩
        rw [walkWeightLex, heq, walkWeightLex_append]
        have hpos : lexZero ≤ lexAdd (wLex I (u, a)) (walkWeightLex I p₁) := by
          simpa only [zero_lexAdd] using
            lexAdd_le_lexAdd (wLex_pos I (u, a)).le (walkWeightLex_nonneg I p₁)
        rw [← lexAdd_assoc]
        simpa only [zero_lexAdd] using lexAdd_le_lexAdd hpos (le_refl _)
      · have hr_len : r.length ≤ n := by simp at hlen; omega
        obtain ⟨q, hq, hnd, hle⟩ := ih a v r hr_len hr
        by_cases huq : u ∈ walkVertices a q
        · obtain ⟨q₁, q₂, heq, hq₁, hq₂⟩ := hq.split_at_vertex huq
          have hnd₂ : (walkVertices u q₂).Nodup :=
            (List.nodup_append.mp (by rwa [heq, walkVertices_append hq₁] at hnd)).2.1
          refine ⟨q₂, hq₂, hnd₂, ?_⟩
          have hle1 : walkWeightLex I q₂ ≤ walkWeightLex I q := by
            rw [heq, walkWeightLex_append]
            simpa only [zero_lexAdd] using lexAdd_le_lexAdd (walkWeightLex_nonneg I q₁) (le_refl _)
          have hle2 : walkWeightLex I r ≤ walkWeightLex I ((u, a) :: r) := by
            simpa only [walkWeightLex, zero_lexAdd] using
              lexAdd_le_lexAdd (wLex_pos I (u, a)).le (le_refl _)
          exact (hle1.trans hle).trans hle2
        · exact ⟨(u, a) :: q, IsWalk.cons he hq,
            by simp only [walkVertices, List.nodup_cons]; exact ⟨huq, hnd⟩,
            lexAdd_le_lexAdd (le_refl _) hle⟩

/-- One-step Bellman–Ford candidate distances from `u` to `v` in `LexW`. -/
def distCands (I : ReducedDSTInstance V) (prev : V → V → Option LexW) (u v : V) : Finset LexW :=
  (match prev u v with | none => ∅ | some d => {d}) ∪
  (I.G.inEdges v).biUnion fun e =>
    match prev u e.1 with
    | none => ∅
    | some d => {lexAdd d (wLex I e)}

/-- Membership characterization for `distCands`. -/
theorem mem_distCands {I : ReducedDSTInstance V} {prev : V → V → Option LexW} {u v : V}
    {d : LexW} :
    d ∈ distCands I prev u v ↔
      prev u v = some d ∨
        ∃ e ∈ I.G.inEdges v, ∃ d₀, prev u e.1 = some d₀ ∧ d = lexAdd d₀ (wLex I e) := by
  unfold distCands
  rw [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨e, he, hd⟩)
    · cases hp : prev u v with
      | none => simp [hp] at h
      | some d' => simp only [hp, Finset.mem_singleton] at h; exact Or.inl (by rw [h])
    · cases hp : prev u e.1 with
      | none => simp [hp] at hd
      | some d₀ =>
        simp only [hp, Finset.mem_singleton] at hd
        exact Or.inr ⟨e, he, d₀, hp, hd⟩
  · rintro (h | ⟨e, he, d₀, hp, rfl⟩)
    · left; simp [h]
    · right; exact ⟨e, he, by simp [hp]⟩

/-- Finite-step Bellman–Ford DP `distStep I k u v` computing minimum `LexW` weight over `u ↝ v`
walks of length at most `k`. -/
def distStep (I : ReducedDSTInstance V) : ℕ → V → V → Option LexW
  | 0, u, v => if u = v then some lexZero else none
  | k + 1, u, v =>
    let S := distCands I (distStep I k) u v
    if h : S.Nonempty then some (S.min' h) else none

/-- Every `distStep I k u v = some d` is realized by an explicit walk of length at most `k`. -/
theorem distStep_eq_some_exists_walk (I : ReducedDSTInstance V) :
    ∀ k u v d, distStep I k u v = some d →
      ∃ p : List (V × V), IsWalk I.G.edges u v p ∧ p.length ≤ k ∧ walkWeightLex I p = d := by
  intro k
  induction k with
  | zero =>
    intro u v d hd
    unfold distStep at hd
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte, Option.some.injEq] at hd
      subst huv; exact ⟨[], IsWalk.nil u, le_rfl, hd⟩
    · simp [huv] at hd
  | succ k ih =>
    intro u v d hd
    unfold distStep at hd
    dsimp only at hd
    by_cases hne : (distCands I (distStep I k) u v).Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at hd
      have hmem : d ∈ distCands I (distStep I k) u v := hd ▸ Finset.min'_mem _ hne
      rcases mem_distCands.mp hmem with hprev | ⟨e, he, d₀, hprev, rfl⟩
      · obtain ⟨p, hp, hlen, hw⟩ := ih u v d hprev
        exact ⟨p, hp, Nat.le_succ_of_le hlen, hw⟩
      · obtain ⟨p, hp, hlen, hw⟩ := ih u e.1 d₀ hprev
        have heE : (e.1, v) ∈ I.G.edges := by
          have := mem_inEdgesOf.mp he; rcases e with ⟨a, b⟩; dsimp only at this ⊢; rw [← this.2]; exact this.1
        have he_eq : e = (e.1, v) := Prod.ext rfl (mem_inEdgesOf.mp he).2
        refine ⟨p ++ [(e.1, v)], hp.append (IsWalk.cons heE (IsWalk.nil v)), ?_, ?_⟩
        · simp; omega
        · rw [walkWeightLex_append, hw, walkWeightLex, walkWeightLex, lexAdd_zero, he_eq]
    · simp [hne] at hd

/-- Every walk of length at most `k` yields `distStep I k u v = some d` with `d ≤ walkWeightLex`. -/
theorem distStep_le_of_walk (I : ReducedDSTInstance V) :
    ∀ k u v p, IsWalk I.G.edges u v p → p.length ≤ k →
      ∃ d : LexW, distStep I k u v = some d ∧ d ≤ walkWeightLex I p := by
  intro k
  induction k with
  | zero =>
    intro u v p hp hlen
    cases p with
    | nil => cases hp; exact ⟨lexZero, by simp [distStep], le_refl _⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro u v p hp hlen
    by_cases hp_nil : p = []
    · subst hp_nil; cases hp
      obtain ⟨d₀, hd₀, hle₀⟩ := ih u u [] (IsWalk.nil u) (Nat.zero_le k)
      have hmem : d₀ ∈ distCands I (distStep I k) u u := mem_distCands.mpr (Or.inl hd₀)
      have hne : (distCands I (distStep I k) u u).Nonempty := ⟨d₀, hmem⟩
      refine ⟨(distCands I (distStep I k) u u).min' hne, ?_,
        (Finset.min'_le _ d₀ hmem).trans hle₀⟩
      simp [distStep, hne]
    · obtain ⟨a, q, hq, he, hp_eq⟩ := hp.exists_last_edge hp_nil
      have hq_len : q.length ≤ k := by rw [hp_eq, List.length_append] at hlen; simp at hlen; omega
      obtain ⟨d₀, hd₀, hle₀⟩ := ih u a q hq hq_len
      have hmem : lexAdd d₀ (wLex I (a, v)) ∈ distCands I (distStep I k) u v :=
        mem_distCands.mpr (Or.inr ⟨(a, v), mem_inEdgesOf.mpr ⟨he, rfl⟩, d₀, hd₀, rfl⟩)
      have hne : (distCands I (distStep I k) u v).Nonempty := ⟨_, hmem⟩
      refine ⟨(distCands I (distStep I k) u v).min' hne, by simp [distStep, hne], ?_⟩
      have h1 := Finset.min'_le _ _ hmem
      have h2 : lexAdd d₀ (wLex I (a, v)) ≤ walkWeightLex I p := by
        rw [hp_eq, walkWeightLex_append, walkWeightLex, walkWeightLex, lexAdd_zero]
        exact lexAdd_le_lexAdd hle₀ (le_refl _)
      exact h1.trans h2

/-- Global exact Bellman–Ford shortest-path distance in `ℚ ×ₗ ℤ`. -/
def distLex (I : ReducedDSTInstance V) (u v : V) : Option LexW :=
  distStep I (Fintype.card V) u v

/-- Totalized shortest-path distance in `ℚ ×ₗ ℤ` (equals `lexZero` when unreachable). -/
def distW (I : ReducedDSTInstance V) (u v : V) : LexW :=
  (distLex I u v).getD lexZero

/-- Reachability gives `distLex I u v = some (distW I u v)` and `distW I u v ≤ walkWeightLex`
for every `u ↝ v` walk. -/
theorem distLex_eq_some_and_le (I : ReducedDSTInstance V) {u v : V} {p : List (V × V)}
    (hp : IsWalk I.G.edges u v p) :
    distLex I u v = some (distW I u v) ∧ distW I u v ≤ walkWeightLex I p := by
  obtain ⟨q, hq, _, hq_lt, hq_le⟩ := exists_simple_le_weightLex I hp
  obtain ⟨d, hd, hd_le⟩ := distStep_le_of_walk I (Fintype.card V) u v q hq hq_lt.le
  have hdw : distW I u v = d := by simp [distW, distLex, hd]
  exact ⟨hdw ▸ hd, hdw.symm ▸ hd_le.trans hq_le⟩

/-- `distW I u v` is realized by a vertex-simple shortest walk whenever `Reachable I.G.edges u v`. -/
theorem exists_shortest_simple_walk (I : ReducedDSTInstance V) {u v : V}
    (hreach : Reachable I.G.edges u v) :
    ∃ p : List (V × V), IsWalk I.G.edges u v p ∧ (walkVertices u p).Nodup ∧
      walkWeightLex I p = distW I u v := by
  obtain ⟨p₀, hp₀⟩ := hreach
  have hsome := (distLex_eq_some_and_le I hp₀).1
  obtain ⟨p₁, hp₁, _, hw₁⟩ := distStep_eq_some_exists_walk I (Fintype.card V) u v (distW I u v) hsome
  obtain ⟨q, hq, hnd, _, hq_le⟩ := exists_simple_le_weightLex I hp₁
  have hle2 := (distLex_eq_some_and_le I hq).2
  exact ⟨q, hq, hnd, le_antisymm (hq_le.trans (le_of_eq hw₁)) hle2⟩

/-- `distW I v v = lexZero`. -/
theorem distW_self (I : ReducedDSTInstance V) (v : V) : distW I v v = lexZero := by
  have hle := (distLex_eq_some_and_le I (IsWalk.nil v)).2
  obtain ⟨p, _, _, hw⟩ := exists_shortest_simple_walk I (Reachable.refl v)
  exact le_antisymm hle (hw ▸ walkWeightLex_nonneg I p)

/-- Triangle inequality for `distW` along reachable pairs. -/
theorem distW_triangle (I : ReducedDSTInstance V) {u v w : V}
    (huv : Reachable I.G.edges u v) (hvw : Reachable I.G.edges v w) :
    distW I u w ≤ lexAdd (distW I u v) (distW I v w) := by
  obtain ⟨p, hp, _, hwp⟩ := exists_shortest_simple_walk I huv
  obtain ⟨q, hq, _, hwq⟩ := exists_shortest_simple_walk I hvw
  have h := (distLex_eq_some_and_le I (hp.append hq)).2
  rwa [walkWeightLex_append, hwp, hwq] at h

/-- Single-edge upper bound `distW I u v ≤ wLex I (u, v)`. -/
theorem distW_le_edge (I : ReducedDSTInstance V) {u v : V} (he : (u, v) ∈ I.G.edges) :
    distW I u v ≤ wLex I (u, v) := by
  have h := (distLex_eq_some_and_le I (IsWalk.cons he (IsWalk.nil v))).2
  simpa [walkWeightLex, lexAdd_zero] using h

/-- For a terminal `t ∈ I.T` with outgoing edge `(t, v) ∈ I.G.edges`, `distW I t v = wLex I (t, v)`
because `(t, v)` is the unique outgoing edge of `t`. -/
theorem distW_term_out (I : ReducedDSTInstance V) {t v : V} (ht : t ∈ I.T)
    (he : (t, v) ∈ I.G.edges) : distW I t v = wLex I (t, v) := by
  apply le_antisymm (distW_le_edge I he)
  obtain ⟨p, hp, _, hw⟩ := exists_shortest_simple_walk I (Reachable.edge he)
  cases hp with
  | nil => exact absurd rfl (I.G.loopless (t, t) he)
  | @cons _ b _ r he1 hr =>
    obtain ⟨w₀, hw₀, huniq⟩ := I.exists_unique_term_out ht
    have hv : v = w₀ := huniq v he
    have hb : b = w₀ := huniq b he1
    rw [← hw, walkWeightLex, hb, ← hv]
    simpa only [lexAdd_zero] using lexAdd_le_lexAdd (le_refl _) (walkWeightLex_nonneg I r)

/-- Any subpath of a `distW`-shortest walk is itself `distW`-shortest. -/
theorem shortest_walk_split (I : ReducedDSTInstance V) {u x v : V} {p₁ p₂ : List (V × V)}
    (hp₁ : IsWalk I.G.edges u x p₁) (hp₂ : IsWalk I.G.edges x v p₂)
    (hopt : walkWeightLex I (p₁ ++ p₂) = distW I u v) :
    walkWeightLex I p₁ = distW I u x ∧ walkWeightLex I p₂ = distW I x v := by
  have h1 := (distLex_eq_some_and_le I hp₁).2
  have h2 := (distLex_eq_some_and_le I hp₂).2
  have htri := distW_triangle I ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
  rw [walkWeightLex_append] at hopt
  have heq : lexAdd (distW I u x) (distW I x v) =
      lexAdd (walkWeightLex I p₁) (walkWeightLex I p₂) :=
    le_antisymm (lexAdd_le_lexAdd h1 h2) (hopt ▸ htri)
  constructor
  · apply le_antisymm _ h1
    by_contra hlt
    have hgt : distW I u x < walkWeightLex I p₁ := lt_of_not_ge hlt
    exact (lexAdd_lt_lexAdd_of_lt_of_le hgt h2).ne heq
  · apply le_antisymm _ h2
    by_contra hlt
    have hgt : distW I x v < walkWeightLex I p₂ := lt_of_not_ge hlt
    exact (lexAdd_lt_lexAdd_of_le_of_lt h1 hgt).ne heq

end LexWeightAndShortestPaths

/-! ## Section 2: Dreyfus–Wagner DP `zLex`, Repaired Lemma 6 (`[FR21-E1]`), and Lemma 7 -/

section DreyfusWagnerAndLemma6

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Candidate minimizer set `(u, T₁)` for `zLex I T' v` when `2 ≤ T'.card`. -/
def candSet (I : ReducedDSTInstance V) (T' : Finset V) (v : V) :
    Finset (V × Finset V) :=
  ((reachVerts I.toDSTInstance T').filter fun u => Reachable I.G.edges u v) ×ˢ
  (T'.powerset.filter fun T₁ => T₁.Nonempty ∧ T₁ ≠ T')

/-- `candSet I T' v` is nonempty whenever `2 ≤ T'.card` and `v ∈ reachVerts I T'`. -/
theorem candSet_nonempty (I : ReducedDSTInstance V) {T' : Finset V} {v : V}
    (h2 : 2 ≤ T'.card) (hv : v ∈ reachVerts I.toDSTInstance T') :
    (candSet I T' v).Nonempty := by
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T'.card)
  refine ⟨(v, {t}), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv, Reachable.refl v⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ht),
      Finset.singleton_nonempty t, fun heq => by rw [← heq, Finset.card_singleton] at h2; omega⟩⟩⟩

private theorem candSet_card_lt (I : ReducedDSTInstance V) {T' : Finset V} {v : V}
    {p : V × Finset V} (hp : p ∈ candSet I T' v) :
    p.2.card < T'.card ∧ (T' \ p.2).card < T'.card := by
  have hmem := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
  have hsub : p.2 ⊆ T' := Finset.mem_powerset.mp hmem.1
  exact ⟨Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hmem.2.2⟩),
    Finset.card_lt_card (Finset.sdiff_ssubset hsub hmem.2.1)⟩

/-- Well-founded Dreyfus–Wagner DP `zLex I T' v` in `ℚ ×ₗ ℤ` (Eqs. (10)–(11) of Feldmann & Rai,
upgraded to `ℚ ×ₗ ℤ` per `[FR21-E2]`). -/
noncomputable def zLex (I : ReducedDSTInstance V) (T' : Finset V) (v : V) : LexW :=
  if hdom : T'.Nonempty ∧ T' ⊆ I.T ∧ v ∈ reachVerts I.toDSTInstance T' then
    if T'.card = 1 then
      distW I (Classical.choose hdom.1) v
    else
      let S : Finset LexW := (candSet I T' v).attach.image fun (p : {q // q ∈ candSet I T' v}) =>
        have _hlt1 : p.1.2.card < T'.card := (candSet_card_lt I p.2).1
        have _hlt2 : (T' \ p.1.2).card < T'.card := (candSet_card_lt I p.2).2
        lexAdd (lexAdd (zLex I p.1.2 p.1.1) (zLex I (T' \ p.1.2) p.1.1)) (distW I p.1.1 v)
      if hne : S.Nonempty then S.min' hne else lexZero
  else lexZero
termination_by T'.card

/-- Singleton evaluation of `zLex`: for `t ∈ I.T` and `v ∈ reachVerts I {t}`,
`zLex I {t} v = distW I t v`. -/
theorem zLex_singleton (I : ReducedDSTInstance V) {t v : V} (ht : t ∈ I.T)
    (hv : v ∈ reachVerts I.toDSTInstance {t}) : zLex I {t} v = distW I t v := by
  rw [zLex]
  have hdom : ({t} : Finset V).Nonempty ∧ {t} ⊆ I.T ∧ v ∈ reachVerts I.toDSTInstance {t} :=
    ⟨Finset.singleton_nonempty t, Finset.singleton_subset_iff.mpr ht, hv⟩
  have h1 : ({t} : Finset V).card = 1 := Finset.card_singleton t
  split_ifs
  have hch : Classical.choose hdom.1 = t :=
    Finset.mem_singleton.mp (Classical.choose_spec hdom.1)
  rw [hch]

/-- Every candidate `(u, T₁) ∈ candSet I T' v` upper-bounds `zLex I T' v` when `2 ≤ T'.card`. -/
theorem zLex_le_cand (I : ReducedDSTInstance V) {T' T₁ : Finset V} {u v : V}
    (hT : T' ⊆ I.T) (h2 : 2 ≤ T'.card) (hv : v ∈ reachVerts I.toDSTInstance T')
    (hu : u ∈ reachVerts I.toDSTInstance T') (huv : Reachable I.G.edges u v)
    (hsub : T₁ ⊆ T') (hne : T₁.Nonempty) (hneq : T₁ ≠ T') :
    zLex I T' v ≤ lexAdd (lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u)) (distW I u v) := by
  have hdom : T'.Nonempty ∧ T' ⊆ I.T ∧ v ∈ reachVerts I.toDSTInstance T' :=
    ⟨Finset.card_pos.mp (by omega), hT, hv⟩
  have h1 : T'.card ≠ 1 := by omega
  have hp : (u, T₁) ∈ candSet I T' v :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, huv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hne, hneq⟩⟩
  conv_lhs => rw [zLex]
  set S : Finset LexW := (candSet I T' v).attach.image fun p =>
    lexAdd (lexAdd (zLex I p.1.2 p.1.1) (zLex I (T' \ p.1.2) p.1.1)) (distW I p.1.1 v)
  have hmemS : lexAdd (lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u)) (distW I u v) ∈ S :=
    Finset.mem_image.mpr ⟨⟨(u, T₁), hp⟩, Finset.mem_attach _ _, rfl⟩
  have hSne : S.Nonempty := ⟨_, hmemS⟩
  split_ifs
  dsimp only
  split_ifs
  exact Finset.min'_le S _ hmemS

/-- Whenever `2 ≤ T'.card`, `zLex I T' v` is attained by an explicit minimizer `(u, T₁)`. -/
theorem exists_zLex_minimizer (I : ReducedDSTInstance V) {T' : Finset V} {v : V}
    (hT : T' ⊆ I.T) (h2 : 2 ≤ T'.card) (hv : v ∈ reachVerts I.toDSTInstance T') :
    ∃ u ∈ reachVerts I.toDSTInstance T', ∃ T₁ ⊆ T', T₁.Nonempty ∧ T₁ ≠ T' ∧
      Reachable I.G.edges u v ∧
      zLex I T' v = lexAdd (lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u)) (distW I u v) := by
  have hdom : T'.Nonempty ∧ T' ⊆ I.T ∧ v ∈ reachVerts I.toDSTInstance T' :=
    ⟨Finset.card_pos.mp (by omega), hT, hv⟩
  have h1 : T'.card ≠ 1 := by omega
  have hcne := candSet_nonempty I h2 hv
  obtain ⟨c0, hc0⟩ := hcne
  set S : Finset LexW := (candSet I T' v).attach.image fun p =>
    lexAdd (lexAdd (zLex I p.1.2 p.1.1) (zLex I (T' \ p.1.2) p.1.1)) (distW I p.1.1 v)
  have hSne : S.Nonempty := ⟨_, Finset.mem_image.mpr ⟨⟨c0, hc0⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hz_eq : zLex I T' v = S.min' hSne := by
    rw [zLex]
    split_ifs
    dsimp only [S] at hSne ⊢
    split_ifs
    rfl
  obtain ⟨⟨⟨u, T₁⟩, hmem⟩, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
  rcases Finset.mem_product.mp hmem with ⟨hu_f, hT₁_f⟩
  rcases Finset.mem_filter.mp hu_f with ⟨huR, huv⟩
  rcases Finset.mem_filter.mp hT₁_f with ⟨hpow, hne1, hneq1⟩
  exact ⟨u, huR, T₁, Finset.mem_powerset.mp hpow, hne1, hneq1, huv, hz_eq.trans heq.symm⟩

/-- Triangle inequality for `zLex` along any reachable pair `u ↝ v`. -/
theorem zLex_triangle (I : ReducedDSTInstance V) {T' : Finset V} {u v : V}
    (hT : T' ⊆ I.T) (hTne : T'.Nonempty) (hu : u ∈ reachVerts I.toDSTInstance T')
    (huv : Reachable I.G.edges u v) :
    zLex I T' v ≤ lexAdd (zLex I T' u) (distW I u v) := by
  have hv : v ∈ reachVerts I.toDSTInstance T' :=
    (mem_reachVerts I.toDSTInstance).mpr fun t ht =>
      ((mem_reachVerts I.toDSTInstance).mp hu t ht).trans huv
  by_cases h1 : T'.card = 1
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
    have ht : t ∈ I.T := hT (Finset.mem_singleton_self t)
    rw [zLex_singleton I ht hv, zLex_singleton I ht hu]
    exact distW_triangle I
      ((mem_reachVerts I.toDSTInstance).mp hu t (Finset.mem_singleton_self t)) huv
  · have h2 : 2 ≤ T'.card := by have := Finset.card_pos.mpr hTne; omega
    obtain ⟨q, hqR, T₁, hT₁, hne1, hneq1, hqu, heq⟩ := exists_zLex_minimizer I hT h2 hu
    have hle := zLex_le_cand I hT h2 hv hqR (hqu.trans huv) hT₁ hne1 hneq1
    rw [heq, lexAdd_assoc]
    exact hle.trans (lexAdd_le_lexAdd (le_refl _) (distW_triangle I hqu huv))

/-- Single-edge triangle inequality for `zLex`. -/
theorem zLex_edge_le (I : ReducedDSTInstance V) {T' : Finset V} {u v : V}
    (hT : T' ⊆ I.T) (hTne : T'.Nonempty) (hu : u ∈ reachVerts I.toDSTInstance T')
    (he : (u, v) ∈ I.G.edges) :
    zLex I T' v ≤ lexAdd (zLex I T' u) (wLex I (u, v)) :=
  (zLex_triangle I hT hTne hu (Reachable.edge he)).trans
    (lexAdd_le_lexAdd (le_refl _) (distW_le_edge I he))

/-- Disjoint union split inequality for `zLex` along an edge `(u, v)`. -/
theorem zLex_union_edge_le (I : ReducedDSTInstance V) {T₁ T₂ : Finset V} {u v : V}
    (hT₁ : T₁ ⊆ I.T) (hT₂ : T₂ ⊆ I.T) (hd : Disjoint T₁ T₂)
    (hne₁ : T₁.Nonempty) (hne₂ : T₂.Nonempty)
    (hu : u ∈ reachVerts I.toDSTInstance (T₁ ∪ T₂)) (he : (u, v) ∈ I.G.edges) :
    zLex I (T₁ ∪ T₂) v ≤ lexAdd (lexAdd (zLex I T₁ u) (zLex I T₂ u)) (wLex I (u, v)) := by
  have hv : v ∈ reachVerts I.toDSTInstance (T₁ ∪ T₂) := reachVerts_edge_snd I.toDSTInstance he hu
  have h2 : 2 ≤ (T₁ ∪ T₂).card := by
    rw [Finset.card_union_of_disjoint hd]
    have := Finset.card_pos.mpr hne₁; have := Finset.card_pos.mpr hne₂; omega
  have hneq : T₁ ≠ T₁ ∪ T₂ := fun h => by
    obtain ⟨t, ht⟩ := hne₂
    have : t ∈ T₁ := h ▸ Finset.mem_union_right T₁ ht
    exact Finset.disjoint_left.mp hd this ht
  have hsdiff : (T₁ ∪ T₂) \ T₁ = T₂ := Finset.union_sdiff_cancel_left hd
  have hle := zLex_le_cand I (Finset.union_subset hT₁ hT₂) h2 hv hu (Reachable.edge he)
    Finset.subset_union_left hne₁ hneq
  rw [hsdiff] at hle
  exact hle.trans (lexAdd_le_lexAdd (le_refl _) (distW_le_edge I he))

/-- Full `LexW`-valued dual assignment incorporating the `[FR21-E1]` sign repair:
for a terminal `t ∈ I.T` with unique out-neighbor `w_t` and `T' ≠ {t}`, set
`zLexFull I T' t = lexNeg (zLex I T' w_t)` so Constraint (8) `z_t^{T'} + z_v^{T'} ≤ w(t, v)`
holds with `0 ≤ w(t, v)` instead of violating `z_v^{T'} ≤ w(t, v)`. -/
noncomputable def zLexFull (I : ReducedDSTInstance V) (T' : Finset V) (v : V) : LexW :=
  if hv : v ∈ I.T then
    if T' = {v} then lexZero
    else lexNeg (zLex I T' (Classical.choose (I.exists_unique_term_out hv)))
  else zLex I T' v

/-- Rational dual solution `zDual I := π₁ ∘ zLexFull I` for `(PDST*)`. -/
noncomputable def zDual (I : ReducedDSTInstance V) : DualSol V :=
  fun T' v => lexFst (zLexFull I T' v)

/-- For any non-terminal vertex `v ∉ I.T`, `zDual I T' v = lexFst (zLex I T' v)`. -/
theorem zDual_of_not_mem_T (I : ReducedDSTInstance V) (T' : Finset V) {v : V} (hv : v ∉ I.T) :
    zDual I T' v = lexFst (zLex I T' v) := by
  simp [zDual, zLexFull, hv]

/-- For any terminal `t ∈ I.T`, `zDual I {t} t = 0`. -/
theorem zDual_term_singleton (I : ReducedDSTInstance V) {t : V} (ht : t ∈ I.T) :
    zDual I {t} t = 0 := by
  simp [zDual, zLexFull, ht, lexFst_zero]

/-- **Repaired Lemma 6 (Feldmann & Rai, IPEC 2021, `[FR21-E1]`):** The rational projection `zDual I`
of the lexicographic Dreyfus–Wagner DP with sign repair is feasible for `(PDST*)`. -/
theorem lemma6_dual_feasible (I : ReducedDSTInstance V) : IsPDSTDualFeasible I (zDual I) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Constraint (7): `u ∉ T`, `u ∈ R_{T₁ ∪ T₂}`, `(u, v) ∈ E`.
    intro T₁ hT₁ T₂ hT₂ hd hne e he hu huR
    have hv : e.2 ∉ I.T := I.not_mem_T_of_edge_snd he
    rw [zDual_of_not_mem_T I _ hv, zDual_of_not_mem_T I _ hu, zDual_of_not_mem_T I _ hu]
    by_cases h1 : T₁ = ∅
    · subst h1
      simp only [Finset.empty_union] at huR ⊢
      have hne2 : T₂.Nonempty := by simpa using hne
      have h0 : zLex I ∅ e.1 = lexZero := by simp [zLex]
      rw [h0, lexFst_zero, zero_add]
      have hle := lexFst_mono (zLex_edge_le I hT₂ hne2 huR he)
      rwa [lexFst_add, lexFst_wLex] at hle
    · by_cases h2 : T₂ = ∅
      · subst h2
        simp only [Finset.union_empty] at huR ⊢
        have hne1 : T₁.Nonempty := by simpa using hne
        have h0 : zLex I ∅ e.1 = lexZero := by simp [zLex]
        rw [h0, lexFst_zero, add_zero]
        have hle := lexFst_mono (zLex_edge_le I hT₁ hne1 huR he)
        rwa [lexFst_add, lexFst_wLex] at hle
      · have hne1 : T₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
        have hne2 : T₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr h2
        have hle := lexFst_mono (zLex_union_edge_le I hT₁ hT₂ hd hne1 hne2 huR he)
        rwa [lexFst_add, lexFst_add, lexFst_wLex] at hle
  · -- Constraint (8): `t ∈ T`, `(t, v) ∈ E`, `v ∈ R_{T'}` (repaired per `[FR21-E1]`).
    intro T' hT' hne t ht v he hvR
    have hv_notT : v ∉ I.T := I.not_mem_T_of_edge_snd he
    rw [zDual_of_not_mem_T I T' hv_notT]
    by_cases hsing : T' = {t}
    · subst hsing
      rw [zDual_term_singleton I ht, zero_add, zLex_singleton I ht hvR,
        distW_term_out I ht he, lexFst_wLex]
    · have hw_eq : Classical.choose (I.exists_unique_term_out ht) = v :=
        ((Classical.choose_spec (I.exists_unique_term_out ht)).2 v he).symm
      have hzt : zDual I T' t = -lexFst (zLex I T' v) := by
        simp only [zDual, zLexFull, ht, ↓reduceDIte, hsing, ↓reduceIte, hw_eq, lexFst_neg]
      rw [hzt, neg_add_cancel]
      exact I.w_nonneg (t, v)
  · -- Constraint (9): `u ∉ T → z ∅ u = 0`.
    intro u hu
    rw [zDual_of_not_mem_T I ∅ hu]
    simp [zLex, lexFst_zero]

/-- Dual objective of `zDual I` equals `lexFst (zLex I I.T I.r)`. -/
theorem dualObj_zDual (I : ReducedDSTInstance V) :
    dualObj I (zDual I) = lexFst (zLex I I.T I.r) := by
  unfold dualObj
  rw [zDual_of_not_mem_T I I.T I.r_not_mem_T]
  have hsum : ∑ t ∈ I.T, zDual I {t} t = 0 :=
    Finset.sum_eq_zero fun t ht => zDual_term_singleton I ht
  rw [hsum, add_zero]

/-- **Lemma 7 (Singleton Case):** On any `distW`-shortest walk `p` from terminal `t ∈ I.T` to `v`,
every edge `e ∈ p` is tight for `zDual I` under `mkPair {t} ∅`. -/
theorem lemma7_tight_singleton (I : ReducedDSTInstance V) {t v : V} (ht : t ∈ I.T)
    {p : List (V × V)} (hp : IsWalk I.G.edges t v p) (hopt : walkWeightLex I p = distW I t v) :
    ∀ e ∈ p, e.1 ∈ reachVerts I.toDSTInstance {t} ∧
      dualCoeff I (zDual I) e (mkPair {t} ∅) = I.w e := by
  intro e he_mem
  rcases e with ⟨a, b⟩
  have heE : (a, b) ∈ I.G.edges := hp.edge_mem (a, b) he_mem
  obtain ⟨p₁, p₂, heq, hp₁, hp₂⟩ := hp.split_at_edge he_mem
  have he1R : a ∈ reachVerts I.toDSTInstance {t} :=
    (mem_reachVerts I.toDSTInstance).mpr fun s hs => by
      rw [Finset.mem_singleton.mp hs]; exact ⟨p₁, hp₁⟩
  have he2R : b ∈ reachVerts I.toDSTInstance {t} := reachVerts_edge_snd I.toDSTInstance heE he1R
  refine ⟨he1R, ?_⟩
  have hsp1 := shortest_walk_split I hp₁ (IsWalk.cons heE hp₂) (heq ▸ hopt)
  have hstep : distW I t b = lexAdd (distW I t a) (wLex I (a, b)) := by
    have h1 := shortest_walk_split I (hp₁.append (IsWalk.cons heE (IsWalk.nil b))) hp₂ (by
      simpa [List.append_assoc, heq] using hopt)
    rw [← h1.1, walkWeightLex_append, hsp1.1, walkWeightLex, walkWeightLex, lexAdd_zero]
  have he2_notT : b ∉ I.T := I.not_mem_T_of_edge_snd heE
  unfold dualCoeff
  rw [pairUnion_mkPair, Finset.union_empty]
  by_cases he1T : a ∈ I.T
  · simp only [he1T, ↓reduceIte]
    have ht_eq : a = t := (I.eq_of_reachable_term he1T ⟨p₁, hp₁⟩).symm
    subst a
    rw [zDual_term_singleton I ht, zero_add, zDual_of_not_mem_T I {t} he2_notT,
      zLex_singleton I ht he2R, distW_term_out I ht heE, lexFst_wLex]
  · simp only [he1T, ↓reduceIte]
    have hne : ({t} : Finset V) ≠ ∅ := (Finset.singleton_nonempty t).ne_empty
    rw [mkPair, Finset.sum_pair hne, zDual_of_not_mem_T I _ he2_notT,
      zDual_of_not_mem_T I _ he1T, zDual_of_not_mem_T I ∅ he1T,
      zLex_singleton I ht he2R, zLex_singleton I ht he1R]
    have h0 : zLex I ∅ a = lexZero := by simp [zLex]
    rw [h0, lexFst_zero, add_zero, hstep, lexFst_add, lexFst_wLex]; ring

/-- Helper: if a walk `p` from `x` to `v` satisfies `zLex I T' v = lexAdd (zLex I T' x) (walkWeightLex I p)`,
then every edge `e ∈ p` is tight for `zLex` and `zDual` under `mkPair T' ∅`. -/
theorem zLex_path_tight (I : ReducedDSTInstance V) {T' : Finset V} {x v : V}
    (hT : T' ⊆ I.T) (hTne : T'.Nonempty) (hxR : x ∈ reachVerts I.toDSTInstance T') (hxT : x ∉ I.T)
    {p : List (V × V)} (hp : IsWalk I.G.edges x v p)
    (hopt : zLex I T' v = lexAdd (zLex I T' x) (walkWeightLex I p)) :
    ∀ e ∈ p, e.1 ∉ I.T ∧ e.1 ∈ reachVerts I.toDSTInstance T' ∧
      dualCoeff I (zDual I) e (mkPair T' ∅) = I.w e := by
  intro e he_mem
  rcases e with ⟨a, b⟩
  have heE : (a, b) ∈ I.G.edges := hp.edge_mem (a, b) he_mem
  obtain ⟨p₁, p₂, heq, hp₁, hp₂⟩ := hp.split_at_edge he_mem
  have he1T : a ∉ I.T := by
    cases p₁ with
    | nil => cases hp₁; exact hxT
    | cons e₀ r₀ =>
      obtain ⟨_, _, _, hlast, _⟩ := hp₁.exists_last_edge (List.cons_ne_nil e₀ r₀)
      exact I.not_mem_T_of_edge_snd hlast
  have he1R : a ∈ reachVerts I.toDSTInstance T' :=
    (mem_reachVerts I.toDSTInstance).mpr fun t ht =>
      ((mem_reachVerts I.toDSTInstance).mp hxR t ht).trans ⟨p₁, hp₁⟩
  have he2R : b ∈ reachVerts I.toDSTInstance T' := reachVerts_edge_snd I.toDSTInstance heE he1R
  have he2T : b ∉ I.T := I.not_mem_T_of_edge_snd heE
  refine ⟨he1T, he1R, ?_⟩
  have hle1 : zLex I T' a ≤ lexAdd (zLex I T' x) (walkWeightLex I p₁) :=
    (zLex_triangle I hT hTne hxR ⟨p₁, hp₁⟩).trans
      (lexAdd_le_lexAdd (le_refl _) (distLex_eq_some_and_le I hp₁).2)
  have hle2 : zLex I T' b ≤ lexAdd (zLex I T' a) (wLex I (a, b)) :=
    zLex_edge_le I hT hTne he1R heE
  have hle3 : zLex I T' v ≤ lexAdd (zLex I T' b) (walkWeightLex I p₂) :=
    (zLex_triangle I hT hTne he2R ⟨p₂, hp₂⟩).trans
      (lexAdd_le_lexAdd (le_refl _) (distLex_eq_some_and_le I hp₂).2)
  have htot : walkWeightLex I p = lexAdd (lexAdd (walkWeightLex I p₁) (wLex I (a, b))) (walkWeightLex I p₂) := by
    rw [heq, walkWeightLex_append, walkWeightLex, lexAdd_assoc]
  have hstep : zLex I T' b = lexAdd (zLex I T' a) (wLex I (a, b)) := by
    apply le_antisymm hle2
    by_contra hlt
    have hgt : zLex I T' b < lexAdd (zLex I T' a) (wLex I (a, b)) := lt_of_not_ge hlt
    have h12 : zLex I T' b < lexAdd (lexAdd (zLex I T' x) (walkWeightLex I p₁)) (wLex I (a, b)) :=
      lt_of_lt_of_le hgt (lexAdd_le_lexAdd hle1 (le_refl _))
    have h123 : zLex I T' v <
        lexAdd (lexAdd (lexAdd (zLex I T' x) (walkWeightLex I p₁)) (wLex I (a, b))) (walkWeightLex I p₂) :=
      lt_of_le_of_lt hle3 (lexAdd_lt_lexAdd_of_lt_of_le h12 (le_refl _))
    rw [hopt, htot] at h123
    simp only [lexAdd_assoc] at h123
    exact lt_irrefl _ h123
  unfold dualCoeff
  have hne : T' ≠ ∅ := hTne.ne_empty
  rw [pairUnion_mkPair, Finset.union_empty]
  simp only [he1T, ↓reduceIte, mkPair, Finset.sum_pair hne]
  rw [zDual_of_not_mem_T I _ he2T, zDual_of_not_mem_T I _ he1T, zDual_of_not_mem_T I ∅ he1T]
  have h0 : zLex I ∅ a = lexZero := by simp [zLex]
  rw [h0, lexFst_zero, add_zero, hstep, lexFst_add, lexFst_wLex]; ring

/-- **Lemma 7 (Composite Case):** Given a minimizer `(u, T₁)` of `zLex I T' v` with `2 ≤ T'.card`,
`T₂ = T' \ T₁`, and a nonempty shortest walk `(u, w₁) :: p_rest` from `u` to `v`:
1. The first edge `(u, w₁)` is tight for `zDual I` under `mkPair T₁ T₂`;
2. Every edge `e ∈ p_rest` is tight for `zDual I` under `mkPair T' ∅`. -/
theorem lemma7_tight_composite (I : ReducedDSTInstance V) {T' T₁ : Finset V} {u w₁ v : V}
    (hT : T' ⊆ I.T) (h2 : 2 ≤ T'.card) (huR : u ∈ reachVerts I.toDSTInstance T') (huT : u ∉ I.T)
    (hT₁ : T₁ ⊆ T') (hne1 : T₁.Nonempty) (hneq1 : T₁ ≠ T')
    {p_rest : List (V × V)} (he1 : (u, w₁) ∈ I.G.edges) (hpr : IsWalk I.G.edges w₁ v p_rest)
    (hopt_walk : walkWeightLex I ((u, w₁) :: p_rest) = distW I u v)
    (hmin : zLex I T' v = lexAdd (lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u)) (distW I u v)) :
    dualCoeff I (zDual I) (u, w₁) (mkPair T₁ (T' \ T₁)) = I.w (u, w₁) ∧
    ∀ e ∈ p_rest, e.1 ∉ I.T ∧ e.1 ∈ reachVerts I.toDSTInstance T' ∧
      dualCoeff I (zDual I) e (mkPair T' ∅) = I.w e := by
  have hw₁R : w₁ ∈ reachVerts I.toDSTInstance T' := reachVerts_edge_snd I.toDSTInstance he1 huR
  have hw₁T : w₁ ∉ I.T := I.not_mem_T_of_edge_snd he1
  have hTne : T'.Nonempty := Finset.card_pos.mp (by omega)
  have hle_w₁ : zLex I T' w₁ ≤ lexAdd (lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u)) (wLex I (u, w₁)) :=
    (zLex_le_cand I hT h2 hw₁R huR (Reachable.edge he1) hT₁ hne1 hneq1).trans
      (lexAdd_le_lexAdd (le_refl _) (distW_le_edge I he1))
  have hle_v : zLex I T' v ≤ lexAdd (zLex I T' w₁) (walkWeightLex I p_rest) :=
    (zLex_triangle I hT hTne hw₁R ⟨p_rest, hpr⟩).trans
      (lexAdd_le_lexAdd (le_refl _) (distLex_eq_some_and_le I hpr).2)
  have hchain : lexAdd (zLex I T' w₁) (walkWeightLex I p_rest) ≤ zLex I T' v := by
    rw [hmin, ← hopt_walk, walkWeightLex, ← lexAdd_assoc]
    exact lexAdd_le_lexAdd hle_w₁ (le_refl _)
  have heq_v : zLex I T' v = lexAdd (zLex I T' w₁) (walkWeightLex I p_rest) :=
    le_antisymm hle_v hchain
  have heq_w₁ : zLex I T' w₁ = lexAdd (lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u)) (wLex I (u, w₁)) := by
    apply le_antisymm hle_w₁
    by_contra hlt
    have hgt := lt_of_not_ge hlt
    have hlt2 := lexAdd_lt_lexAdd_of_lt_of_le hgt (le_refl (walkWeightLex I p_rest))
    rw [← heq_v, hmin, ← hopt_walk, walkWeightLex, ← lexAdd_assoc] at hlt2
    exact lt_irrefl _ hlt2
  constructor
  · have hne12 : T₁ ≠ T' \ T₁ := fun h => by
      obtain ⟨t, ht⟩ := hne1
      have : t ∈ T' \ T₁ := h ▸ ht
      exact (Finset.mem_sdiff.mp this).2 ht
    have hunion : T₁ ∪ (T' \ T₁) = T' := Finset.union_sdiff_of_subset hT₁
    unfold dualCoeff
    rw [pairUnion_mkPair, hunion]
    simp only [huT, ↓reduceIte, mkPair, Finset.sum_pair hne12]
    rw [zDual_of_not_mem_T I _ hw₁T, zDual_of_not_mem_T I _ huT, zDual_of_not_mem_T I _ huT,
      heq_w₁, lexFst_add, lexFst_add, lexFst_wLex]; ring
  · exact zLex_path_tight I hT hTne hw₁R hw₁T hpr heq_v

end DreyfusWagnerAndLemma6

/-! ## Section 3: Incoming-Edge Decomposition and Pigeonhole `u ≠ v` (`[FR21-E2]`) -/

section DecompList

variable {V : Type} [DecidableEq V]

/-- Union of terminal blocks across an incoming-edge decomposition list. -/
def decompUnion : List (Finset V × V) → Finset V
  | [] => ∅
  | p :: L => p.1 ∪ decompUnion L

/-- `decompUnion` distributes over list append. -/
theorem decompUnion_append (L₁ L₂ : List (Finset V × V)) :
    decompUnion (L₁ ++ L₂) = decompUnion L₁ ∪ decompUnion L₂ := by
  induction L₁ with
  | nil => simp [decompUnion]
  | cons p L ih => simp [decompUnion, ih, Finset.union_assoc]

/-- Every block `p.1` in `L` is a subset of `decompUnion L`. -/
theorem subset_decompUnion {L : List (Finset V × V)} {p : Finset V × V} (hp : p ∈ L) :
    p.1 ⊆ decompUnion L := by
  induction L with
  | nil => cases hp
  | cons q rest ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Finset.subset_union_left
    · exact (ih hmem).trans Finset.subset_union_right

/-- Membership characterization for `decompUnion L`. -/
theorem mem_decompUnion {L : List (Finset V × V)} {t : V} :
    t ∈ decompUnion L ↔ ∃ r ∈ L, t ∈ r.1 := by
  induction L with
  | nil => simp [decompUnion]
  | cons x xs ih =>
    simp only [decompUnion, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨r, hr, htr⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨r, Or.inr hr, htr⟩
    · rintro ⟨r, rfl | hr, htr⟩
      · exact Or.inl htr
      · exact Or.inr ⟨r, hr, htr⟩

end DecompList

section IncomingDecompAndPigeonhole

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Total `LexW` weight of an incoming-edge decomposition arriving at `v`. -/
noncomputable def decompWeight (I : ReducedDSTInstance V) (v : V) :
    List (Finset V × V) → LexW
  | [] => lexZero
  | p :: L => lexAdd (lexAdd (zLex I p.1 p.2) (wLex I (p.2, v))) (decompWeight I v L)

/-- `decompWeight` distributes over list append. -/
theorem decompWeight_append (I : ReducedDSTInstance V) (v : V)
    (L₁ L₂ : List (Finset V × V)) :
    decompWeight I v (L₁ ++ L₂) = lexAdd (decompWeight I v L₁) (decompWeight I v L₂) := by
  induction L₁ with
  | nil => simp [decompWeight, zero_lexAdd]
  | cons p L ih => simp [decompWeight, ih, lexAdd_assoc]

/-- Valid incoming-edge decomposition of `(S, v)`: nonempty list of pairwise-disjoint nonempty
terminal blocks `(A_i, a_i)` whose union is `S`, each entering `v` along `(a_i, v) ∈ E` with
`a_i ∈ R_{A_i}`. -/
def IsInEdgeDecomp (I : ReducedDSTInstance V) (S : Finset V) (v : V)
    (L : List (Finset V × V)) : Prop :=
  L ≠ [] ∧ decompUnion L = S ∧ L.Pairwise (fun p q => Disjoint p.1 q.1) ∧
  ∀ p ∈ L, p.1.Nonempty ∧ p.1 ⊆ I.T ∧ (p.2, v) ∈ I.G.edges ∧
    p.2 ∈ reachVerts I.toDSTInstance p.1

/-- Concatenation of two disjoint incoming-edge decompositions. -/
theorem isInEdgeDecomp_append {I : ReducedDSTInstance V} {S₁ S₂ : Finset V} {v : V}
    {L₁ L₂ : List (Finset V × V)}
    (h₁ : IsInEdgeDecomp I S₁ v L₁) (h₂ : IsInEdgeDecomp I S₂ v L₂) (hd : Disjoint S₁ S₂) :
    IsInEdgeDecomp I (S₁ ∪ S₂) v (L₁ ++ L₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 L₂, ?_, ?_, ?_⟩
  · rw [decompUnion_append, h₁.2.1, h₂.2.1]
  · rw [List.pairwise_append]
    refine ⟨h₁.2.2.1, h₂.2.2.1, fun p hp q hq => ?_⟩
    exact hd.mono (h₁.2.1 ▸ subset_decompUnion hp) (h₂.2.1 ▸ subset_decompUnion hq)
  · intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact h₁.2.2.2 p hp1
    · exact h₂.2.2.2 p hp2

/-- Any valid incoming-edge decomposition upper-bounds `zLex I S v` and witnesses `v ∈ R_S`. -/
theorem zLex_le_decomp (I : ReducedDSTInstance V) {S : Finset V} {v : V}
    {L : List (Finset V × V)} (hL : IsInEdgeDecomp I S v L) :
    v ∈ reachVerts I.toDSTInstance S ∧ zLex I S v ≤ decompWeight I v L := by
  induction L generalizing S with
  | nil => exact absurd rfl hL.1
  | cons p rest ih =>
    rcases hL with ⟨_, hunion, hpw, hall⟩
    have hp := hall p (List.mem_cons_self ..)
    have hv_p : v ∈ reachVerts I.toDSTInstance p.1 :=
      reachVerts_edge_snd I.toDSTInstance hp.2.2.1 hp.2.2.2
    have hle_p : zLex I p.1 v ≤ lexAdd (zLex I p.1 p.2) (wLex I (p.2, v)) :=
      zLex_edge_le I hp.2.1 hp.1 hp.2.2.2 hp.2.2.1
    cases rest with
    | nil =>
      simp only [decompUnion, Finset.union_empty] at hunion
      subst hunion
      exact ⟨hv_p, by simpa [decompWeight, lexAdd_zero] using hle_p⟩
    | cons q rest' =>
      have hpw' := List.pairwise_cons.mp hpw
      have hrest_decomp : IsInEdgeDecomp I (decompUnion (q :: rest')) v (q :: rest') :=
        ⟨List.cons_ne_nil q rest', rfl, hpw'.2, fun r hr => hall r (List.mem_cons_of_mem p hr)⟩
      obtain ⟨hv_r, hle_r⟩ := ih hrest_decomp
      have hdisj : Disjoint p.1 (decompUnion (q :: rest')) := by
        rw [Finset.disjoint_left]
        intro t htp htr
        obtain ⟨r, hr, htr'⟩ := mem_decompUnion.mp htr
        exact Finset.disjoint_left.mp (hpw'.1 r hr) htp htr'
      have hunion_eq : S = p.1 ∪ decompUnion (q :: rest') := hunion.symm
      rw [hunion_eq]
      have hv_all : v ∈ reachVerts I.toDSTInstance (p.1 ∪ decompUnion (q :: rest')) := by
        rw [mem_reachVerts]
        intro t ht
        rcases Finset.mem_union.mp ht with ht1 | ht2
        · exact (mem_reachVerts I.toDSTInstance).mp hv_p t ht1
        · exact (mem_reachVerts I.toDSTInstance).mp hv_r t ht2
      have hsub_all : p.1 ∪ decompUnion (q :: rest') ⊆ I.T := by
        refine Finset.union_subset hp.2.1 ?_
        intro t ht
        obtain ⟨r, hr, htr'⟩ := mem_decompUnion.mp ht
        exact (hall r (List.mem_cons_of_mem p hr)).2.1 htr'
      have hne_r : (decompUnion (q :: rest')).Nonempty := by
        obtain ⟨t, ht⟩ := (hall q (List.mem_cons_of_mem p (List.mem_cons_self ..))).1
        exact ⟨t, subset_decompUnion (List.mem_cons_self ..) ht⟩
      have h2 : 2 ≤ (p.1 ∪ decompUnion (q :: rest')).card := by
        rw [Finset.card_union_of_disjoint hdisj]
        have := Finset.card_pos.mpr hp.1; have := Finset.card_pos.mpr hne_r; omega
      have hneq : p.1 ≠ p.1 ∪ decompUnion (q :: rest') := fun h => by
        obtain ⟨t, ht⟩ := hne_r
        have : t ∈ p.1 := h ▸ Finset.mem_union_right p.1 ht
        exact Finset.disjoint_left.mp hdisj this ht
      have hcand := zLex_le_cand I hsub_all h2 hv_all hv_all (Reachable.refl v)
        Finset.subset_union_left hp.1 hneq
      rw [Finset.union_sdiff_cancel_left hdisj, distW_self, lexAdd_zero] at hcand
      exact ⟨hv_all, hcand.trans (by simpa [decompWeight] using lexAdd_le_lexAdd hle_p hle_r)⟩

/-- Every optimal `zLex I S v` at a non-terminal vertex `v ∉ I.T` admits an exact incoming-edge
decomposition. -/
theorem exists_inEdge_decomp (I : ReducedDSTInstance V) :
    ∀ S : Finset V, S ⊆ I.T → S.Nonempty → ∀ v ∈ reachVerts I.toDSTInstance S, v ∉ I.T →
      ∃ L : List (Finset V × V), IsInEdgeDecomp I S v L ∧ zLex I S v = decompWeight I v L := by
  intro S
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    intro hS hSne v hvR hvT
    by_cases h1 : S.card = 1
    · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
      have ht : t ∈ I.T := hS (Finset.mem_singleton_self t)
      have htv_ne : t ≠ v := fun h => hvT (h ▸ ht)
      obtain ⟨p, hp, _, hwp⟩ := exists_shortest_simple_walk I
        ((mem_reachVerts I.toDSTInstance).mp hvR t (Finset.mem_singleton_self t))
      have hp_ne : p ≠ [] := fun h => by subst h; cases hp; exact htv_ne rfl
      obtain ⟨a, q, hq, he, hp_eq⟩ := hp.exists_last_edge hp_ne
      have haR : a ∈ reachVerts I.toDSTInstance {t} :=
        (mem_reachVerts I.toDSTInstance).mpr fun s hs => by
          rw [Finset.mem_singleton.mp hs]; exact ⟨q, hq⟩
      have hsp := shortest_walk_split I hq (IsWalk.cons he (IsWalk.nil v)) (hp_eq ▸ hwp)
      have heq_z : zLex I {t} v = lexAdd (zLex I {t} a) (wLex I (a, v)) := by
        rw [zLex_singleton I ht hvR, zLex_singleton I ht haR, ← hwp, hp_eq, walkWeightLex_append,
          hsp.1, walkWeightLex, walkWeightLex, lexAdd_zero]
      refine ⟨[({t}, a)], ⟨List.cons_ne_nil _ _, by simp [decompUnion],
        List.pairwise_singleton _ _, fun r hr => ?_⟩, ?_⟩
      · rw [List.mem_singleton.mp hr]
        exact ⟨Finset.singleton_nonempty t, hS, he, haR⟩
      · simpa [decompWeight, lexAdd_zero] using heq_z
    · have h2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
      obtain ⟨u, huR, T₁, hT₁, hne1, hneq1, huv, hmin⟩ := exists_zLex_minimizer I hS h2 hvR
      by_cases huv_eq : u = v
      · subst huv_eq
        rw [distW_self, lexAdd_zero] at hmin
        have hlt1 : T₁.card < n := hn ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hT₁, hneq1⟩)
        have hlt2 : (S \ T₁).card < n := hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hT₁ hne1)
        have hne2 : (S \ T₁).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
          hneq1 (Finset.Subset.antisymm hT₁ hsub)
        obtain ⟨L₁, hL₁, hw₁⟩ := ih T₁.card hlt1 T₁ rfl (hT₁.trans hS) hne1 u
          (reachVerts_anti I.toDSTInstance hT₁ huR) hvT
        obtain ⟨L₂, hL₂, hw₂⟩ := ih (S \ T₁).card hlt2 (S \ T₁) rfl
          (Finset.sdiff_subset.trans hS) hne2 u
          (reachVerts_anti I.toDSTInstance Finset.sdiff_subset huR) hvT
        have hunion : T₁ ∪ (S \ T₁) = S := Finset.union_sdiff_of_subset hT₁
        refine ⟨L₁ ++ L₂, hunion ▸ isInEdgeDecomp_append hL₁ hL₂ Finset.disjoint_sdiff, ?_⟩
        rw [decompWeight_append, ← hw₁, ← hw₂, hmin]
      · obtain ⟨p, hp, _, hwp⟩ := exists_shortest_simple_walk I huv
        have hp_ne : p ≠ [] := fun h => by subst h; cases hp; exact huv_eq rfl
        obtain ⟨a, q, hq, he, hp_eq⟩ := hp.exists_last_edge hp_ne
        have haR : a ∈ reachVerts I.toDSTInstance S :=
          (mem_reachVerts I.toDSTInstance).mpr fun t ht =>
            ((mem_reachVerts I.toDSTInstance).mp huR t ht).trans ⟨q, hq⟩
        have hsp := shortest_walk_split I hq (IsWalk.cons he (IsWalk.nil v)) (hp_eq ▸ hwp)
        have hcand_a := zLex_le_cand I hS h2 haR huR ⟨q, hq⟩ hT₁ hne1 hneq1
        have hle_back : lexAdd (zLex I S a) (wLex I (a, v)) ≤ zLex I S v := by
          calc lexAdd (zLex I S a) (wLex I (a, v))
              ≤ lexAdd (lexAdd (lexAdd (zLex I T₁ u) (zLex I (S \ T₁) u)) (distW I u a))
                  (wLex I (a, v)) := lexAdd_le_lexAdd hcand_a (le_refl _)
            _ = lexAdd (lexAdd (zLex I T₁ u) (zLex I (S \ T₁) u))
                  (lexAdd (distW I u a) (wLex I (a, v))) := lexAdd_assoc _ _ _
            _ = zLex I S v := by
                rw [hmin, ← hwp, hp_eq, walkWeightLex_append, hsp.1, walkWeightLex, walkWeightLex,
                  lexAdd_zero]
        have heq_z : zLex I S v = lexAdd (zLex I S a) (wLex I (a, v)) :=
          le_antisymm (zLex_edge_le I hS hSne haR he) hle_back
        refine ⟨[(S, a)], ⟨List.cons_ne_nil _ _, by simp [decompUnion],
          List.pairwise_singleton _ _, fun r hr => ?_⟩, ?_⟩
        · rw [List.mem_singleton.mp hr]; exact ⟨hSne, hS, he, haR⟩
        · simpa [decompWeight, lexAdd_zero] using heq_z

private theorem not_nodup_map_exists_split {α β : Type} {f : α → β} {L : List α}
    (hnd : ¬ (L.map f).Nodup) :
    ∃ (L₁ L₂ L₃ : List α) (x y : α), L = L₁ ++ x :: (L₂ ++ y :: L₃) ∧ f x = f y := by
  induction L with
  | nil => simp at hnd
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, not_and_or] at hnd
    rcases hnd with hmem | hrest
    · rw [not_not, List.mem_map] at hmem
      obtain ⟨y, hy, hfy⟩ := hmem
      obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hy
      exact ⟨[], L₂, L₃, a, y, rfl, hfy.symm⟩
    · obtain ⟨L₁, L₂, L₃, x, y, rfl, hxy⟩ := ih hrest
      exact ⟨a :: L₁, L₂, L₃, x, y, rfl, hxy⟩

/-- **Universal Distinct-Predecessors Lemma (`[FR21-E2]`):** In any optimal incoming-edge
decomposition `L` attaining `zLex I S v = decompWeight I v L`, all predecessor vertices `p.2` are
pairwise distinct because merging two blocks on a shared incoming edge `(a, v)` strictly saves
`wLex I (a, v) > lexZero`. -/
theorem decomp_nodup_preds (I : ReducedDSTInstance V) {S : Finset V} {v : V}
    {L : List (Finset V × V)} (hL : IsInEdgeDecomp I S v L)
    (hopt : zLex I S v = decompWeight I v L) :
    (L.map Prod.snd).Nodup := by
  by_contra hnd
  obtain ⟨L₁, L₂, L₃, x, y, rfl, hxy⟩ := not_nodup_map_exists_split hnd
  rcases x with ⟨A₁, a⟩; rcases y with ⟨A₂, a'⟩
  dsimp only at hxy; subst hxy
  let Lrem : List (Finset V × V) := L₁ ++ L₂ ++ L₃
  have hmem1 : (A₁, a) ∈ L₁ ++ (A₁, a) :: (L₂ ++ (A₂, a) :: L₃) := by simp
  have hmem2 : (A₂, a) ∈ L₁ ++ (A₁, a) :: (L₂ ++ (A₂, a) :: L₃) := by simp
  have hp1 := hL.2.2.2 (A₁, a) hmem1
  have hp2 := hL.2.2.2 (A₂, a) hmem2
  have hpw_split := hL.2.2.1
  have hdisj12 : Disjoint A₁ A₂ := by
    have h1 := (List.pairwise_append.mp hpw_split).2.1
    have h2 := (List.pairwise_cons.mp h1).1 (A₂, a) (by simp)
    exact h2
  have hX_sub : A₁ ∪ A₂ ⊆ I.T := Finset.union_subset hp1.2.1 hp2.2.1
  have ha_X : a ∈ reachVerts I.toDSTInstance (A₁ ∪ A₂) := by
    rw [mem_reachVerts]; intro t ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · exact (mem_reachVerts I.toDSTInstance).mp hp1.2.2.2 t h1
    · exact (mem_reachVerts I.toDSTInstance).mp hp2.2.2.2 t h2
  have hX_lt : zLex I (A₁ ∪ A₂) v <
      lexAdd (lexAdd (zLex I A₁ a) (wLex I (a, v))) (lexAdd (zLex I A₂ a) (wLex I (a, v))) := by
    have hle := zLex_union_edge_le I hp1.2.1 hp2.2.1 hdisj12 hp1.1 hp2.1 ha_X hp1.2.2.1
    have hlt := lt_lexAdd_of_pos_right
      (lexAdd (lexAdd (zLex I A₁ a) (zLex I A₂ a)) (wLex I (a, v))) (wLex_pos I (a, v))
    have hrearr :
        lexAdd (lexAdd (lexAdd (zLex I A₁ a) (zLex I A₂ a)) (wLex I (a, v))) (wLex I (a, v)) =
        lexAdd (lexAdd (zLex I A₁ a) (wLex I (a, v))) (lexAdd (zLex I A₂ a) (wLex I (a, v))) := by
      apply lexW_ext <;> simp only [lexAdd, ofLex_toLex] <;> ring
    exact lt_of_le_of_lt hle (hrearr ▸ hlt)
  have hwt_eq : decompWeight I v (L₁ ++ (A₁, a) :: (L₂ ++ (A₂, a) :: L₃)) =
      lexAdd (lexAdd (lexAdd (zLex I A₁ a) (wLex I (a, v)))
        (lexAdd (zLex I A₂ a) (wLex I (a, v)))) (decompWeight I v Lrem) := by
    simp only [Lrem, decompWeight_append, decompWeight]
    apply lexW_ext <;> simp only [lexAdd, ofLex_toLex] <;> ring
  have hunion_eq : S = (A₁ ∪ A₂) ∪ decompUnion Lrem := by
    rw [← hL.2.1]
    simp only [Lrem, decompUnion_append, decompUnion]
    ext t; simp only [Finset.mem_union]; tauto
  by_cases hrem : Lrem = []
  · have hS_eq : S = A₁ ∪ A₂ := by rw [hunion_eq, hrem, decompUnion, Finset.union_empty]
    have hwt_rem : decompWeight I v Lrem = lexZero := by rw [hrem]; rfl
    rw [hwt_eq, hwt_rem, lexAdd_zero, hS_eq] at hopt
    exact hX_lt.ne hopt
  · have hrem_pw : Lrem.Pairwise (fun p q => Disjoint p.1 q.1) := by
      have h1 := List.pairwise_append.mp hpw_split
      have h2 := List.pairwise_cons.mp h1.2.1
      have h3 := List.pairwise_append.mp h2.2
      have h4 := List.pairwise_cons.mp h3.2.1
      simp only [Lrem, List.pairwise_append]
      refine ⟨⟨h1.1, h3.1, fun p hp q hq => h1.2.2 p hp q (by simp [hq])⟩, h4.2,
        fun p hp q hq => ?_⟩
      rcases List.mem_append.mp hp with hp1' | hp2'
      · exact h1.2.2 p hp1' q (by simp [hq])
      · exact h3.2.2 p hp2' q (by simp [hq])
    have hrem_all : ∀ p ∈ Lrem, p.1.Nonempty ∧ p.1 ⊆ I.T ∧ (p.2, v) ∈ I.G.edges ∧
        p.2 ∈ reachVerts I.toDSTInstance p.1 := fun p hp => by
      apply hL.2.2.2 p
      simp only [Lrem, List.mem_append] at hp
      rcases hp with (h | h) | h <;> simp [h]
    have hrem_decomp : IsInEdgeDecomp I (decompUnion Lrem) v Lrem :=
      ⟨hrem, rfl, hrem_pw, hrem_all⟩
    obtain ⟨hv_rem, hle_rem⟩ := zLex_le_decomp I hrem_decomp
    have hdisj_Xrem : Disjoint (A₁ ∪ A₂) (decompUnion Lrem) := by
      have h1 := List.pairwise_append.mp hpw_split
      have h2 := List.pairwise_cons.mp h1.2.1
      have h3 := List.pairwise_append.mp h2.2
      have h4 := List.pairwise_cons.mp h3.2.1
      rw [Finset.disjoint_left]
      intro t htX htrem
      obtain ⟨r, hr, htr⟩ := mem_decompUnion.mp htrem
      simp only [Lrem, List.mem_append] at hr
      rcases Finset.mem_union.mp htX with ht1 | ht2
      · rcases hr with (hr1 | hr2) | hr3
        · exact Finset.disjoint_left.mp (h1.2.2 r hr1 (A₁, a) (by simp)).symm ht1 htr
        · exact Finset.disjoint_left.mp (h2.1 r (by simp [hr2])) ht1 htr
        · exact Finset.disjoint_left.mp (h2.1 r (by simp [hr3])) ht1 htr
      · rcases hr with (hr1 | hr2) | hr3
        · exact Finset.disjoint_left.mp (h1.2.2 r hr1 (A₂, a) (by simp)).symm ht2 htr
        · exact Finset.disjoint_left.mp (h3.2.2 r hr2 (A₂, a) (by simp)).symm ht2 htr
        · exact Finset.disjoint_left.mp (h4.1 r hr3) ht2 htr
    have hrem_ne : (decompUnion Lrem).Nonempty := by
      cases hLrem : Lrem with
      | nil => exact absurd hLrem hrem
      | cons r rs =>
        obtain ⟨t, ht⟩ := (hrem_all r (hLrem ▸ List.mem_cons_self ..)).1
        exact ⟨t, hLrem ▸ subset_decompUnion (List.mem_cons_self ..) ht⟩
    have hX_ne : (A₁ ∪ A₂).Nonempty := hp1.1.mono Finset.subset_union_left
    have hS_sub : S ⊆ I.T := by
      rw [hunion_eq]; refine Finset.union_subset hX_sub ?_
      intro t ht
      obtain ⟨r, hr, htr⟩ := mem_decompUnion.mp ht
      exact (hrem_all r hr).2.1 htr
    have hv_S : v ∈ reachVerts I.toDSTInstance S := (zLex_le_decomp I hL).1
    have h2 : 2 ≤ S.card := by
      rw [hunion_eq, Finset.card_union_of_disjoint hdisj_Xrem]
      have := Finset.card_pos.mpr hX_ne; have := Finset.card_pos.mpr hrem_ne; omega
    have hneq : A₁ ∪ A₂ ≠ S := fun h => by
      obtain ⟨t, ht⟩ := hrem_ne
      have : t ∈ A₁ ∪ A₂ := h ▸ (hunion_eq ▸ Finset.mem_union_right (A₁ ∪ A₂) ht)
      exact Finset.disjoint_left.mp hdisj_Xrem this ht
    have hcand := zLex_le_cand I hS_sub h2 hv_S hv_S (Reachable.refl v)
      (hunion_eq ▸ Finset.subset_union_left) hX_ne hneq
    have hsdiff : S \ (A₁ ∪ A₂) = decompUnion Lrem := by
      rw [hunion_eq]; exact Finset.union_sdiff_cancel_left hdisj_Xrem
    rw [hsdiff, distW_self, lexAdd_zero] at hcand
    have hlt_tot := lt_of_le_of_lt hcand (lexAdd_lt_lexAdd_of_lt_of_le hX_lt hle_rem)
    rw [hwt_eq] at hopt
    exact hlt_tot.ne hopt

/-- Every optimal incoming-edge decomposition at `v` has length at most `I.G.inDeg v`. -/
theorem decomp_length_le_inDeg (I : ReducedDSTInstance V) {S : Finset V} {v : V}
    {L : List (Finset V × V)} (hL : IsInEdgeDecomp I S v L)
    (hopt : zLex I S v = decompWeight I v L) :
    L.length ≤ I.G.inDeg v := by
  have hnd := decomp_nodup_preds I hL hopt
  have hsub : (L.map Prod.snd).toFinset.image (fun a => (a, v)) ⊆ I.G.inEdges v := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact mem_inEdgesOf.mpr ⟨(hL.2.2.2 p hp).2.2.1, rfl⟩
  have h1 : L.length = (L.map Prod.snd).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have h2 : ((L.map Prod.snd).toFinset.image (fun a => (a, v))).card =
      (L.map Prod.snd).toFinset.card :=
    Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
  rw [h1, ← h2]
  exact Finset.card_le_card hsub

/-- Self-inductive invariant maintained across all recursive calls of `primSol` (`[FR21-E2]`):
either `v = I.r` (`inDeg = 1`) or `v` is a Steiner vertex with `outDeg ≥ 1` (`inDeg ≤ 2`) that
splits some larger subset `T' ∪ T''` with zero path overhead. -/
def PrimInv (I : ReducedDSTInstance V) (T' : Finset V) (v : V) : Prop :=
  T'.Nonempty ∧ T' ⊆ I.T ∧ v ∈ reachVerts I.toDSTInstance T' ∧ v ∉ I.T ∧
  (v = I.r ∨ ∃ T'' : Finset V, T''.Nonempty ∧ T'' ⊆ I.T ∧ Disjoint T' T'' ∧
    v ∈ reachVerts I.toDSTInstance (T' ∪ T'') ∧ 1 ≤ I.G.outDeg v ∧
    zLex I (T' ∪ T'') v = lexAdd (zLex I T' v) (zLex I T'' v))

/-- `PrimInv` holds at the root call `(I.T, I.r)` whenever `I.r ∈ reachVerts I I.T`. -/
theorem primInv_root (I : ReducedDSTInstance V) (hroot : I.r ∈ reachVerts I.toDSTInstance I.T) :
    PrimInv I I.T I.r :=
  ⟨I.T_nonempty, Finset.Subset.rfl, hroot, I.r_not_mem_T, Or.inl rfl⟩

/-- No terminal `t ∈ I.T` can belong to `reachVerts I T'` when `2 ≤ T'.card`. -/
theorem not_mem_T_of_reachVerts_card_ge_two (I : ReducedDSTInstance V) {T' : Finset V} {u : V}
    (h2 : 2 ≤ T'.card) (huR : u ∈ reachVerts I.toDSTInstance T') : u ∉ I.T := by
  intro huT
  have hsub : T' ⊆ {u} := fun t ht => Finset.mem_singleton.mpr
    (I.eq_of_reachable_term huT ((mem_reachVerts I.toDSTInstance).mp huR t ht))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard; omega

/-- **Pigeonhole `u ≠ v` and Recursive Invariant Preservation (`[FR21-E2]`):**
Under `PrimInv I T' v` with `2 ≤ T'.card`, every minimizer `(u, T₁)` of `zLex I T' v` strictly
satisfies `u ≠ v`, `u ∉ I.T`, and preserves `PrimInv` on both child calls `(T₁, u)` and
`(T' \ T₁, u)`. -/
theorem primInv_minimizer_step (I : ReducedDSTInstance V) {T' T₁ : Finset V} {u v : V}
    (hInv : PrimInv I T' v) (h2 : 2 ≤ T'.card)
    (huR : u ∈ reachVerts I.toDSTInstance T') (hT₁ : T₁ ⊆ T') (hne1 : T₁.Nonempty)
    (hneq1 : T₁ ≠ T') (huv : Reachable I.G.edges u v)
    (hmin : zLex I T' v = lexAdd (lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u)) (distW I u v)) :
    u ≠ v ∧ u ∉ I.T ∧ PrimInv I T₁ u ∧ PrimInv I (T' \ T₁) u := by
  have hT := hInv.2.1
  have hvT := hInv.2.2.2.1
  have hne2 : (T' \ T₁).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
    hneq1 (Finset.Subset.antisymm hT₁ hsub)
  have hu_notT : u ∉ I.T := not_mem_T_of_reachVerts_card_ge_two I h2 huR
  have hu_ne_v : u ≠ v := by
    intro heq; subst heq
    rw [distW_self, lexAdd_zero] at hmin
    obtain ⟨L₁, hL₁, hw₁⟩ := exists_inEdge_decomp I T₁ (hT₁.trans hT) hne1 u
      (reachVerts_anti I.toDSTInstance hT₁ huR) hvT
    obtain ⟨L₂, hL₂, hw₂⟩ := exists_inEdge_decomp I (T' \ T₁) (Finset.sdiff_subset.trans hT) hne2 u
      (reachVerts_anti I.toDSTInstance Finset.sdiff_subset huR) hvT
    have hunion : T₁ ∪ (T' \ T₁) = T' := Finset.union_sdiff_of_subset hT₁
    have hL12 : IsInEdgeDecomp I T' u (L₁ ++ L₂) :=
      hunion ▸ isInEdgeDecomp_append hL₁ hL₂ Finset.disjoint_sdiff
    have hw12 : zLex I T' u = decompWeight I u (L₁ ++ L₂) := by
      rw [decompWeight_append, ← hw₁, ← hw₂, hmin]
    have hlen1 : 1 ≤ L₁.length := List.length_pos_of_ne_nil hL₁.1
    have hlen2 : 1 ≤ L₂.length := List.length_pos_of_ne_nil hL₂.1
    rcases hInv.2.2.2.2 with rfl | ⟨T'', hne'', hT'', hd'', huR'', hout, hsplit⟩
    · have hle := decomp_length_le_inDeg I hL12 hw12
      rw [I.root_inDeg, List.length_append] at hle; omega
    · obtain ⟨L₃, hL₃, hw₃⟩ := exists_inEdge_decomp I T'' hT'' hne'' u
        (reachVerts_anti I.toDSTInstance Finset.subset_union_right huR'') hvT
      have hL123 : IsInEdgeDecomp I (T' ∪ T'') u ((L₁ ++ L₂) ++ L₃) :=
        isInEdgeDecomp_append hL12 hL₃ hd''
      have hw123 : zLex I (T' ∪ T'') u = decompWeight I u ((L₁ ++ L₂) ++ L₃) := by
        rw [decompWeight_append, ← hw12, ← hw₃, hsplit]
      have hle := decomp_length_le_inDeg I hL123 hw123
      have hu_ne_r : u ≠ I.r := fun hr => by rw [hr, I.root_outDeg] at hout; omega
      have hdeg := I.steiner_deg u hvT hu_ne_r
      have hlen3 : 1 ≤ L₃.length := List.length_pos_of_ne_nil hL₃.1
      rw [List.length_append, List.length_append] at hle; omega
  have hout_u : 1 ≤ I.G.outDeg u := by
    obtain ⟨p, hp⟩ := huv
    cases hp with
    | nil => exact absurd rfl hu_ne_v
    | @cons _ b _ _ he _ =>
      exact Finset.card_pos.mpr ⟨(u, b), mem_outEdgesOf.mpr ⟨he, rfl⟩⟩
  have hz_split : zLex I T' u = lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u) := by
    have hle1 : zLex I T' u ≤ lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u) := by
      simpa only [distW_self, lexAdd_zero] using
        zLex_le_cand I hT h2 huR huR (Reachable.refl u) hT₁ hne1 hneq1
    have hle2 : lexAdd (zLex I T₁ u) (zLex I (T' \ T₁) u) ≤ zLex I T' u := by
      have htri := zLex_triangle I hT hInv.1 huR huv
      rw [hmin] at htri
      exact le_of_lexAdd_le_lexAdd_right htri
    exact le_antisymm hle1 hle2
  have hunion12 : T₁ ∪ (T' \ T₁) = T' := Finset.union_sdiff_of_subset hT₁
  have hunion21 : (T' \ T₁) ∪ T₁ = T' := Finset.union_comm (T' \ T₁) T₁ ▸ hunion12
  refine ⟨hu_ne_v, hu_notT, ?_, ?_⟩
  · refine ⟨hne1, hT₁.trans hT, reachVerts_anti I.toDSTInstance hT₁ huR, hu_notT,
      Or.inr ⟨T' \ T₁, hne2, Finset.sdiff_subset.trans hT, Finset.disjoint_sdiff,
        hunion12.symm ▸ huR, hout_u, hunion12.symm ▸ hz_split⟩⟩
  · refine ⟨hne2, Finset.sdiff_subset.trans hT,
      reachVerts_anti I.toDSTInstance Finset.sdiff_subset huR, hu_notT,
      Or.inr ⟨T₁, hne1, hT₁.trans hT, Finset.disjoint_sdiff.symm,
        hunion21.symm ▸ huR, hout_u, by rw [hunion21, hz_split, lexAdd_comm]⟩⟩

end IncomingDecompAndPigeonhole

/-! ## Section 4: Repaired `primSol` (Lemma 8) and Theorem 2 -/

section WalkBalance

variable {V : Type}

/-- An empty walk has equal endpoints. -/
theorem isWalk_nil_eq {E : Finset (V × V)} {a b : V} (h : IsWalk E a b []) : a = b := by
  cases h; rfl

/-- Inversion of a nonempty walk `e :: r`. -/
theorem isWalk_cons_inv {E : Finset (V × V)} {a b : V} {e : V × V} {r : List (V × V)}
    (h : IsWalk E a b (e :: r)) : e.1 = a ∧ e ∈ E ∧ IsWalk E e.2 b r := by
  cases h with
  | cons he hr => exact ⟨rfl, he, hr⟩

/-- Vertex-simple walks have pairwise-distinct edges. -/
theorem walk_edges_nodup_of_vertices_nodup {E : Finset (V × V)} {u v : V} {p : List (V × V)}
    (hp : IsWalk E u v p) (hnd : (walkVertices u p).Nodup) : p.Nodup := by
  induction hp with
  | nil _ => exact List.nodup_nil
  | @cons a b c r _ hr ih =>
    simp only [walkVertices, List.nodup_cons] at hnd
    rw [List.nodup_cons]
    refine ⟨fun hmem => hnd.1 (hr.edge_fst_mem_walkVertices hmem), ih hnd.2⟩

/-- Flow-conservation telescoping identity for any vertex-simple walk `p` from `a` to `b`. -/
theorem simple_walk_flow_balance [DecidableEq V] {E : Finset (V × V)} {a b : V}
    {p : List (V × V)} (hp : IsWalk E a b p) (hnd : (walkVertices a p).Nodup) (y : V) :
    (∑ e ∈ p.toFinset, if e.2 = y then (1 : ℚ) else 0) -
      (∑ e ∈ p.toFinset, if e.1 = y then (1 : ℚ) else 0) =
    (if y = b then (1 : ℚ) else 0) - (if y = a then (1 : ℚ) else 0) := by
  have hep_nd : p.Nodup := walk_edges_nodup_of_vertices_nodup hp hnd
  induction hp with
  | nil x => simp
  | @cons x z w r _ hr ih =>
    simp only [walkVertices, List.nodup_cons] at hnd
    rw [List.nodup_cons] at hep_nd
    have hnot : (x, z) ∉ r.toFinset := by simpa using hep_nd.1
    rw [List.toFinset_cons, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hih := ih hnd.2 hep_nd.2
    have heq1 : (if z = y then (1 : ℚ) else 0) = (if y = z then (1 : ℚ) else 0) := by
      by_cases h : z = y
      · subst h; simp
      · simp [h, Ne.symm h]
    have heq2 : (if x = y then (1 : ℚ) else 0) = (if y = x then (1 : ℚ) else 0) := by
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    linarith

end WalkBalance

section PrimSolAndTheorem2

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Binary indicator primal solution `indSol S` supported on `S`. -/
def indSol (S : Finset ((V × V) × Finset (Finset V))) : PrimalSol V :=
  fun e p => if (e, p) ∈ S then 1 else 0

/-- Simplification of `pdstInFlow` for `indSol S` when `S ⊆ activeVars I`. -/
theorem pdstInFlow_indSol (I : ReducedDSTInstance V)
    {S : Finset ((V × V) × Finset (Finset V))} (hS : S ⊆ activeVars I) (U : Finset V) (y : V) :
    pdstInFlow I (indSol S) U y =
      ∑ ep ∈ S, if ep.1.2 = y ∧ pairUnion ep.2 = U then (1 : ℚ) else 0 := by
  unfold pdstInFlow indSol
  rw [← Finset.sum_subset hS]
  · refine Finset.sum_congr rfl fun ep hep => by simp [hep]
  · intro ep _ hnot; simp [hnot]

/-- Simplification of `pdstOutFlow` for `indSol S` when `S ⊆ activeVars I`. -/
theorem pdstOutFlow_indSol (I : ReducedDSTInstance V)
    {S : Finset ((V × V) × Finset (Finset V))} (hS : S ⊆ activeVars I) (U : Finset V) (y : V) :
    pdstOutFlow I (indSol S) U y =
      ∑ ep ∈ S, if ep.1.1 = y ∧ U ∈ ep.2 then (1 : ℚ) else 0 := by
  unfold pdstOutFlow indSol
  rw [← Finset.sum_subset hS]
  · refine Finset.sum_congr rfl fun ep hep => by simp [hep]
  · intro ep _ hnot; simp [hnot]

/-- Additivity of `pdstInFlow - pdstOutFlow` over disjoint subsets of `activeVars I`. -/
theorem pdstFlow_diff_union (I : ReducedDSTInstance V)
    {S₁ S₂ : Finset ((V × V) × Finset (Finset V))}
    (h₁ : S₁ ⊆ activeVars I) (h₂ : S₂ ⊆ activeVars I) (hd : Disjoint S₁ S₂)
    (U : Finset V) (y : V) :
    pdstInFlow I (indSol (S₁ ∪ S₂)) U y - pdstOutFlow I (indSol (S₁ ∪ S₂)) U y =
      (pdstInFlow I (indSol S₁) U y - pdstOutFlow I (indSol S₁) U y) +
      (pdstInFlow I (indSol S₂) U y - pdstOutFlow I (indSol S₂) U y) := by
  rw [pdstInFlow_indSol I (Finset.union_subset h₁ h₂),
    pdstOutFlow_indSol I (Finset.union_subset h₁ h₂),
    pdstInFlow_indSol I h₁, pdstOutFlow_indSol I h₁,
    pdstInFlow_indSol I h₂, pdstOutFlow_indSol I h₂,
    Finset.sum_union hd, Finset.sum_union hd]
  ring

/-- Recursive subset-indexed active-variable set produced by repaired `primSol` (`[FR21-E2, E8]`).
Every recursive call operates on strictly smaller disjoint subsets, guaranteeing `{0, 1}`-binary
support and zero cross-branch variable interference. -/
noncomputable def primVars (I : ReducedDSTInstance V) (T' : Finset V) (v : V)
    (hInv : PrimInv I T' v) : Finset ((V × V) × Finset (Finset V)) :=
  if h1 : T'.card = 1 then
    let t := Classical.choose hInv.1
    have ht_mem : t ∈ T' := Classical.choose_spec hInv.1
    let p := Classical.choose (exists_shortest_simple_walk I
      ((mem_reachVerts I.toDSTInstance).mp hInv.2.2.1 t ht_mem))
    p.toFinset.image fun e => (e, mkPair {t} ∅)
  else
    have h2 : 2 ≤ T'.card := by have := Finset.card_pos.mpr hInv.1; omega
    let hex := exists_zLex_minimizer I hInv.2.1 h2 hInv.2.2.1
    let u := Classical.choose hex
    have hex_u := Classical.choose_spec hex
    let T₁ := Classical.choose hex_u.2
    have hT₁_spec := Classical.choose_spec hex_u.2
    have hstep := primInv_minimizer_step I hInv h2 hex_u.1 hT₁_spec.1 hT₁_spec.2.1
      hT₁_spec.2.2.1 hT₁_spec.2.2.2.1 hT₁_spec.2.2.2.2
    let p := Classical.choose (exists_shortest_simple_walk I hT₁_spec.2.2.2.1)
    have hlt1 : T₁.card < T'.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT₁_spec.1, hT₁_spec.2.2.1⟩)
    have hlt2 : (T' \ T₁).card < T'.card :=
      Finset.card_lt_card (Finset.sdiff_ssubset hT₁_spec.1 hT₁_spec.2.1)
    let pathVars : Finset ((V × V) × Finset (Finset V)) :=
      match p with
      | [] => ∅
      | e₁ :: p_rest =>
        insert (e₁, mkPair T₁ (T' \ T₁)) (p_rest.toFinset.image fun e => (e, mkPair T' ∅))
    pathVars ∪ (primVars I T₁ u hstep.2.2.1 ∪ primVars I (T' \ T₁) u hstep.2.2.2)
termination_by T'.card
decreasing_by
  · exact hlt1
  · exact hlt2

/-- Complete inductive specification of `primVars I T' v hInv`:
1. All variables lie in `activeVars I`;
2. Every variable's `pairUnion` is a nonempty subset of `T'`;
3. Every variable satisfies complementary slackness (`dualCoeff = w`);
4. Terminal outgoing edges `(t, w_t)` with `mkPair {t} ∅` belong to `S` iff `t ∈ T'`;
5. Every variable starting at a terminal `t ∈ I.T` carries pair `mkPair {t} ∅`;
6. At every non-terminal vertex `y ∉ I.T` and nonempty `U ⊆ I.T`,
   `inFlow(U, y) - outFlow(U, y) = if U = T' ∧ y = v then 1 else 0`. -/
theorem primVars_spec (I : ReducedDSTInstance V) :
    ∀ (T' : Finset V) (v : V) (hInv : PrimInv I T' v),
      let S := primVars I T' v hInv
      S ⊆ activeVars I ∧
      (∀ ep ∈ S, pairUnion ep.2 ⊆ T' ∧ (pairUnion ep.2).Nonempty) ∧
      (∀ ep ∈ S, dualCoeff I (zDual I) ep.1 ep.2 = I.w ep.1) ∧
      (∀ t ∈ I.T, ∀ e ∈ I.G.outEdges t, (e, mkPair {t} ∅) ∈ S ↔ t ∈ T') ∧
      (∀ ep ∈ S, ep.1.1 ∈ I.T → ep.2 = mkPair {ep.1.1} ∅) ∧
      (∀ U ⊆ I.T, U.Nonempty → ∀ y : V, y ∉ I.T →
        pdstInFlow I (indSol S) U y - pdstOutFlow I (indSol S) U y =
          if U = T' ∧ y = v then 1 else 0) := by
  intro T'
  induction hn : T'.card using Nat.strongRecOn generalizing T' with
  | ind n ih =>
    intro v hInv
    by_cases h1 : T'.card = 1
    · -- Base case: `T' = {t}`.
      let t := Classical.choose hInv.1
      have ht_mem : t ∈ T' := Classical.choose_spec hInv.1
      have hT'_eq : T' = {t} := by
        obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp h1
        have : t = t₀ := Finset.mem_singleton.mp (ht₀ ▸ ht_mem)
        exact this ▸ ht₀
      have htT : t ∈ I.T := hInv.2.1 ht_mem
      let hex_w := exists_shortest_simple_walk I
        ((mem_reachVerts I.toDSTInstance).mp hInv.2.2.1 t ht_mem)
      let p := Classical.choose hex_w
      have hp_spec := Classical.choose_spec hex_w
      have hS_eq : primVars I T' v hInv = p.toFinset.image fun e => (e, mkPair {t} ∅) := by
        rw [primVars]; split_ifs; rfl
      dsimp only; rw [hS_eq]
      have htight := lemma7_tight_singleton I htT hp_spec.1 hp_spec.2.2
      have hpair_mem : mkPair {t} ∅ ∈ unorderedPairs I.T :=
        mem_unorderedPairs.mpr ⟨{t}, ∅, Finset.singleton_subset_iff.mpr htT, Finset.empty_subset _,
          Finset.disjoint_empty_right _, by simp, rfl⟩
      have hsub_act : (p.toFinset.image fun e => (e, mkPair {t} ∅)) ⊆ activeVars I := by
        intro ep hep
        obtain ⟨e, he_fin, rfl⟩ := Finset.mem_image.mp hep
        have he_p : e ∈ p := List.mem_toFinset.mp he_fin
        have heE : e ∈ I.G.edges := hp_spec.1.edge_mem e he_p
        have he1R : e.1 ∈ reachVerts I.toDSTInstance {t} := (htight e he_p).1
        simp only [activeVars, Finset.mem_filter, Finset.mem_product, pairUnion_mkPair,
          Finset.union_empty]
        refine ⟨⟨heE, hpair_mem⟩, ?_⟩
        by_cases he1T : e.1 ∈ I.T
        · exact Or.inr ⟨he1T, reachVerts_edge_snd I.toDSTInstance heE he1R⟩
        · exact Or.inl ⟨he1T, he1R⟩
      have hterm_edge : ∀ e ∈ p, e.1 ∈ I.T → e.1 = t := by
        intro e he_p he1T
        obtain ⟨p₁, _, _, hp₁, _⟩ := hp_spec.1.split_at_edge he_p
        exact (I.eq_of_reachable_term he1T ⟨p₁, hp₁⟩).symm
      refine ⟨hsub_act, ?_, ?_, ?_, ?_, ?_⟩
      · intro ep hep
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hep
        rw [pairUnion_mkPair, Finset.union_empty, hT'_eq]
        exact ⟨Finset.Subset.rfl, Finset.singleton_nonempty t⟩
      · intro ep hep
        obtain ⟨e, he_fin, rfl⟩ := Finset.mem_image.mp hep
        exact (htight e (List.mem_toFinset.mp he_fin)).2
      · intro t' ht' e he_out
        have ht'_eq_iff : t' ∈ T' ↔ t' = t := by rw [hT'_eq, Finset.mem_singleton]
        rw [ht'_eq_iff]
        constructor
        · intro hmem
          obtain ⟨e₀, he₀_fin, heq⟩ := Finset.mem_image.mp hmem
          have he_eq : e₀ = e := congrArg Prod.fst heq
          subst he_eq
          have he1 : e₀.1 = t' := (mem_outEdgesOf.mp he_out).2
          exact he1 ▸ hterm_edge e₀ (List.mem_toFinset.mp he₀_fin) (he1 ▸ ht')
        · rintro rfl
          have hne_tv : t ≠ v := fun h => hInv.2.2.2.1 (h ▸ htT)
          have hp_walk : IsWalk I.G.edges t v p := hp_spec.1
          cases hp_cases : p with
          | nil => exact absurd (isWalk_nil_eq (hp_cases ▸ hp_walk)) hne_tv
          | cons e₁ r₁ =>
            obtain ⟨he1_fst, he1E, _⟩ := isWalk_cons_inv (hp_cases ▸ hp_walk)
            obtain ⟨w₀, _, huniq⟩ := I.exists_unique_term_out htT
            have he_eq_w : e = (t, w₀) := Prod.ext (mem_outEdgesOf.mp he_out).2
              (huniq e.2 (by
                have hm := mem_outEdgesOf.mp he_out
                rcases e with ⟨a, c⟩; dsimp only at hm ⊢; rw [← hm.2]; exact hm.1))
            have he1_eq_w : e₁ = (t, w₀) := Prod.ext he1_fst
              (huniq e₁.2 (by rcases e₁ with ⟨a, c⟩; dsimp only at he1_fst ⊢; rw [← he1_fst]; exact he1E))
            refine Finset.mem_image.mpr ⟨e₁, ?_, ?_⟩
            · simp
            · rw [he_eq_w, he1_eq_w]
      · intro ep hep he1T
        obtain ⟨e, he_fin, rfl⟩ := Finset.mem_image.mp hep
        have ht_eq := hterm_edge e (List.mem_toFinset.mp he_fin) he1T
        rw [ht_eq]
      · intro U _ hUne y hyT
        rw [pdstInFlow_indSol I hsub_act, pdstOutFlow_indSol I hsub_act]
        have hinj : Function.Injective (fun e : V × V => (e, mkPair {t} ∅)) :=
          fun _ _ h => congrArg Prod.fst h
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_image (fun _ _ _ _ h => hinj h)]
        by_cases hUt : U = {t}
        · subst hUt
          have hmem_pair : ({t} : Finset V) ∈ mkPair {t} ∅ := by simp [mkPair]
          have hpu : pairUnion (mkPair {t} ∅) = {t} := by rw [pairUnion_mkPair, Finset.union_empty]
          simp only [hpu, hmem_pair, and_true, hT'_eq, true_and]
          have hbal := simple_walk_flow_balance hp_spec.1 hp_spec.2.1 y
          have hy_ne_t : y ≠ t := fun h => hyT (h ▸ htT)
          simp only [hy_ne_t, ↓reduceIte, sub_zero] at hbal
          exact hbal
        · have hnot_mem : U ∉ mkPair {t} ∅ := by
            simp only [mkPair, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hUt, hUne.ne_empty⟩
          have hUT' : U ≠ T' := hT'_eq ▸ hUt
          simp [hnot_mem, hUT', Ne.symm hUt]
    · -- Recursive case: `2 ≤ T'.card`.
      have h2 : 2 ≤ T'.card := by have := Finset.card_pos.mpr hInv.1; omega
      let hex := exists_zLex_minimizer I hInv.2.1 h2 hInv.2.2.1
      let u := Classical.choose hex
      have hex_u := Classical.choose_spec hex
      let T₁ := Classical.choose hex_u.2
      have hT₁_spec := Classical.choose_spec hex_u.2
      let T₂ := T' \ T₁
      have hstep := primInv_minimizer_step I hInv h2 hex_u.1 hT₁_spec.1 hT₁_spec.2.1
        hT₁_spec.2.2.1 hT₁_spec.2.2.2.1 hT₁_spec.2.2.2.2
      let hex_p := exists_shortest_simple_walk I hT₁_spec.2.2.2.1
      let p := Classical.choose hex_p
      have hp_spec := Classical.choose_spec hex_p
      have hlt1 : T₁.card < n := hn ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hT₁_spec.1, hT₁_spec.2.2.1⟩)
      have hlt2 : T₂.card < n := hn ▸ Finset.card_lt_card
        (Finset.sdiff_ssubset hT₁_spec.1 hT₁_spec.2.1)
      have hS1 := ih T₁.card hlt1 T₁ rfl u hstep.2.2.1
      have hS2 := ih T₂.card hlt2 T₂ rfl u hstep.2.2.2
      let S₁ := primVars I T₁ u hstep.2.2.1
      let S₂ := primVars I T₂ u hstep.2.2.2
      have hT1_sub : T₁ ⊆ T' := hT₁_spec.1
      have hT1_ne : T₁.Nonempty := hT₁_spec.2.1
      have hT1_neq : T₁ ≠ T' := hT₁_spec.2.2.1
      have hp_walk : IsWalk I.G.edges u v p := hp_spec.1
      have hp_nd : (walkVertices u p).Nodup := hp_spec.2.1
      have hp_wt : walkWeightLex I p = distW I u v := hp_spec.2.2
      have hp_ne : p ≠ [] := fun h => hstep.1 (isWalk_nil_eq (h ▸ hp_walk))
      cases hp_cases : p with
      | nil => exact absurd hp_cases hp_ne
      | cons e₁ p_rest =>
        obtain ⟨he1_fst, he1E, hpr⟩ := isWalk_cons_inv (hp_cases ▸ hp_walk)
        rcases e₁ with ⟨u', w₁⟩
        dsimp only at he1_fst he1E hpr
        subst u'
        have hnd_p : (walkVertices u ((u, w₁) :: p_rest)).Nodup := hp_cases ▸ hp_nd
        have hnd_rest : (walkVertices w₁ p_rest).Nodup :=
          (List.nodup_cons.mp (by simpa [walkVertices] using hnd_p)).2
        have htight := lemma7_tight_composite I hInv.2.1 h2 hex_u.1 hstep.2.1 hT1_sub
          hT1_ne hT1_neq he1E hpr (hp_cases ▸ hp_wt) hT₁_spec.2.2.2.2
        let pathVars : Finset ((V × V) × Finset (Finset V)) :=
          insert ((u, w₁), mkPair T₁ T₂) (p_rest.toFinset.image fun e => (e, mkPair T' ∅))
        have hS_eq : primVars I T' v hInv = pathVars ∪ (S₁ ∪ S₂) := by
          rw [primVars]
          simp only [h1, ↓reduceDIte]
          change (match p with | [] => ∅ | e₁ :: p_rest => _) ∪ _ = _
          rw [hp_cases]
        dsimp only; rw [hS_eq]
        have hunion12 : T₁ ∪ T₂ = T' := Finset.union_sdiff_of_subset hT1_sub
        have hdisj12 : Disjoint T₁ T₂ := Finset.disjoint_sdiff
        have hne2 : T₂.Nonempty := hstep.2.2.2.1
        have hpair12_mem : mkPair T₁ T₂ ∈ unorderedPairs I.T :=
          mem_unorderedPairs.mpr ⟨T₁, T₂, hT1_sub.trans hInv.2.1,
            Finset.sdiff_subset.trans hInv.2.1, hdisj12, hunion12.symm ▸ hInv.1, rfl⟩
        have hpairT_mem : mkPair T' ∅ ∈ unorderedPairs I.T :=
          mem_unorderedPairs.mpr ⟨T', ∅, hInv.2.1, Finset.empty_subset _,
            Finset.disjoint_empty_right _, by simp [hInv.1], rfl⟩
        have hfirst_act : ((u, w₁), mkPair T₁ T₂) ∈ activeVars I := by
          simp only [activeVars, Finset.mem_filter, Finset.mem_product, pairUnion_mkPair, hunion12]
          exact ⟨⟨he1E, hpair12_mem⟩, Or.inl ⟨hstep.2.1, hex_u.1⟩⟩
        have hrest_act : (p_rest.toFinset.image fun e => (e, mkPair T' ∅)) ⊆ activeVars I := by
          intro ep hep
          obtain ⟨e, he_fin, rfl⟩ := Finset.mem_image.mp hep
          have he_p : e ∈ p_rest := List.mem_toFinset.mp he_fin
          have ht_e := htight.2 e he_p
          simp only [activeVars, Finset.mem_filter, Finset.mem_product, pairUnion_mkPair,
            Finset.union_empty]
          exact ⟨⟨hpr.edge_mem e he_p, hpairT_mem⟩, Or.inl ⟨ht_e.1, ht_e.2.1⟩⟩
        have hpath_act : pathVars ⊆ activeVars I := Finset.insert_subset hfirst_act hrest_act
        have hpath_pu : ∀ ep ∈ pathVars, pairUnion ep.2 = T' := by
          intro ep hep
          rcases Finset.mem_insert.mp hep with rfl | hmem
          · rw [pairUnion_mkPair, hunion12]
          · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hmem
            rw [pairUnion_mkPair, Finset.union_empty]
        have hdisj_S1_S2 : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro ep h1m h2m
          obtain ⟨t, ht⟩ := (hS1.2.1 ep h1m).2
          exact Finset.disjoint_left.mp hdisj12 ((hS1.2.1 ep h1m).1 ht) ((hS2.2.1 ep h2m).1 ht)
        have hdisj_path_S12 : Disjoint pathVars (S₁ ∪ S₂) := by
          rw [Finset.disjoint_left]
          intro ep hpm h12m
          have hpu : pairUnion ep.2 = T' := hpath_pu ep hpm
          rcases Finset.mem_union.mp h12m with h1m | h2m
          · exact hT1_neq (Finset.Subset.antisymm hT1_sub (hpu ▸ (hS1.2.1 ep h1m).1))
          · have hsub : T' ⊆ T₂ := hpu ▸ (hS2.2.1 ep h2m).1
            obtain ⟨t, ht⟩ := hT1_ne
            exact (Finset.mem_sdiff.mp (hsub (hT1_sub ht))).2 ht
        have hfirst_not_rest : ((u, w₁), mkPair T₁ T₂) ∉
            (p_rest.toFinset.image fun e => (e, mkPair T' ∅)) := by
          intro hmem
          obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hmem
          have hp_eq : mkPair T' ∅ = mkPair T₁ T₂ := congrArg Prod.snd heq
          have h0 : (∅ : Finset V) ∈ mkPair T₁ T₂ := hp_eq ▸ by simp [mkPair]
          simp only [mkPair, Finset.mem_insert, Finset.mem_singleton] at h0
          rcases h0 with h01 | h02
          · exact hT1_ne.ne_empty h01.symm
          · exact hne2.ne_empty h02.symm
        have hpath_no_term : ∀ ep ∈ pathVars, ep.1.1 ∉ I.T := by
          intro ep hep
          rcases Finset.mem_insert.mp hep with rfl | hmem
          · exact hstep.2.1
          · obtain ⟨e, he_fin, rfl⟩ := Finset.mem_image.mp hmem
            exact (htight.2 e (List.mem_toFinset.mp he_fin)).1
        refine ⟨Finset.union_subset hpath_act (Finset.union_subset hS1.1 hS2.1), ?_, ?_, ?_, ?_, ?_⟩
        · intro ep hep
          rcases Finset.mem_union.mp hep with hpm | h12m
          · rw [hpath_pu ep hpm]; exact ⟨Finset.Subset.rfl, hInv.1⟩
          · rcases Finset.mem_union.mp h12m with h1m | h2m
            · exact ⟨(hS1.2.1 ep h1m).1.trans hT1_sub, (hS1.2.1 ep h1m).2⟩
            · exact ⟨(hS2.2.1 ep h2m).1.trans Finset.sdiff_subset, (hS2.2.1 ep h2m).2⟩
        · intro ep hep
          rcases Finset.mem_union.mp hep with hpm | h12m
          · rcases Finset.mem_insert.mp hpm with rfl | hmem
            · exact htight.1
            · obtain ⟨e, he_fin, rfl⟩ := Finset.mem_image.mp hmem
              exact (htight.2 e (List.mem_toFinset.mp he_fin)).2.2
          · rcases Finset.mem_union.mp h12m with h1m | h2m
            · exact hS1.2.2.1 ep h1m
            · exact hS2.2.2.1 ep h2m
        · intro t ht e he_out
          have hnot_path : (e, mkPair {t} ∅) ∉ pathVars := fun hmem =>
            hpath_no_term _ hmem ((mem_outEdgesOf.mp he_out).2.symm ▸ ht)
          rw [Finset.mem_union, Finset.mem_union, hS1.2.2.2.1 t ht e he_out,
            hS2.2.2.2.1 t ht e he_out]
          simp only [hnot_path, false_or]
          rw [← Finset.mem_union, hunion12]
        · intro ep hep he1T
          rcases Finset.mem_union.mp hep with hpm | h12m
          · exact absurd he1T (hpath_no_term ep hpm)
          · rcases Finset.mem_union.mp h12m with h1m | h2m
            · exact hS1.2.2.2.2.1 ep h1m he1T
            · exact hS2.2.2.2.2.1 ep h2m he1T
        · intro U hU hUne y hyT
          rw [pdstFlow_diff_union I hpath_act (Finset.union_subset hS1.1 hS2.1) hdisj_path_S12,
            pdstFlow_diff_union I hS1.1 hS2.1 hdisj_S1_S2,
            hS1.2.2.2.2.2 U hU hUne y hyT, hS2.2.2.2.2.2 U hU hUne y hyT]
          have hpath_net :
              pdstInFlow I (indSol pathVars) U y - pdstOutFlow I (indSol pathVars) U y =
                (if U = T' ∧ y = v then (1 : ℚ) else 0) -
                (if U = T₁ ∧ y = u then (1 : ℚ) else 0) -
                (if U = T₂ ∧ y = u then (1 : ℚ) else 0) := by
            rw [pdstInFlow_indSol I hpath_act, pdstOutFlow_indSol I hpath_act]
            dsimp only [pathVars]
            rw [Finset.sum_insert hfirst_not_rest, Finset.sum_insert hfirst_not_rest]
            have hinj : Function.Injective (fun e : V × V => (e, mkPair T' ∅)) :=
              fun _ _ h => congrArg Prod.fst h
            rw [Finset.sum_image (fun _ _ _ _ h => hinj h),
              Finset.sum_image (fun _ _ _ _ h => hinj h)]
            have hpu12 : pairUnion (mkPair T₁ T₂) = T' := by rw [pairUnion_mkPair, hunion12]
            have hpuT : pairUnion (mkPair T' ∅) = T' := by rw [pairUnion_mkPair, Finset.union_empty]
            have hU_mem12 : (U ∈ mkPair T₁ T₂) ↔ (U = T₁ ∨ U = T₂) := by simp [mkPair]
            have hU_memT : (U ∈ mkPair T' ∅) ↔ U = T' := by
              simp only [mkPair, Finset.mem_insert, Finset.mem_singleton, or_iff_left_iff_imp]
              intro h0; exact absurd h0 hUne.ne_empty
            have hT2_ne_T' : T₂ ≠ T' := fun h => by
              obtain ⟨t, ht⟩ := hT1_ne
              exact (Finset.mem_sdiff.mp (h.symm ▸ hT1_sub ht)).2 ht
            have hT1_ne_T2 : T₁ ≠ T₂ := fun h => by
              obtain ⟨t, ht⟩ := hT1_ne
              exact (Finset.mem_sdiff.mp (h ▸ ht)).2 ht
            by_cases hUT' : U = T'
            · subst U
              have hnot12 : T' ∉ mkPair T₁ T₂ := by
                rw [hU_mem12]; exact not_or.mpr ⟨hT1_neq.symm, hT2_ne_T'.symm⟩
              have hbal := simple_walk_flow_balance hpr hnd_rest y
              have hwy : (if w₁ = y then (1 : ℚ) else 0) = (if y = w₁ then (1 : ℚ) else 0) := by
                by_cases h : w₁ = y
                · subst h; simp
                · simp [h, Ne.symm h]
              simp only [hpu12, hpuT, hnot12, hU_memT, and_true, true_and, and_false, ↓reduceIte,
                hT1_neq.symm, hT2_ne_T'.symm, false_and, sub_zero]
              linarith
            · have hnotT : U ∉ mkPair T' ∅ := by rw [hU_memT]; exact hUT'
              have hzero_in : (∑ e ∈ p_rest.toFinset,
                  if e.2 = y ∧ pairUnion (mkPair T' ∅) = U then (1 : ℚ) else 0) = 0 :=
                Finset.sum_eq_zero fun _ _ => by simp [hpuT, Ne.symm hUT']
              have hzero_out : (∑ e ∈ p_rest.toFinset,
                  if e.1 = y ∧ U ∈ mkPair T' ∅ then (1 : ℚ) else 0) = 0 :=
                Finset.sum_eq_zero fun _ _ => by simp [hnotT]
              rw [hzero_in, hzero_out, add_zero, add_zero]
              have hpu12_ne : pairUnion (mkPair T₁ T₂) ≠ U := by rw [hpu12]; exact Ne.symm hUT'
              simp only [hpu12_ne, and_false, ↓reduceIte, hUT', false_and, zero_sub]
              by_cases hU1 : U = T₁
              · subst U
                by_cases hyu : y = u
                · subst y; simp [mkPair, hT1_ne_T2]
                · have huy : u ≠ y := Ne.symm hyu
                  simp [huy, hyu, hT1_ne_T2]
              · by_cases hU2 : U = T₂
                · subst U
                  by_cases hyu : y = u
                  · subst y; simp [mkPair, hU1]
                  · have huy : u ≠ y := Ne.symm hyu
                    simp [huy, hyu, hU1]
                · have hnot12 : U ∉ mkPair T₁ T₂ := by rw [hU_mem12]; exact not_or.mpr ⟨hU1, hU2⟩
                  simp [hnot12, hU1, hU2]
          rw [hpath_net]; ring

/-- Primal `{0, 1}`-binary solution `primSol I hroot` constructed by repaired `primSol`
(`[FR21-E2, E8]`). -/
noncomputable def primSol (I : ReducedDSTInstance V)
    (hroot : I.r ∈ reachVerts I.toDSTInstance I.T) : PrimalSol V :=
  indSol (primVars I I.T I.r (primInv_root I hroot))

/-- **Repaired Lemma 8 (Feldmann & Rai, IPEC 2021, `[FR21-E2, E8]`):**
Whenever `I.r ∈ reachVerts I I.T`, `primSol I hroot` is a `{0, 1}`-binary feasible `(PDST)`
solution satisfying exact complementary slackness with `zDual I`. -/
theorem lemma8_primSol_feasible (I : ReducedDSTInstance V)
    (hroot : I.r ∈ reachVerts I.toDSTInstance I.T) :
    IsBinaryPDST I (primSol I hroot) ∧
    ∀ ep ∈ activeVars I, primSol I hroot ep.1 ep.2 ≠ 0 →
      dualCoeff I (zDual I) ep.1 ep.2 = I.w ep.1 := by
  have hspec := primVars_spec I I.T I.r (primInv_root I hroot)
  set S := primVars I I.T I.r (primInv_root I hroot)
  have hroot_out0 : ∀ U : Finset V, pdstOutFlow I (indSol S) U I.r = 0 := fun U => by
    rw [pdstOutFlow_indSol I hspec.1]
    refine Finset.sum_eq_zero fun ep hep => ?_
    have heE : ep.1 ∈ I.G.edges := (Finset.mem_product.mp (Finset.mem_filter.mp (hspec.1 hep)).1).1
    have hne : ep.1.1 ≠ I.r := I.ne_root_of_edge_fst heE
    simp [hne]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · -- Constraint (1): Steiner flow conservation.
    intro T' hT' hne v _ hvT hvr
    have hbal := hspec.2.2.2.2.2 T' hT' hne v hvT
    simp only [hvr, and_false, ↓reduceIte] at hbal
    change pdstInFlow I (indSol S) T' v = pdstOutFlow I (indSol S) T' v
    linarith
  · -- Constraint (2): terminal singleton outgoing flow = 1.
    intro t ht e he
    have hmem : (e, mkPair {t} ∅) ∈ S := (hspec.2.2.2.1 t ht e he).mpr ht
    change indSol S e (mkPair {t} ∅) = 1
    simp [indSol, hmem]
  · -- Constraint (3): terminal non-singleton outgoing flow = 0.
    intro t ht T' _ _ hne_sing
    unfold pdstTermFlow
    refine Finset.sum_eq_zero fun ep _ => ?_
    change (if ep.1.1 = t ∧ pairUnion ep.2 = T' then indSol S ep.1 ep.2 else 0) = 0
    by_cases hcond : ep.1.1 = t ∧ pairUnion ep.2 = T'
    · by_cases hmem : ep ∈ S
      · have hpair := hspec.2.2.2.2.1 ep hmem (hcond.1.symm ▸ ht)
        have hpu : pairUnion ep.2 = {t} := by
          rw [hpair, hcond.1, pairUnion_mkPair, Finset.union_empty]
        exact absurd (hcond.2.symm.trans hpu) hne_sing
      · simp [hcond, indSol, hmem]
    · simp [hcond]
  · -- Constraint (4): root incoming flow for `I.T` = 1.
    have hbal := hspec.2.2.2.2.2 I.T Finset.Subset.rfl I.T_nonempty I.r I.r_not_mem_T
    rw [hroot_out0 I.T] at hbal
    simpa [primSol] using hbal
  · -- Constraint (5): root incoming flow for `T' ≠ I.T` = 0.
    intro T' hT' hne hneT
    have hbal := hspec.2.2.2.2.2 T' hT' hne I.r I.r_not_mem_T
    rw [hroot_out0 T'] at hbal
    simpa [primSol, hneT] using hbal
  · -- Constraint (6): nonnegativity.
    intro ep _
    dsimp only [primSol, indSol]; split_ifs <;> norm_num
  · -- Binary `{0, 1}`.
    intro ep _
    dsimp only [primSol, indSol]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · -- Complementary slackness.
    intro ep _ hne0
    have hmem : ep ∈ S := by
      by_contra hnot
      apply hne0
      change indSol S ep.1 ep.2 = 0
      simp [indSol, hnot]
    exact hspec.2.2.1 ep hmem

/-- Feasibility of `(PDST)` implies the root `I.r` is reachable from every terminal. -/
theorem isPDSTFeasible_imp_root_reachable {I : ReducedDSTInstance V} {x : PrimalSol V}
    (hx : IsPDSTFeasible I x) : I.r ∈ reachVerts I.toDSTInstance I.T := by
  by_contra hnot
  have hzero : pdstInFlow I x I.T I.r = 0 := by
    unfold pdstInFlow
    refine Finset.sum_eq_zero fun ep hep => ?_
    by_cases hcond : ep.1.2 = I.r ∧ pairUnion ep.2 = I.T
    · have hr := activeVars_snd_mem_reachVerts hep
      rw [hcond.1, hcond.2] at hr
      exact absurd hr hnot
    · simp [hcond]
  linarith [hx.2.2.2.1]

/-- **Theorem 2 (Feldmann & Rai, IPEC 2021 — Primal-Dual Integrality & Size of `(PDST)`):**
For any `ReducedDSTInstance V` with nonnegative rational edge weights `w : E → ℚ ≥ 0` and
reachable root `I.r ∈ R_T`:
1. `(PDST)` attains its exact rational minimum at a `{0, 1}`-binary feasible solution `x*`,
   certified by the dual-feasible solution `z* = zDual I` with zero duality gap
   `dualObj I z* = primalObj I x*`;
2. Every fractional feasible `(PDST)` solution `x` satisfies `primalObj I x* ≤ primalObj I x`,
   and there exists a DST arborescence `A ⊆ E` with `dstWeight I A ≤ primalObj I x*` (in fact
   matching the exact optimal DST weight);
3. `(PDST)` has at most `((3 ^ |T| - 1) / 2) * |E|` active variables and at most
   `(2 ^ |T| - 1) * |V| + ((3 ^ |T| - 1) / 2) * |E|` total constraints. -/
theorem theorem2_pdst_integrality (I : ReducedDSTInstance V)
    (hroot : I.r ∈ reachVerts I.toDSTInstance I.T) :
    ∃ (xStar : PrimalSol V) (zStar : DualSol V),
      IsBinaryPDST I xStar ∧
      IsPDSTDualFeasible I zStar ∧
      dualObj I zStar = primalObj I xStar ∧
      (∀ x : PrimalSol V, IsPDSTFeasible I x → primalObj I xStar ≤ primalObj I x) ∧
      (∃ A : Finset (V × V), IsDSTSubgraph I.toDSTInstance A ∧
        dstWeight I.toDSTInstance A ≤ primalObj I xStar) ∧
      (activeVars I).card ≤ ((3 ^ I.T.card - 1) / 2) * I.G.edges.card ∧
      (pdstEqConstraints I).card + (activeVars I).card ≤
        (2 ^ I.T.card - 1) * Fintype.card V + ((3 ^ I.T.card - 1) / 2) * I.G.edges.card := by
  have h8 := lemma8_primSol_feasible I hroot
  have h6 := lemma6_dual_feasible I
  have hcs := pdst_complementary_slackness h8.1.1 h6 h8.2
  have hdst := lemma4_pdst_to_dst h8.1.toIntegral (le_refl (primalObj I (primSol I hroot)))
  exact ⟨primSol I hroot, zDual I, h8.1, h6, hcs.1, hcs.2, hdst,
    card_activeVars_le I, pdst_total_constraints_le I⟩

/-- Corollary of Theorem 2 for any feasible `(PDST)` instance without an explicit reachability
premise: existence of any fractional feasible solution implies existence of a `{0, 1}`-binary
globally optimal solution. -/
theorem theorem2_pdst_integrality_of_feasible (I : ReducedDSTInstance V)
    (hfeas : ∃ x : PrimalSol V, IsPDSTFeasible I x) :
    ∃ xStar : PrimalSol V, IsBinaryPDST I xStar ∧
      ∀ x : PrimalSol V, IsPDSTFeasible I x → primalObj I xStar ≤ primalObj I x := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨xStar, _, hbin, _, _, hopt, _, _, _⟩ :=
    theorem2_pdst_integrality I (isPDSTFeasible_imp_root_reachable hx₀)
  exact ⟨xStar, hbin, hopt⟩

/-- **Theorem 2 for General Directed Steiner Tree Instances (via Appendix A Lemma 13):**
For any `DSTInstance V` (`I`) and weight threshold `W : ℚ`, `I` admits a DST subgraph of weight
`≤ W` if and only if the rational LP `(PDST)` on the linear-size degree-3 reduction `reducedOfDST I`
admits a fractional feasible solution of objective `≤ W`, with single-exponential size in `|T|`
and linear size in `|V| + |E|`. -/
theorem theorem2_general_dst_integrality (I : DSTInstance V) (W : ℚ) :
    ((∃ A : Finset (V × V), IsDSTSubgraph I A ∧ dstWeight I A ≤ W) ↔
      ∃ x : PrimalSol (ReducedVert I),
        IsPDSTFeasible (reducedOfDST I) x ∧ primalObj (reducedOfDST I) x ≤ W) ∧
    (reducedOfDST I).T.card = I.T.card ∧
    (activeVars (reducedOfDST I)).card ≤
      ((3 ^ I.T.card - 1) / 2) * (reducedOfDST I).G.edges.card := by
  have h13 := lemma13_degree3_reduction I W
  refine ⟨?_, h13.2.1, h13.2.1 ▸ card_activeVars_le (reducedOfDST I)⟩
  rw [h13.1]
  constructor
  · rintro ⟨A', hA', hW⟩
    obtain ⟨x, hx, hobj⟩ := lemma3_dst_to_pdst hA' hW
    exact ⟨x, hx.1, hobj⟩
  · rintro ⟨x, hx, hobj⟩
    obtain ⟨xStar, hxStar, hopt⟩ := theorem2_pdst_integrality_of_feasible (reducedOfDST I) ⟨x, hx⟩
    exact lemma4_pdst_to_dst hxStar.toIntegral ((hopt x hx).trans hobj)

/-- **Undirected Steiner Tree LP Corollary (Bidirected Reduction):**
Given a symmetric loopless undirected graph `G` with symmetric nonnegative rational edge weights
`w(u, v) = w(v, u) ≥ 0`, terminal set `T` (`2 ≤ |T|`), and root `r ∈ T`, the rational LP `(PDST)`
on the reduced bidirected instance for `(G, T \ {r}, r)` is exact for undirected Steiner trees
(every undirected spanning subgraph connecting `T` orientates into a DST of at most equal weight,
and every fractional `(PDST)` solution of objective `≤ W` yields a spanning edge set connecting
all terminals to `r` of weight `≤ W`). -/
theorem theorem2_undirected_steiner_lp (G : DiGraph V) (w : V × V → ℚ)
    (hw_nn : ∀ e, 0 ≤ w e) (hw_sym : ∀ u v, w (u, v) = w (v, u))
    (hsym : ∀ u v, (u, v) ∈ G.edges ↔ (v, u) ∈ G.edges)
    (T : Finset V) (r : V) (hrT : r ∈ T) (hT2 : 2 ≤ T.card) (W : ℚ) :
    let I : DSTInstance V :=
      { G := G
        T := T.erase r
        r := r
        w := w
        T_nonempty := by
          have : 0 < (T.erase r).card := by rw [Finset.card_erase_of_mem hrT]; omega
          exact Finset.card_pos.mp this
        r_not_mem_T := Finset.notMem_erase r T
        w_nonneg := hw_nn }
    ((∃ A : Finset (V × V), A ⊆ G.edges ∧
        (∀ u ∈ T, ∀ v ∈ T, Reachable (A ∪ A.image Prod.swap) u v) ∧
        (∑ e ∈ A, w e) ≤ W) ↔
      ∃ x : PrimalSol (ReducedVert I),
        IsPDSTFeasible (reducedOfDST I) x ∧ primalObj (reducedOfDST I) x ≤ W) := by
  intro I
  have hgen := (theorem2_general_dst_integrality I W).1
  rw [← hgen]
  constructor
  · rintro ⟨A, hAG, hconn, hAW⟩
    let B : Finset (V × V) := A ∪ A.image Prod.swap
    have hB_dst : IsDSTSubgraph I B := by
      refine ⟨?_, fun t ht => hconn t (Finset.mem_of_mem_erase ht) r hrT⟩
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact hAG h1
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h2
        exact (hsym a b).mp (hAG hab)
    obtain ⟨A', hA'_sub, hA'_min, _⟩ := exists_minimalArborescence I hB_dst
    have hno_anti : ∀ u v : V, (u, v) ∈ A' → (v, u) ∉ A' := by
      intro u v huv hvu
      obtain ⟨t, _, p, hp, hnd, hmem⟩ := minimalArb_edge_on_simple_walk hA'_min huv
      obtain ⟨p₁, p₂, heq, hp₁, hp₂⟩ := hp.split_at_edge hmem
      have hnd_suf : (walkVertices u ((u, v) :: p₂)).Nodup :=
        (List.nodup_append.mp (by rwa [heq, walkVertices_append hp₁] at hnd)).2.1
      have hv_ne_r : v ≠ r := fun h => by
        have hout0 := minimalArb_root_outDeg_zero hA'_min
        have hmem_out : (r, u) ∈ outEdgesOf A' r := mem_outEdgesOf.mpr ⟨h ▸ hvu, rfl⟩
        rw [hout0] at hmem_out; exact Finset.notMem_empty _ hmem_out
      cases hp₂ with
      | nil => exact hv_ne_r rfl
      | @cons _ w' _ r₂ hvw' hr₂ =>
        have hw'_eq : w' = u := by
          have hdeg := minimalArb_outDeg_le_one hA'_min v
          have h1 : (v, w') ∈ outEdgesOf A' v := mem_outEdgesOf.mpr ⟨hvw', rfl⟩
          have h2 : (v, u) ∈ outEdgesOf A' v := mem_outEdgesOf.mpr ⟨hvu, rfl⟩
          exact congrArg Prod.snd (Finset.card_le_one.mp hdeg (v, w') h1 (v, u) h2)
        subst hw'_eq
        simp only [walkVertices, List.nodup_cons, List.mem_cons] at hnd_suf
        exact hnd_suf.1 (Or.inr (by cases r₂ <;> simp [walkVertices]))
    let f : V × V → V × V := fun e => if e ∈ A then e else e.swap
    have hf_mem : ∀ e ∈ A', f e ∈ A := fun e he => by
      dsimp only [f]; split_ifs with h
      · exact h
      · rcases Finset.mem_union.mp (hA'_sub he) with h1 | h2
        · exact absurd h1 h
        · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h2
          simpa using he₀
    have hf_inj : Set.InjOn f (A' : Set (V × V)) := by
      intro e₁ he₁ e₂ he₂ heq
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · exact heq
      · exfalso
        have hswap : e₂.swap ∈ A' := heq ▸ he₁
        exact hno_anti e₂.1 e₂.2 he₂ hswap
      · exfalso
        have hswap : e₁.swap ∈ A' := heq.symm ▸ he₂
        exact hno_anti e₁.1 e₁.2 he₁ hswap
      · exact Prod.swap_injective heq
    have hf_w : ∀ e ∈ A', w (f e) = w e := fun e _ => by
      dsimp only [f]; split_ifs
      · rfl
      · rcases e with ⟨a, b⟩; exact hw_sym b a
    have hle_w : dstWeight I A' ≤ ∑ e ∈ A, w e := by
      calc dstWeight I A'
          = ∑ e ∈ A', w (f e) := Finset.sum_congr rfl fun e he => (hf_w e he).symm
        _ = ∑ e ∈ A'.image f, w e := (Finset.sum_image hf_inj).symm
        _ ≤ ∑ e ∈ A, w e := Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he => by obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he; exact hf_mem e' he')
            (fun e _ _ => hw_nn e)
    exact ⟨A', hA'_min.1, hle_w.trans hAW⟩
  · rintro ⟨A, ⟨hAG, hreach⟩, hAW⟩
    refine ⟨A, hAG, fun u hu v hv => ?_, hAW⟩
    have hreach_sym : ∀ t ∈ T, Reachable (A ∪ A.image Prod.swap) t r := fun t ht => by
      by_cases htr : t = r
      · subst t; exact Reachable.refl r
      · exact (hreach t (Finset.mem_erase.mpr ⟨htr, ht⟩)).mono Finset.subset_union_left
    have hrev : ∀ {a b : V} {p : List (V × V)},
        IsWalk (A ∪ A.image Prod.swap) a b p → Reachable (A ∪ A.image Prod.swap) b a := by
      intro a b p hp
      induction hp with
      | nil _ => exact Reachable.refl _
      | @cons x y _ _ he _ ih =>
        have hback : (y, x) ∈ A ∪ A.image Prod.swap := by
          rcases Finset.mem_union.mp he with h1 | h2
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), h1, rfl⟩)
          · obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp h2
            rcases e₀ with ⟨p₁, p₂⟩
            simp only [Prod.swap, Prod.mk.injEq] at heq
            exact Finset.mem_union_left _ (heq.1 ▸ heq.2 ▸ he₀)
        exact ih.trans (Reachable.edge hback)
    obtain ⟨pv, hpv⟩ := hreach_sym v hv
    exact (hreach_sym u hu).trans (hrev hpv)

end PrimSolAndTheorem2

end PNP.FeldmannRai21PrimalDualIntegralityTheorem

