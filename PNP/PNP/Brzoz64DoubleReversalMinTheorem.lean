/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import PNP.Brzoz64ExtendedRegexDerivCore
import PNP.Brzoz64ACIFinitenessAndDFACore

/-!
# Extended Regex–DFA Equivalence, Brzozowski Double-Reversal Minimization, and Sharpness Witnesses

This module proves the three flagship theorems completing the formalization of Janusz A. Brzozowski,
*Derivatives of Regular Expressions*, *Journal of the ACM* **11**(4):481–494 (October 1964),
`doi:10.1145/321239.321249`, together with Brzozowski's celebrated double-reversal DFA minimization
algorithm (*Canonical regular expressions and minimal state graphs for definite events*, 1962/1964):

1. **Flagship Theorem 1 (`brzoz64_extended_regex_eq_dfa`):** Extended regular expressions with full
   Boolean operators (`∪`, `∩`, `¬`, `·`, `*`) define the exact same class of regular languages as
   finite-state DFAs, proved constructively in both directions via `brzozowskiDFA` and
   McNaughton–Yamada state elimination (`pathRegex`, `dfaToExtRegex`).
2. **Flagship Theorem 2 (`brzoz64_double_reversal_minimization`):** Using computable finite NFAs
   (`FinNFA`), reversal (`revNFA`), and reachable subset determinization (`reachDet`), we prove
   Brzozowski's key lemma (`coaccessible_det_is_minimal` / `coaccessible_revDet_is_minimal`) and
   deduce unconditionally that for every finite NFA/DFA `A`,
   `brzozowskiMinimizeNFA A := reachDet (revNFA (reachDet (revNFA A)).toFinNFA)` accepts `L(A)`,
   is reachable, and is **strictly minimal** (`|Q_min| ≤ |Q'|` for every finite DFA `A'` accepting
   `L(A)`).
3. **Flagship Theorem 3 (`brzoz64_concrete_witnesses_and_sharpness`):**
   - **Sharpness (`raw_deriv_infinite_without_aci`):** Without ACI normalization, raw syntactic
     derivatives of `a*` grow unboundedly (`astSize = 4 + 5 * n`), proving the ACI quotient is
     strictly necessary for finiteness.
   - **Kernel-verified witnesses:** Extended-regex De Morgan equivalence
     `¬(¬r₁ + ¬r₂) ≡ r₁ ∩ r₂`, `(a* ∩ (aa)*) ≡ (aa)*`, exact `brzozowskiDFA` state count `3` for
     `(aa)*`, and `brzozowskiMinimize` collapsing a redundant 4-state even-length DFA to its
     unique minimal 2-state DFA.

## Honest Scope Notes

While `brzozowskiMinimize` is algebraically simple and produces the strictly minimal DFA, its
powerset determinization steps incur `O(2^n)` worst-case blowup (as opposed to Hopcroft's
`O(|Σ| n log n)` partition-refinement algorithm).
-/

set_option autoImplicit false

namespace PNP.Brzoz64DoubleReversalMinTheorem

open PNP.Brzoz64ExtendedRegexDerivCore
open PNP.Brzoz64ACIFinitenessAndDFACore

/-! ## Section 1: Flagship Theorem 1 — Extended Regular Expressions Equal DFAs -/

/-- Right-nested sum of a list of extended regular expressions. -/
def sumList {α : Type} : List (ExtRegex α) → ExtRegex α
  | [] => .zero
  | r :: rs => .add r (sumList rs)

/-- Membership in `(sumList rs).lang` is membership in some element of `rs`. -/
theorem mem_lang_sumList {α : Type} (rs : List (ExtRegex α)) (w : List α) :
    w ∈ (sumList rs).lang ↔ ∃ r ∈ rs, w ∈ r.lang := by
  induction rs with
  | nil => simp [sumList]
  | cons r rs ih => simp [sumList, ih]

/-- Extended regular expression matching all single-letter transitions from `p` to `q` in `M`. -/
def directEdgeRegex {α σ : Type} [DecidableEq σ]
    (M : DFA α σ) (alpha : List α) (p q : σ) : ExtRegex α :=
  sumList ((alpha.filter (fun a => decide (M.step p a = q))).map ExtRegex.char)

/-- Extended regular expression matching paths of length `≤ 1` from `p` to `q` in `M`. -/
def basePathRegex {α σ : Type} [DecidableEq σ]
    (M : DFA α σ) (alpha : List α) (p q : σ) : ExtRegex α :=
  if p = q then .add .one (directEdgeRegex M alpha p q) else directEdgeRegex M alpha p q

/-- McNaughton–Yamada state-elimination regex matching runs from `p` to `q` whose strictly
intermediate states all lie in `allowed`. -/
def pathRegex {α σ : Type} [DecidableEq σ]
    (M : DFA α σ) (alpha : List α) : List σ → σ → σ → ExtRegex α
  | [], p, q => basePathRegex M alpha p q
  | k :: ks, p, q =>
    .add (pathRegex M alpha ks p q)
      (.mul (pathRegex M alpha ks p k)
        (.mul (.star (pathRegex M alpha ks k k)) (pathRegex M alpha ks k q)))

/-- Predicate asserting that `w` drives `M` from `p` to `q` visiting only strictly intermediate
states in `allowed`. -/
def ViaAllowed {α σ : Type} (M : DFA α σ) (allowed : List σ) (p q : σ) (w : List α) : Prop :=
  M.evalFrom p w = q ∧ ∀ u v, w = u ++ v → u ≠ [] → v ≠ [] → M.evalFrom p u ∈ allowed

/-- Helper: `directEdgeRegex` matches exactly single-letter transitions `p —a→ q`. -/
private theorem mem_lang_directEdgeRegex {α σ : Type} [DecidableEq σ]
    (M : DFA α σ) (alpha : List α) (halpha : ∀ a : α, a ∈ alpha) (p q : σ) (w : List α) :
    w ∈ (directEdgeRegex M alpha p q).lang ↔ ∃ a : α, w = [a] ∧ M.step p a = q := by
  rw [directEdgeRegex, mem_lang_sumList]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨a, ⟨_, hstep⟩, rfl⟩, hw⟩
    rw [ExtRegex.lang_char, Set.mem_singleton_iff] at hw
    exact ⟨a, hw, hstep⟩
  · rintro ⟨a, rfl, hstep⟩
    exact ⟨.char a, ⟨a, ⟨halpha a, hstep⟩, rfl⟩, by simp⟩

/-- Helper: `basePathRegex` matches exactly `ViaAllowed M [] p q w`. -/
private theorem mem_lang_basePathRegex {α σ : Type} [DecidableEq σ]
    (M : DFA α σ) (alpha : List α) (halpha : ∀ a : α, a ∈ alpha) (p q : σ) (w : List α) :
    w ∈ (basePathRegex M alpha p q).lang ↔ ViaAllowed M [] p q w := by
  constructor
  · intro hw
    unfold basePathRegex at hw
    split_ifs at hw with hpq
    · subst hpq
      rcases hw with hw1 | hw2
      · rw [ExtRegex.lang_one, Set.mem_singleton_iff] at hw1
        subst hw1
        refine ⟨rfl, fun u v huv hu _ => ?_⟩
        exact absurd (List.append_eq_nil_iff.mp huv.symm).1 hu
      · obtain ⟨a, rfl, hstep⟩ := (mem_lang_directEdgeRegex M alpha halpha p p w).mp hw2
        refine ⟨hstep, fun u v huv hu hv => ?_⟩
        cases u with
        | nil => exact absurd rfl hu
        | cons b u' =>
          cases u' with
          | nil =>
            simp only [List.cons_append, List.nil_append] at huv
            injection huv with _ hv'
            exact absurd hv'.symm hv
          | cons c u'' =>
            have hlen := congr_arg List.length huv
            simp at hlen
    · obtain ⟨a, rfl, hstep⟩ := (mem_lang_directEdgeRegex M alpha halpha p q w).mp hw
      refine ⟨hstep, fun u v huv hu hv => ?_⟩
      cases u with
      | nil => exact absurd rfl hu
      | cons b u' =>
        cases u' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at huv
          injection huv with _ hv'
          exact absurd hv'.symm hv
        | cons c u'' =>
          have hlen := congr_arg List.length huv
          simp at hlen
  · rintro ⟨heval, hmid⟩
    cases w with
    | nil =>
      simp only [DFA.evalFrom_nil] at heval
      subst heval
      simp [basePathRegex]
    | cons a w' =>
      cases w' with
      | nil =>
        simp only [DFA.evalFrom_singleton] at heval
        unfold basePathRegex
        split_ifs
        · exact Or.inr ((mem_lang_directEdgeRegex M alpha halpha p q [a]).mpr ⟨a, rfl, heval⟩)
        · exact (mem_lang_directEdgeRegex M alpha halpha p q [a]).mpr ⟨a, rfl, heval⟩
      | cons b w'' =>
        have hmem := hmid [a] (b :: w'') rfl (by simp) (by simp)
        cases hmem

/-- Helper: splitting a concatenated word `w = u ++ v` into strict prefix `x` and suffix `y`
locates `x` inside `u`, at the boundary `u`, or extending into `v`. -/
private theorem split_append_cases {α : Type} {u v x y : List α}
    (h : u ++ v = x ++ y) :
    (∃ u₂, u = x ++ u₂ ∧ y = u₂ ++ v) ∨ (∃ v₁, x = u ++ v₁ ∧ v = v₁ ++ y) := by
  induction u generalizing x with
  | nil =>
    exact Or.inr ⟨x, rfl, by simpa using h⟩
  | cons a u ih =>
    cases x with
    | nil =>
      exact Or.inl ⟨a :: u, rfl, by simpa using h.symm⟩
    | cons b x' =>
      simp only [List.cons_append] at h
      injection h with hab hrest
      subst hab
      rcases ih hrest with ⟨u₂, rfl, rfl⟩ | ⟨v₁, rfl, rfl⟩
      · exact Or.inl ⟨u₂, rfl, rfl⟩
      · exact Or.inr ⟨v₁, rfl, rfl⟩

/-- Soundness of composing two `ViaAllowed` runs across an intermediate boundary state `k`. -/
private theorem viaAllowed_append {α σ : Type} (M : DFA α σ) (k : σ) (ks : List σ)
    {p q : σ} {u v : List α}
    (hu : ViaAllowed M (k :: ks) p k u) (hv : ViaAllowed M (k :: ks) k q v) :
    ViaAllowed M (k :: ks) p q (u ++ v) := by
  refine ⟨by rw [DFA.evalFrom_of_append, hu.1, hv.1], fun x y hxy hx hy => ?_⟩
  rcases split_append_cases hxy with ⟨u₂, rfl, rfl⟩ | ⟨v₁, rfl, rfl⟩
  · cases u₂ with
    | nil =>
      simp only [List.append_nil] at hu
      rw [hu.1]
      exact List.mem_cons_self
    | cons c u₂' =>
      exact hu.2 x (c :: u₂') rfl hx (by simp)
  · cases v₁ with
    | nil =>
      simp only [List.append_nil]
      rw [hu.1]
      exact List.mem_cons_self
    | cons c v₁' =>
      rw [DFA.evalFrom_of_append, hu.1]
      exact hv.2 (c :: v₁') y rfl (by simp) hy

/-- Soundness of Kleene star of `k → k` loops via `ks`. -/
private theorem viaAllowed_star {α σ : Type} (M : DFA α σ) (k : σ) (ks : List σ)
    {L : List (List α)} (hL : ∀ u ∈ L, ViaAllowed M ks k k u) :
    ViaAllowed M (k :: ks) k k L.flatten := by
  induction L with
  | nil =>
    refine ⟨rfl, fun u v huv hu _ => ?_⟩
    exact absurd (List.append_eq_nil_iff.mp huv.symm).1 hu
  | cons u us ih =>
    have hu : ViaAllowed M (k :: ks) k k u := by
      have h0 := hL u List.mem_cons_self
      exact ⟨h0.1, fun x y hxy hx hy => List.mem_cons_of_mem k (h0.2 x y hxy hx hy)⟩
    have hus := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    exact viaAllowed_append M k ks hu hus

/-- **McNaughton–Yamada State-Elimination Correctness:**
`w ∈ (pathRegex M alpha allowed p q).lang ↔ ViaAllowed M allowed p q w`. -/
theorem mem_lang_pathRegex {α σ : Type} [DecidableEq σ]
    (M : DFA α σ) (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (allowed : List σ) (p q : σ) (w : List α) :
    w ∈ (pathRegex M alpha allowed p q).lang ↔ ViaAllowed M allowed p q w := by
  induction allowed generalizing p q w with
  | nil => exact mem_lang_basePathRegex M alpha halpha p q w
  | cons k ks ih =>
    constructor
    · intro hw
      rcases hw with hw1 | hw2
      · have hks := (ih p q w).mp hw1
        exact ⟨hks.1, fun u v huv hu hv => List.mem_cons_of_mem k (hks.2 u v huv hu hv)⟩
      · obtain ⟨u, hu, rest, hrest, rfl⟩ := hw2
        obtain ⟨m, hm, v, hv, rfl⟩ := hrest
        obtain ⟨S, rfl, hS⟩ := hm
        have hu' : ViaAllowed M (k :: ks) p k u := by
          have h := (ih p k u).mp hu
          exact ⟨h.1, fun x y hxy hx hy => List.mem_cons_of_mem k (h.2 x y hxy hx hy)⟩
        have hm' : ViaAllowed M (k :: ks) k k S.flatten :=
          viaAllowed_star M k ks fun y hy => (ih k k y).mp (hS y hy)
        have hv' : ViaAllowed M (k :: ks) k q v := by
          have h := (ih k q v).mp hv
          exact ⟨h.1, fun x y hxy hx hy => List.mem_cons_of_mem k (h.2 x y hxy hx hy)⟩
        exact viaAllowed_append M k ks hu' (viaAllowed_append M k ks hm' hv')
    · intro hvia
      -- Strong induction on word length `n` with `w.length ≤ n`.
      suffices ∀ (n : Nat) (p : σ) (w : List α), w.length ≤ n →
          ViaAllowed M (k :: ks) p q w → w ∈ (pathRegex M alpha (k :: ks) p q).lang from
        this w.length p w le_rfl hvia
      intro n
      induction n with
      | zero =>
        intro p w hlen hvia'
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hw0
        left
        rw [ih]
        exact ⟨hvia'.1, fun u _ huv hu _ => absurd (List.append_eq_nil_iff.mp huv.symm).1 hu⟩
      | succ n ihn =>
        intro p w hlen hvia'
        by_cases hhit : ∃ m : Nat, 0 < m ∧ m < w.length ∧ M.evalFrom p (w.take m) = k
        · classical
          let m₀ := Nat.find hhit
          have hm₀ : 0 < m₀ ∧ m₀ < w.length ∧ M.evalFrom p (w.take m₀) = k :=
            Nat.find_spec hhit
          let u := w.take m₀
          let v := w.drop m₀
          have huv : u ++ v = w := List.take_append_drop m₀ w
          have hu_ne : u ≠ [] := by
            intro h
            have := congr_arg List.length h
            simp [u, Nat.min_eq_left (le_of_lt hm₀.2.1)] at this
            omega
          have hv_ne : v ≠ [] := by
            intro h
            have := congr_arg List.length h
            simp [v] at this
            omega
          have hu_via : ViaAllowed M ks p k u := by
            refine ⟨hm₀.2.2, fun x y hxy hx hy => ?_⟩
            have hx_len_pos : 0 < x.length := List.length_pos_iff.mpr hx
            have hy_len_pos : 0 < y.length := List.length_pos_iff.mpr hy
            have hu_len : u.length = m₀ := by
              simp [u, Nat.min_eq_left (le_of_lt hm₀.2.1)]
            have hxy_len : x.length + y.length = m₀ := by
              have := congr_arg List.length hxy
              rw [List.length_append, hu_len] at this
              exact this.symm
            have hx_lt_m₀ : x.length < m₀ := by omega
            have hx_eq_take : x = w.take x.length := by
              have h1 : w = x ++ (y ++ v) := by rw [← huv, hxy, List.append_assoc]
              rw [h1, List.take_left]
            have hne_k : M.evalFrom p x ≠ k := by
              intro hEq
              have hnot := Nat.find_min hhit hx_lt_m₀
              exact hnot ⟨hx_len_pos, lt_trans hx_lt_m₀ hm₀.2.1, hx_eq_take ▸ hEq⟩
            have hmem := hvia'.2 x (y ++ v) (by rw [← huv, hxy, List.append_assoc]) hx
              (by intro h; exact hy (List.append_eq_nil_iff.mp h).1)
            rcases List.mem_cons.mp hmem with hEq | hks
            · exact absurd hEq hne_k
            · exact hks
          have hu_lang : u ∈ (pathRegex M alpha ks p k).lang := (ih p k u).mpr hu_via
          have hv_via : ViaAllowed M (k :: ks) k q v := by
            refine ⟨by rw [← hm₀.2.2, ← DFA.evalFrom_of_append, huv, hvia'.1],
              fun x y hxy hx hy => ?_⟩
            have hstep := hvia'.2 (u ++ x) y (by rw [← huv, hxy, List.append_assoc])
              (by intro h; exact hu_ne (List.append_eq_nil_iff.mp h).1) hy
            rwa [DFA.evalFrom_of_append, hm₀.2.2] at hstep
          have hv_len : v.length ≤ n := by
            simp only [v, List.length_drop]
            omega
          have hv_lang : v ∈ (pathRegex M alpha (k :: ks) k q).lang := ihn k v hv_len hv_via
          right
          rcases hv_lang with hv_direct | hv_loop
          · refine ⟨u, hu_lang, v, ⟨[], ⟨[], rfl, fun _ h => by cases h⟩, v, hv_direct, rfl⟩, huv⟩
          · obtain ⟨x, hx, rest, ⟨y, ⟨S, rfl, hS⟩, z, hz, rfl⟩, hvEq⟩ := hv_loop
            refine ⟨u, hu_lang, (x ++ S.flatten) ++ z, ?_, ?_⟩
            · refine ⟨x ++ S.flatten, ⟨x :: S, rfl, ?_⟩, z, hz, rfl⟩
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hx
              · exact hS t ht'
            · rw [List.append_assoc, hvEq, huv]
        · left
          rw [ih]
          refine ⟨hvia'.1, fun u v huv hu hv => ?_⟩
          have hmem := hvia'.2 u v huv hu hv
          rcases List.mem_cons.mp hmem with hEq | hks
          · exfalso
            apply hhit
            refine ⟨u.length, List.length_pos_iff.mpr hu, ?_, ?_⟩
            · have := congr_arg List.length huv
              have hvpos := List.length_pos_iff.mpr hv
              simp at this
              omega
            · rw [huv, List.take_left]
              exact hEq
          · exact hks

/-- Compiles a finite DFA `M` (given complete lists of alphabet symbols, states, and accepting
states) into an equivalent extended regular expression via McNaughton–Yamada elimination. -/
def dfaToExtRegex {α σ : Type} [DecidableEq σ]
    (M : DFA α σ) (alpha : List α) (states accepts : List σ) : ExtRegex α :=
  sumList (accepts.map (fun q => pathRegex M alpha states M.start q))

/-- Correctness of McNaughton–Yamada compilation `dfaToExtRegex`. -/
theorem dfaToExtRegex_lang {α σ : Type} [DecidableEq σ]
    (M : DFA α σ) (alpha : List α) (states accepts : List σ)
    (halpha : ∀ a : α, a ∈ alpha)
    (hstates : ∀ s : σ, s ∈ states)
    (hacc : ∀ s : σ, s ∈ accepts ↔ s ∈ M.accept) :
    (dfaToExtRegex M alpha states accepts).language = M.accepts := by
  ext w
  change w ∈ (dfaToExtRegex M alpha states accepts).lang ↔ w ∈ M.accepts
  rw [dfaToExtRegex, mem_lang_sumList, DFA.mem_accepts]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hw⟩
    have hvia := (mem_lang_pathRegex M alpha halpha states M.start q w).mp hw
    have hev : M.eval w = q := hvia.1
    rw [hev]
    exact (hacc q).mp hq
  · intro hmem
    refine ⟨pathRegex M alpha states M.start (M.eval w),
      ⟨M.eval w, (hacc _).mpr hmem, rfl⟩, ?_⟩
    rw [mem_lang_pathRegex M alpha halpha states M.start (M.eval w) w]
    exact ⟨rfl, fun u _ _ _ _ => hstates _⟩

/-- Constructive forward direction (with `[LinearOrder α]`): every extended regular expression
denotes a regular language, witnessed directly by `brzozowskiDFA r`. -/
theorem extRegex_isRegular_of_linearOrder {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) : r.language.IsRegular := by
  refine ⟨{ q : ExtRegex α // q ∈ reachableDerivs r }, inferInstance, brzozowskiDFA r, ?_⟩
  exact brzozowskiDFA_accepts_eq r

/-- Forward direction over any finite alphabet `[Fintype α] [DecidableEq α]`: every extended
regular expression denotes a regular language. -/
theorem extRegex_isRegular {α : Type} [Fintype α] [DecidableEq α] (r : ExtRegex α) :
    r.language.IsRegular := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let _ : LinearOrder α := LinearOrder.lift' e e.injective
  exact extRegex_isRegular_of_linearOrder r

/-- Backward direction over any finite alphabet `[Fintype α] [DecidableEq α]`: every regular
language is denoted by an extended regular expression. -/
theorem regular_to_extRegex {α : Type} [Fintype α] [DecidableEq α]
    {L : Language α} (hL : L.IsRegular) :
    ∃ r : ExtRegex α, r.language = L := by
  obtain ⟨σ, hfin, M, hM⟩ := hL
  classical
  let _ : Fintype σ := hfin
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let alpha : List α := List.ofFn eα.symm
  let states : List σ := List.ofFn eσ.symm
  let accepts : List σ := states.filter (fun q => decide (q ∈ M.accept))
  refine ⟨dfaToExtRegex M alpha states accepts, ?_⟩
  rw [← hM]
  apply dfaToExtRegex_lang M alpha states accepts
  · intro a
    rw [List.mem_ofFn]
    exact ⟨eα a, eα.symm_apply_apply a⟩
  · intro s
    rw [List.mem_ofFn]
    exact ⟨eσ s, eσ.symm_apply_apply s⟩
  · intro s
    simp only [accepts, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro _
    rw [List.mem_ofFn]
    exact ⟨eσ s, eσ.symm_apply_apply s⟩

/-- **Flagship Theorem 1 (`brzoz64_extended_regex_eq_dfa`):**
Extended regular expressions with full Boolean operators (`∪`, `∩`, `¬`, `·`, `*`) define the
exact same class of regular languages as finite-state DFAs. -/
theorem brzoz64_extended_regex_eq_dfa {α : Type} [Fintype α] [DecidableEq α] (L : Language α) :
    (∃ r : ExtRegex α, r.language = L) ↔ L.IsRegular := by
  constructor
  · rintro ⟨r, rfl⟩
    exact extRegex_isRegular r
  · exact regular_to_extRegex

/-! ## Section 2: Computable Finite NFAs/DFAs, Reversal, and Reachable Subset Determinization -/

/-- Computable finite NFA over alphabet `α` and state type `σ` using `Finset σ`. -/
structure FinNFA (α σ : Type) where
  -- Nondeterministic transition function returning the finite set of successor states.
  step : σ → α → Finset σ
  -- Finite set of initial states.
  start : Finset σ
  -- Finite set of accepting states.
  accept : Finset σ

/-- Computable finite DFA over alphabet `α` and state type `σ` with Boolean acceptance. -/
structure FinDFA (α σ : Type) where
  -- Deterministic transition function.
  step : σ → α → σ
  -- Initial state.
  start : σ
  -- Decidable acceptance predicate.
  accept : σ → Bool

namespace FinNFA

/-- One-step image of a state set `S` on symbol `a`. -/
def stepSet {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) (S : Finset σ) (a : α) : Finset σ :=
  S.biUnion (fun s => N.step s a)

/-- Multi-step evaluation of `FinNFA` from a starting set `S`. -/
def evalFrom {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) : Finset σ → List α → Finset σ
  | S, [] => S
  | S, a :: w => N.evalFrom (N.stepSet S a) w

/-- Language accepted by `N` starting from state set `S`. -/
def acceptsFrom {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) (S : Finset σ) : Language α :=
  { w | (N.evalFrom S w ∩ N.accept).Nonempty }

/-- Language accepted by `N` starting from `N.start`. -/
def accepts {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) : Language α :=
  N.acceptsFrom N.start

/-- Converts a `FinNFA` into Mathlib's `NFA`. -/
def toNFA {α σ : Type} (N : FinNFA α σ) : NFA α σ where
  step q a := (N.step q a : Set σ)
  start := (N.start : Set σ)
  accept := (N.accept : Set σ)

/-- `evalFrom` over concatenated words composes sequentially. -/
theorem evalFrom_append {α σ : Type} [DecidableEq σ] (N : FinNFA α σ)
    (S : Finset σ) (u v : List α) :
    N.evalFrom S (u ++ v) = N.evalFrom (N.evalFrom S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih => exact ih (N.stepSet S a)

/-- Membership in `N.evalFrom S w` reduces to existence of a starting state `p ∈ S`. -/
theorem mem_evalFrom_iff {α σ : Type} [DecidableEq σ] (N : FinNFA α σ)
    (S : Finset σ) (w : List α) (q : σ) :
    q ∈ N.evalFrom S w ↔ ∃ p ∈ S, q ∈ N.evalFrom {p} w := by
  induction w generalizing S with
  | nil => simp [evalFrom]
  | cons a w ih =>
    rw [evalFrom, ih (N.stepSet S a)]
    constructor
    · rintro ⟨r, hr, hqr⟩
      obtain ⟨p, hpS, hrp⟩ := Finset.mem_biUnion.mp hr
      refine ⟨p, hpS, ?_⟩
      rw [evalFrom, ih (N.stepSet {p} a)]
      exact ⟨r, by simpa [stepSet] using hrp, hqr⟩
    · rintro ⟨p, hpS, hpq⟩
      rw [evalFrom, ih (N.stepSet {p} a)] at hpq
      obtain ⟨r, hrp, hqr⟩ := hpq
      simp only [stepSet, Finset.singleton_biUnion] at hrp
      exact ⟨r, Finset.mem_biUnion.mpr ⟨p, hpS, hrp⟩, hqr⟩

/-- Membership characterization for `N.accepts`. -/
theorem mem_accepts_iff {α σ : Type} [DecidableEq σ] (N : FinNFA α σ) (w : List α) :
    w ∈ N.accepts ↔ ∃ p ∈ N.start, ∃ q ∈ N.accept, q ∈ N.evalFrom {p} w := by
  change (N.evalFrom N.start w ∩ N.accept).Nonempty ↔ _
  simp only [Finset.Nonempty, Finset.mem_inter]
  constructor
  · rintro ⟨q, hq, hqacc⟩
    obtain ⟨p, hp, hqp⟩ := (mem_evalFrom_iff N N.start w q).mp hq
    exact ⟨p, hp, q, hqacc, hqp⟩
  · rintro ⟨p, hp, q, hqacc, hqp⟩
    exact ⟨q, (mem_evalFrom_iff N N.start w q).mpr ⟨p, hp, hqp⟩, hqacc⟩

end FinNFA

namespace FinDFA

/-- Converts a `FinDFA` into Mathlib's `DFA`. -/
def toDFA {α σ : Type} (M : FinDFA α σ) : DFA α σ where
  step := M.step
  start := M.start
  accept := { q | M.accept q = true }

/-- Multi-step evaluation of `FinDFA` from state `q`. -/
def evalFrom {α σ : Type} (M : FinDFA α σ) (q : σ) (w : List α) : σ :=
  M.toDFA.evalFrom q w

/-- Evaluation of `FinDFA` from `M.start`. -/
def eval {α σ : Type} (M : FinDFA α σ) (w : List α) : σ :=
  M.toDFA.eval w

/-- Language accepted by `M` starting from state `q`. -/
def acceptsFrom {α σ : Type} (M : FinDFA α σ) (q : σ) : Language α :=
  M.toDFA.acceptsFrom q

/-- Language accepted by `M`. -/
def accepts {α σ : Type} (M : FinDFA α σ) : Language α :=
  M.toDFA.accepts

/-- Reachability predicate: every state of `M` is reachable from `M.start`. -/
def IsReachable {α σ : Type} (M : FinDFA α σ) : Prop :=
  ∀ q : σ, ∃ w : List α, M.eval w = q

/-- Converts a `FinDFA` into a `FinNFA` with singleton transitions and start set. -/
def toFinNFA {α σ : Type} [Fintype σ] [DecidableEq σ] (M : FinDFA α σ) : FinNFA α σ where
  step q a := {M.step q a}
  start := {M.start}
  accept := Finset.univ.filter (fun q => M.accept q = true)

/-- Evaluating `M.toFinNFA` from `{p}` yields `{M.evalFrom p w}`. -/
theorem toFinNFA_evalFrom {α σ : Type} [Fintype σ] [DecidableEq σ]
    (M : FinDFA α σ) (p : σ) (w : List α) :
    M.toFinNFA.evalFrom {p} w = {M.evalFrom p w} := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    simp only [FinNFA.evalFrom, FinNFA.stepSet, toFinNFA, Finset.singleton_biUnion]
    exact ih (M.step p a)

/-- `M.toFinNFA` accepts the exact same language as `M`. -/
theorem toFinNFA_accepts {α σ : Type} [Fintype σ] [DecidableEq σ] (M : FinDFA α σ) :
    M.toFinNFA.accepts = M.accepts := by
  ext w
  rw [FinNFA.mem_accepts_iff]
  have hst : M.toFinNFA.start = {M.start} := rfl
  have hacc : M.toFinNFA.accept = Finset.univ.filter (fun q => M.accept q = true) := rfl
  rw [hst, hacc]
  simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, exists_eq_left]
  rw [toFinNFA_evalFrom]
  simp only [Finset.mem_singleton, exists_eq_right]
  rfl

/-- Builds a `FinDFA` from any Mathlib `DFA` with decidable acceptance predicate. -/
def ofDFA {α σ : Type} (M : DFA α σ) [DecidablePred (· ∈ M.accept)] : FinDFA α σ where
  step := M.step
  start := M.start
  accept q := decide (q ∈ M.accept)

/-- `FinDFA.ofDFA M` accepts the exact same language as `M`. -/
theorem ofDFA_accepts {α σ : Type} (M : DFA α σ) [DecidablePred (· ∈ M.accept)] :
    (ofDFA M).accepts = M.accepts := by
  ext w
  simp [accepts, toDFA, ofDFA, DFA.mem_accepts, DFA.eval]

end FinDFA

/-- Reversal of a finite NFA: reverses all transitions and swaps `start` and `accept`. -/
def revNFA {α σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) : FinNFA α σ where
  step q a := Finset.univ.filter (fun p => q ∈ N.step p a)
  start := N.accept
  accept := N.start

/-- Fundamental path-reversal duality for `revNFA`. -/
theorem mem_evalFrom_revNFA_iff {α σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (p q : σ) (w : List α) :
    p ∈ (revNFA N).evalFrom {q} w ↔ q ∈ N.evalFrom {p} w.reverse := by
  induction w generalizing p q with
  | nil => simp [FinNFA.evalFrom, eq_comm]
  | cons a w ih =>
    rw [FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion, FinNFA.mem_evalFrom_iff,
      List.reverse_cons, FinNFA.evalFrom_append]
    constructor
    · rintro ⟨r, hr, hpr⟩
      simp only [revNFA, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hrq := (ih p r).mp hpr
      rw [FinNFA.mem_evalFrom_iff]
      refine ⟨r, hrq, ?_⟩
      simpa [FinNFA.evalFrom, FinNFA.stepSet] using hr
    · intro hq
      rw [FinNFA.mem_evalFrom_iff] at hq
      obtain ⟨r, hrp, hqr⟩ := hq
      simp only [FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion] at hqr
      refine ⟨r, ?_, (ih p r).mpr hrp⟩
      simp [revNFA, hqr]

/-- Reversing an NFA reverses its accepted language. -/
theorem revNFA_accepts {α σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (w : List α) :
    w ∈ (revNFA N).accepts ↔ w.reverse ∈ N.accepts := by
  rw [FinNFA.mem_accepts_iff, FinNFA.mem_accepts_iff]
  simp only [revNFA]
  constructor
  · rintro ⟨q, hq, p, hp, hpq⟩
    exact ⟨p, hp, q, hq, (mem_evalFrom_revNFA_iff N p q w).mp hpq⟩
  · rintro ⟨p, hp, q, hq, hqp⟩
    exact ⟨q, hq, p, hp, (mem_evalFrom_revNFA_iff N p q w).mpr hqp⟩

/-- One step of reachable powerset closure for a `FinNFA`. -/
def detClosureStep {α σ : Type} [Fintype α] [DecidableEq σ]
    (N : FinNFA α σ) (W : Finset (Finset σ)) : Finset (Finset σ) :=
  W ∪ W.biUnion (fun S => Finset.univ.image (fun a => N.stepSet S a))

/-- Exact finite set of powerset states reachable from `N.start` in `N`. -/
def reachStates {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) : Finset (Finset σ) :=
  reachFixpoint (detClosureStep N) (2 ^ Fintype.card σ) {N.start}

/-- `detClosureStep N` is inflationary. -/
theorem subset_detClosureStep {α σ : Type} [Fintype α] [DecidableEq σ]
    (N : FinNFA α σ) (W : Finset (Finset σ)) : W ⊆ detClosureStep N W :=
  Finset.subset_union_left

/-- `N.start ∈ reachStates N`. -/
theorem start_mem_reachStates {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) : N.start ∈ reachStates N :=
  subset_reachFixpoint (detClosureStep N) (subset_detClosureStep N) _ _
    (Finset.mem_singleton_self _)

/-- `reachStates N` is closed under `N.stepSet · a`. -/
theorem stepSet_mem_reachStates {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) {S : Finset σ} (hS : S ∈ reachStates N) (a : α) :
    N.stepSet S a ∈ reachStates N := by
  have hcard : (Finset.univ : Finset (Finset σ)).card ≤ 2 ^ Fintype.card σ := by
    rw [Finset.card_univ, Fintype.card_finset]
  have hfix : detClosureStep N (reachStates N) = reachStates N :=
    (reachFixpoint_spec_ge (detClosureStep N) Finset.univ {N.start} hcard
      (subset_detClosureStep N) (fun _ _ => Finset.subset_univ _)
      (Finset.subset_univ _) (Finset.singleton_nonempty _)).2
  rw [← hfix]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨S, hS, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)

/-- Exact characterization of `reachStates N`: `S ∈ reachStates N ↔ ∃ w, N.evalFrom N.start w = S`. -/
theorem mem_reachStates_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (S : Finset σ) :
    S ∈ reachStates N ↔ ∃ w : List α, N.evalFrom N.start w = S := by
  constructor
  · intro hS
    rw [reachStates, reachFixpoint_eq_iterate] at hS
    suffices ∀ k, ∀ T ∈ (detClosureStep N)^[k] {N.start}, ∃ w : List α, N.evalFrom N.start w = T from
      this _ S hS
    intro k
    induction k with
    | zero =>
      intro T hT
      rw [Function.iterate_zero_apply, Finset.mem_singleton] at hT
      exact ⟨[], hT.symm⟩
    | succ k ih =>
      intro T hT
      rw [Function.iterate_succ_apply'] at hT
      rcases Finset.mem_union.mp hT with h1 | h2
      · exact ih T h1
      · obtain ⟨T₀, hT₀, hT'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hT'
        obtain ⟨w, rfl⟩ := ih T₀ hT₀
        refine ⟨w ++ [a], ?_⟩
        rw [FinNFA.evalFrom_append]
        rfl
  · rintro ⟨w, rfl⟩
    suffices ∀ (u : List α) (T : Finset σ), T ∈ reachStates N →
        N.evalFrom T u ∈ reachStates N from
      this w N.start (start_mem_reachStates N)
    intro u
    induction u with
    | nil => intro T hT; exact hT
    | cons a u ih =>
      intro T hT
      exact ih (N.stepSet T a) (stepSet_mem_reachStates N hT a)

/-- Reachable subset determinization `reachDet N`: trim powerset DFA of `N`. -/
def reachDet {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) :
    FinDFA α { S : Finset σ // S ∈ reachStates N } where
  step S a := ⟨N.stepSet S.1 a, stepSet_mem_reachStates N S.2 a⟩
  start := ⟨N.start, start_mem_reachStates N⟩
  accept S := decide (S.1 ∩ N.accept).Nonempty

/-- Multi-step evaluation of `reachDet N` tracks `N.evalFrom`. -/
theorem reachDet_evalFrom {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (S : { S : Finset σ // S ∈ reachStates N }) (w : List α) :
    ((reachDet N).evalFrom S w).1 = N.evalFrom S.1 w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih => exact ih ((reachDet N).step S a)

/-- Evaluation of `reachDet N` from start tracks `N.evalFrom N.start`. -/
theorem reachDet_eval {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (w : List α) :
    ((reachDet N).eval w).1 = N.evalFrom N.start w :=
  reachDet_evalFrom N (reachDet N).start w

/-- `reachDet N` accepts the exact same language as `N` from every reachable subset state `S`. -/
theorem reachDet_acceptsFrom {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (S : { S : Finset σ // S ∈ reachStates N }) :
    (reachDet N).acceptsFrom S = N.acceptsFrom S.1 := by
  ext w
  change decide (((reachDet N).evalFrom S w).1 ∩ N.accept).Nonempty = true ↔ _
  rw [reachDet_evalFrom, decide_eq_true_eq]
  rfl

/-- `reachDet N` preserves the accepted language of `N`. -/
theorem reachDet_accepts {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) : (reachDet N).accepts = N.accepts :=
  reachDet_acceptsFrom N (reachDet N).start

/-- Every state of `reachDet N` is reachable from its start state. -/
theorem reachDet_reachable {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) : (reachDet N).IsReachable := by
  intro S
  obtain ⟨w, hw⟩ := (mem_reachStates_iff N S.1).mp S.2
  refine ⟨w, Subtype.ext ?_⟩
  rw [reachDet_eval, hw]

/-! ## Section 3: Flagship Theorem 2 — Brzozowski's Double-Reversal Minimization Theorem -/

/-- **Brzozowski's Key Lemma (`coaccessible_det_is_minimal`):**
If `D₁` is a reachable `FinDFA`, then in `reachDet (revNFA D₁.toFinNFA)`, every two states with
the same right language (Myhill–Nerode equivalent) are equal. -/
theorem coaccessible_det_is_minimal {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (D₁ : FinDFA α σ) (hReach : D₁.IsReachable)
    {S₁ S₂ : { S : Finset σ // S ∈ reachStates (revNFA D₁.toFinNFA) }}
    (heq : (reachDet (revNFA D₁.toFinNFA)).acceptsFrom S₁ =
      (reachDet (revNFA D₁.toFinNFA)).acceptsFrom S₂) :
    S₁ = S₂ := by
  apply Subtype.ext
  ext q
  obtain ⟨u, hu⟩ := hReach q
  have hmem : ∀ (S : { S : Finset σ // S ∈ reachStates (revNFA D₁.toFinNFA) }),
      u.reverse ∈ (reachDet (revNFA D₁.toFinNFA)).acceptsFrom S ↔ q ∈ S.1 := by
    intro S
    rw [reachDet_acceptsFrom]
    change ((revNFA D₁.toFinNFA).evalFrom S.1 u.reverse ∩ (revNFA D₁.toFinNFA).accept).Nonempty ↔ _
    have hacc : (revNFA D₁.toFinNFA).accept = {D₁.start} := rfl
    rw [hacc]
    simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right]
    rw [FinNFA.mem_evalFrom_iff]
    constructor
    · rintro ⟨p, hpS, hstart⟩
      have hrev := (mem_evalFrom_revNFA_iff D₁.toFinNFA D₁.start p u.reverse).mp hstart
      rw [List.reverse_reverse, D₁.toFinNFA_evalFrom, Finset.mem_singleton] at hrev
      have hqp : q = p := hu.symm.trans hrev.symm
      rwa [hqp]
    · intro hqS
      refine ⟨q, hqS, (mem_evalFrom_revNFA_iff D₁.toFinNFA D₁.start q u.reverse).mpr ?_⟩
      rw [List.reverse_reverse, D₁.toFinNFA_evalFrom, Finset.mem_singleton]
      exact hu.symm
  rw [← hmem S₁, heq, hmem S₂]

/-- General NFA form of Brzozowski's key lemma: if `N` is deterministic (each transition has size
`≤ 1`), has a singleton start state `N.start = {q₀}`, and every state is reachable from `q₀`, then
every two Myhill–Nerode equivalent states of `reachDet (revNFA N)` are equal. -/
theorem coaccessible_revDet_is_minimal {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) (q₀ : σ)
    (hStart : N.start = {q₀})
    (hDet : ∀ p a, (N.step p a).card ≤ 1)
    (hReach : ∀ q : σ, ∃ u : List α, q ∈ N.evalFrom {q₀} u)
    {S₁ S₂ : { S : Finset σ // S ∈ reachStates (revNFA N) }}
    (heq : (reachDet (revNFA N)).acceptsFrom S₁ = (reachDet (revNFA N)).acceptsFrom S₂) :
    S₁ = S₂ := by
  have hCardLe : ∀ (u : List α) (S : Finset σ), S.card ≤ 1 → (N.evalFrom S u).card ≤ 1 := by
    intro u
    induction u with
    | nil => intro S hS; exact hS
    | cons a u ih =>
      intro S hS
      apply ih
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        simp [FinNFA.stepSet]
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
        simpa [FinNFA.stepSet] using hDet p a
  apply Subtype.ext
  ext q
  obtain ⟨u, hu⟩ := hReach q
  have huniq : ∀ p, p ∈ N.evalFrom {q₀} u → p = q := by
    intro p hp
    have hle := hCardLe u {q₀} (by simp)
    exact Finset.card_le_one.mp hle p hp q hu
  have hmem : ∀ (S : { S : Finset σ // S ∈ reachStates (revNFA N) }),
      u.reverse ∈ (reachDet (revNFA N)).acceptsFrom S ↔ q ∈ S.1 := by
    intro S
    rw [reachDet_acceptsFrom]
    change ((revNFA N).evalFrom S.1 u.reverse ∩ (revNFA N).accept).Nonempty ↔ _
    have hacc : (revNFA N).accept = {q₀} := hStart
    rw [hacc]
    simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right]
    rw [FinNFA.mem_evalFrom_iff]
    constructor
    · rintro ⟨p, hpS, hstart⟩
      have hrev := (mem_evalFrom_revNFA_iff N q₀ p u.reverse).mp hstart
      rw [List.reverse_reverse] at hrev
      rw [← huniq p hrev]
      exact hpS
    · intro hqS
      refine ⟨q, hqS, (mem_evalFrom_revNFA_iff N q₀ q u.reverse).mpr ?_⟩
      rwa [List.reverse_reverse]
  rw [← hmem S₁, heq, hmem S₂]

/-- State type of Brzozowski's double-reversal minimized DFA for a `FinNFA`. -/
abbrev BrzozMinState {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) :=
  { S : Finset { T : Finset σ // T ∈ reachStates (revNFA N) } //
    S ∈ reachStates (revNFA (reachDet (revNFA N)).toFinNFA) }

/-- Brzozowski's double-reversal minimization algorithm for any finite NFA:
`brzozowskiMinimizeNFA N := reachDet (revNFA (reachDet (revNFA N)).toFinNFA)`. -/
def brzozowskiMinimizeNFA {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) : FinDFA α (BrzozMinState N) :=
  reachDet (revNFA (reachDet (revNFA N)).toFinNFA)

/-- Brzozowski's double-reversal minimization algorithm for any finite DFA. -/
def brzozowskiMinimize {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : FinDFA α σ) : FinDFA α (BrzozMinState M.toFinNFA) :=
  brzozowskiMinimizeNFA M.toFinNFA

/-- Computable state count of `brzozowskiMinimize M`. -/
def brzozowskiMinimizeStateCard {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : FinDFA α σ) : Nat :=
  (reachStates (revNFA (reachDet (revNFA M.toFinNFA)).toFinNFA)).card

/-- `brzozowskiMinimizeStateCard M` equals `Fintype.card (BrzozMinState M.toFinNFA)`. -/
theorem brzozowskiMinimizeStateCard_eq {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : FinDFA α σ) :
    brzozowskiMinimizeStateCard M = Fintype.card (BrzozMinState M.toFinNFA) := by
  rw [brzozowskiMinimizeStateCard, Fintype.card_coe]

/-- Language preservation for `brzozowskiMinimizeNFA`. -/
theorem brzozowskiMinimizeNFA_accepts {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) : (brzozowskiMinimizeNFA N).accepts = N.accepts := by
  ext w
  rw [brzozowskiMinimizeNFA, reachDet_accepts, revNFA_accepts, FinDFA.toFinNFA_accepts,
    reachDet_accepts, revNFA_accepts, List.reverse_reverse]

/-- **Flagship Theorem 2 (`brzoz64_double_reversal_minimization`):**
For EVERY finite NFA `N`, `brzozowskiMinimizeNFA N = reachDet (revNFA (reachDet (revNFA N)))`:
1. recognizes the exact same language `N.accepts`,
2. is reachable from its initial state,
3. has pairwise Myhill–Nerode inequivalent states, and
4. is **strictly minimal**: `|Q_min| ≤ |Q'|` for EVERY finite DFA `A'` accepting `N.accepts`. -/
theorem brzoz64_double_reversal_minimization {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) :
    (brzozowskiMinimizeNFA N).accepts = N.accepts ∧
      (brzozowskiMinimizeNFA N).IsReachable ∧
      (∀ s₁ s₂ : BrzozMinState N,
        (brzozowskiMinimizeNFA N).acceptsFrom s₁ = (brzozowskiMinimizeNFA N).acceptsFrom s₂ →
        s₁ = s₂) ∧
      (∀ (τ : Type) [Fintype τ] (A' : DFA α τ),
        A'.accepts = N.accepts → Fintype.card (BrzozMinState N) ≤ Fintype.card τ) := by
  have hAcc : (brzozowskiMinimizeNFA N).accepts = N.accepts := brzozowskiMinimizeNFA_accepts N
  have hReach : (brzozowskiMinimizeNFA N).IsReachable := reachDet_reachable _
  have hMN : ∀ s₁ s₂ : BrzozMinState N,
      (brzozowskiMinimizeNFA N).acceptsFrom s₁ = (brzozowskiMinimizeNFA N).acceptsFrom s₂ →
      s₁ = s₂ := by
    intro s₁ s₂ heq
    exact coaccessible_det_is_minimal (reachDet (revNFA N)) (reachDet_reachable _) heq
  refine ⟨hAcc, hReach, hMN, ?_⟩
  intro τ _ A' hA'
  classical
  let witnessWord : BrzozMinState N → List α := fun s => Classical.choose (hReach s)
  have hwSpec : ∀ s, (brzozowskiMinimizeNFA N).eval (witnessWord s) = s :=
    fun s => Classical.choose_spec (hReach s)
  let f : BrzozMinState N → τ := fun s => A'.eval (witnessWord s)
  have hfInj : Function.Injective f := by
    intro s₁ s₂ hf
    apply hMN s₁ s₂
    ext v
    have hShift : ∀ (s : BrzozMinState N),
        v ∈ (brzozowskiMinimizeNFA N).acceptsFrom s ↔
          witnessWord s ++ v ∈ (brzozowskiMinimizeNFA N).accepts := by
      intro s
      have h0 : v ∈ (brzozowskiMinimizeNFA N).acceptsFrom ((brzozowskiMinimizeNFA N).eval (witnessWord s)) ↔
          witnessWord s ++ v ∈ (brzozowskiMinimizeNFA N).accepts := by
        change (brzozowskiMinimizeNFA N).toDFA.evalFrom
            ((brzozowskiMinimizeNFA N).toDFA.eval (witnessWord s)) v ∈
              (brzozowskiMinimizeNFA N).toDFA.accept ↔
          (brzozowskiMinimizeNFA N).toDFA.eval (witnessWord s ++ v) ∈
            (brzozowskiMinimizeNFA N).toDFA.accept
        rw [DFA.eval, DFA.evalFrom_of_append]
      rwa [hwSpec s] at h0
    rw [hShift s₁, hShift s₂, hAcc, ← hA']
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    change A'.evalFrom (f s₁) v ∈ A'.accept ↔ A'.evalFrom (f s₂) v ∈ A'.accept
    rw [hf]
  exact Fintype.card_le_of_injective f hfInj

/-- Specialization of `brzoz64_double_reversal_minimization` to any finite DFA `M`. -/
theorem brzoz64_double_reversal_minimization_dfa {α σ : Type} [Fintype α] [Fintype σ]
    [DecidableEq σ] (M : FinDFA α σ) :
    (brzozowskiMinimize M).accepts = M.accepts ∧
      (brzozowskiMinimize M).IsReachable ∧
      (∀ (τ : Type) [Fintype τ] (A' : DFA α τ),
        A'.accepts = M.accepts → Fintype.card (BrzozMinState M.toFinNFA) ≤ Fintype.card τ) := by
  obtain ⟨h1, h2, _, h4⟩ := brzoz64_double_reversal_minimization M.toFinNFA
  rw [FinDFA.toFinNFA_accepts] at h1
  refine ⟨h1, h2, fun τ _ A' hA' => h4 τ A' (by rw [hA', FinDFA.toFinNFA_accepts])⟩

/-! ## Section 4: Flagship Theorem 3 — Sharpness Contrast and Kernel-Verified Witnesses -/

/-- Exact syntactic AST size of raw iterated `a`-derivatives of `a*` without ACI normalization:
`astSize (derivWord (replicate (n + 1) a) (star (char a))) = 4 + 5 * n`. -/
theorem raw_deriv_star_char_astSize {α : Type} [DecidableEq α] (a : α) (n : Nat) :
    (derivWord (List.replicate (n + 1) a) (ExtRegex.star (.char a))).astSize = 4 + 5 * n := by
  let r := ExtRegex.star (ExtRegex.char a)
  let t₀ := ExtRegex.mul .one r
  let z := ExtRegex.mul .zero r
  have hz : deriv a z = z := by simp [z, deriv, nullable]
  have ht₀ : deriv a t₀ = .add z t₀ := by simp [t₀, z, r, deriv, nullable]
  have hzrep : ∀ m : Nat, derivWord (List.replicate m a) z = z := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => simp only [List.replicate_succ, derivWord, hz, ihm]
  have hstep : ∀ k : Nat,
      (derivWord (List.replicate k a) t₀).astSize = 4 + 5 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hcomm : derivWord (List.replicate (k + 1) a) t₀ =
          .add (derivWord (List.replicate k a) z) (derivWord (List.replicate k a) t₀) := by
        simp only [List.replicate_succ, derivWord, ht₀]
        suffices ∀ (u : List α) (x y : ExtRegex α),
            derivWord u (.add x y) = .add (derivWord u x) (derivWord u y) from
          this (List.replicate k a) z t₀
        intro u
        induction u with
        | nil => intro x y; rfl
        | cons c u ihu => intro x y; exact ihu (deriv c x) (deriv c y)
      rw [hcomm, hzrep k, ExtRegex.astSize, ih]
      have hzsize : z.astSize = 4 := rfl
      rw [hzsize]
      omega
  have hfirst : deriv a (ExtRegex.star (ExtRegex.char a)) = t₀ := by simp [r, t₀, deriv]
  rw [List.replicate_succ, derivWord, hfirst]
  exact hstep n

/-- **Sharpness Contrast (`raw_deriv_infinite_without_aci`):**
Without ACI idempotence normalization, raw syntactic derivatives of `a*` grow unboundedly in AST
size (`∀ k, ∃ w, k ≤ (derivWord w (star (char a))).astSize`) and form an **infinite** set, whereas
ACI-normalized derivatives of `a*` are bounded by `2^3 = 8`. -/
theorem raw_deriv_infinite_without_aci {α : Type} [DecidableEq α] (a : α) :
    (∀ k : Nat, ∃ w : List α, k ≤ (derivWord w (ExtRegex.star (.char a))).astSize) ∧
      Set.Infinite (Set.range (fun w : List α => derivWord w (ExtRegex.star (.char a)))) := by
  have hunb : ∀ k : Nat, ∃ w : List α, k ≤ (derivWord w (ExtRegex.star (.char a))).astSize := by
    intro k
    refine ⟨List.replicate (k + 1) a, ?_⟩
    rw [raw_deriv_star_char_astSize]
    omega
  refine ⟨hunb, ?_⟩
  intro hfin
  have hfinNat : (Set.range (fun w : List α =>
      (derivWord w (ExtRegex.star (.char a))).astSize)).Finite := by
    have heq : Set.range (fun w : List α => (derivWord w (ExtRegex.star (.char a))).astSize) =
        ExtRegex.astSize '' Set.range (fun w : List α => derivWord w (ExtRegex.star (.char a))) := by
      ext m
      simp
    rw [heq]
    exact hfin.image ExtRegex.astSize
  let S : Finset Nat := hfinNat.toFinset
  let M : Nat := S.sup id
  obtain ⟨w, hw⟩ := hunb (M + 1)
  have hmem : (derivWord w (ExtRegex.star (.char a))).astSize ∈ S :=
    hfinNat.mem_toFinset.mpr ⟨w, rfl⟩
  have hle : (derivWord w (ExtRegex.star (.char a))).astSize ≤ M :=
    Finset.le_sup (f := id) hmem
  omega

/-- General semantic De Morgan identity for extended regular expressions:
`¬(¬r₁ + ¬r₂) ≡ r₁ ∩ r₂`. -/
theorem deMorgan_extRegex_lang {α : Type} (r₁ r₂ : ExtRegex α) :
    (ExtRegex.compl (.add r₁.compl r₂.compl)).lang = (r₁.inter r₂).lang := by
  ext w
  simp

/-- Concrete regex `a*` over `Bool` (`a = true`). -/
def regexAStar : ExtRegex Bool := .star (.char true)

/-- Concrete regex `(aa)*` over `Bool` (`a = true`). -/
def regexAAStar : ExtRegex Bool := .star (.mul (.char true) (.char true))

/-- Kernel-verified equivalence `¬(¬a + ¬b) ≡ a ∩ b` via
`decideExtRegexEquiv`. -/
theorem witness_deMorgan_equiv :
    decideExtRegexEquiv
      (ExtRegex.compl (.add (ExtRegex.char true).compl (ExtRegex.char false).compl))
      ((ExtRegex.char true).inter (ExtRegex.char false)) = true :=
  (decideExtRegexEquiv_iff _ _).mpr (deMorgan_extRegex_lang _ _)

/-- Kernel-verified equivalence `(a* ∩ (aa)*) ≡ (aa)*` via
`decideExtRegexEquiv` and its semantic consequence. -/
theorem witness_aStar_inter_aaStar_equiv :
    decideExtRegexEquiv (regexAStar.inter regexAAStar) regexAAStar = true ∧
      (regexAStar.inter regexAAStar).lang = regexAAStar.lang := by
  have hlang : (regexAStar.inter regexAAStar).lang = regexAAStar.lang := by
    ext w
    simp only [ExtRegex.lang_inter, Set.mem_inter_iff, and_iff_right_iff_imp]
    intro hw
    obtain ⟨S, rfl, hS⟩ := hw
    induction S with
    | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
    | cons x xs ih =>
      have hx := hS x List.mem_cons_self
      obtain ⟨u, hu, v, hv, huxv⟩ := hx
      rw [ExtRegex.lang_char, Set.mem_singleton_iff] at hu hv
      subst hu; subst hv; subst huxv
      obtain ⟨T, hTflat, hTmem⟩ := ih (fun y hy => hS y (List.mem_cons_of_mem _ hy))
      refine ⟨[true] :: [true] :: T, ?_, ?_⟩
      · simp [hTflat]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy1
        · simp
        · rcases List.mem_cons.mp hy1 with rfl | hy2
          · simp
          · exact hTmem y hy2
  exact ⟨(decideExtRegexEquiv_iff _ _).mpr hlang, hlang⟩

/-- Kernel-verified direct `brzozowskiDFA` state-count check:
`(aa)*` over `Bool` has exactly `3` reachable ACI-normalized derivatives (even `true`s, odd
`true`s, and the dead sink `zero`). -/
theorem witness_brzozowskiDFA_aaStar_card :
    (reachableDerivs regexAAStar).card = 3 ∧
      Fintype.card { q : ExtRegex Bool // q ∈ reachableDerivs regexAAStar } = 3 := by
  have h : (reachableDerivs regexAAStar).card = 3 := by decide
  exact ⟨h, by rw [Fintype.card_coe, h]⟩

/-- Redundant 4-state DFA over `Bool` recognizing even-length bitstrings (states `0, 2` are both
even accepting; states `1, 3` are both odd rejecting). -/
def redundantEvenDFA : FinDFA Bool (Fin 4) where
  step q _ := ⟨(q.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
  start := ⟨0, by omega⟩
  accept q := q.1 % 2 == 0

/-- Exact language of `redundantEvenDFA`: bitstrings of even length. -/
theorem redundantEvenDFA_accepts (w : List Bool) :
    w ∈ redundantEvenDFA.accepts ↔ w.length % 2 = 0 := by
  have hval : ∀ (q : Fin 4) (u : List Bool),
      (redundantEvenDFA.evalFrom q u).1 = (q.1 + u.length) % 4 := by
    intro q u
    induction u generalizing q with
    | nil =>
      simp [FinDFA.evalFrom, Nat.mod_eq_of_lt q.2]
    | cons b u ih =>
      change (redundantEvenDFA.evalFrom (redundantEvenDFA.step q b) u).1 = _
      rw [ih]
      simp only [redundantEvenDFA, List.length_cons]
      omega
  change ((redundantEvenDFA.evalFrom ⟨0, by omega⟩ w).1 % 2 == 0) = true ↔ w.length % 2 = 0
  rw [hval ⟨0, by omega⟩ w, Nat.zero_add]
  simp only [beq_iff_eq]
  omega

/-- Kernel-verified witness that `brzozowskiMinimize` collapses the
redundant 4-state `redundantEvenDFA` to its unique minimal 2-state DFA. -/
theorem witness_brzozowskiMinimize_4_to_2 :
    Fintype.card (Fin 4) = 4 ∧
      brzozowskiMinimizeStateCard redundantEvenDFA = 2 ∧
      Fintype.card (BrzozMinState redundantEvenDFA.toFinNFA) = 2 ∧
      (brzozowskiMinimize redundantEvenDFA).accepts = redundantEvenDFA.accepts ∧
      (∀ (τ : Type) [Fintype τ] (A' : DFA Bool τ),
        A'.accepts = redundantEvenDFA.accepts → 2 ≤ Fintype.card τ) := by
  have hcard : brzozowskiMinimizeStateCard redundantEvenDFA = 2 := by decide
  have hcardF : Fintype.card (BrzozMinState redundantEvenDFA.toFinNFA) = 2 := by
    rw [← brzozowskiMinimizeStateCard_eq, hcard]
  obtain ⟨hacc, _, hmin⟩ := brzoz64_double_reversal_minimization_dfa redundantEvenDFA
  refine ⟨by decide, hcard, hcardF, hacc, fun τ _ A' hA' => ?_⟩
  simpa [hcardF] using hmin τ A' hA'

/-- **Flagship Theorem 3 (`brzoz64_concrete_witnesses_and_sharpness`):**
Unites the sharpness contrast (`raw_deriv_infinite_without_aci`) with kernel-verified
extended-regex equivalence, `brzozowskiDFA` state-count, and `4 → 2`
double-reversal minimization witnesses. -/
theorem brzoz64_concrete_witnesses_and_sharpness :
    -- (1) Sharpness: raw derivatives of `true*` without ACI are unbounded and infinite:
    ((∀ k : Nat, ∃ w : List Bool, k ≤ (derivWord w regexAStar).astSize) ∧
      Set.Infinite (Set.range (fun w : List Bool => derivWord w regexAStar))) ∧
    -- (2) Extended-regex De Morgan and `(a* ∩ (aa)*) ≡ (aa)*` witnesses:
    (decideExtRegexEquiv
      (ExtRegex.compl (.add (ExtRegex.char true).compl (ExtRegex.char false).compl))
      ((ExtRegex.char true).inter (ExtRegex.char false)) = true ∧
      decideExtRegexEquiv (regexAStar.inter regexAAStar) regexAAStar = true ∧
      (regexAStar.inter regexAAStar).lang = regexAAStar.lang) ∧
    -- (3) Direct `brzozowskiDFA` state-count check (`|(aa)*| = 3`):
    (Fintype.card { q : ExtRegex Bool // q ∈ reachableDerivs regexAAStar } = 3) ∧
    -- (4) Double-reversal minimization collapsing a 4-state DFA to its unique minimal 2-state DFA:
    (Fintype.card (Fin 4) = 4 ∧
      Fintype.card (BrzozMinState redundantEvenDFA.toFinNFA) = 2 ∧
      (brzozowskiMinimize redundantEvenDFA).accepts = redundantEvenDFA.accepts) :=
  ⟨raw_deriv_infinite_without_aci true,
    ⟨witness_deMorgan_equiv, witness_aStar_inter_aaStar_equiv.1,
      witness_aStar_inter_aaStar_equiv.2⟩,
    witness_brzozowskiDFA_aaStar_card.2,
    ⟨witness_brzozowskiMinimize_4_to_2.1, witness_brzozowskiMinimize_4_to_2.2.2.1,
      witness_brzozowskiMinimize_4_to_2.2.2.2.1⟩⟩

end PNP.Brzoz64DoubleReversalMinTheorem
