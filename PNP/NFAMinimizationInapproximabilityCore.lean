/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Brzoz64DoubleReversalMinTheorem
import PNP.JiangRavikumarNFAMinimizationPSPACETheorem
import PNP.MS72RegexWithSquaringCore
import PNP.MS72ExpSpaceTableauEncodingCore
import PNP.MS72RegexSquaringExpSpaceTheorem
import PNP.Zuck07DisperserAndFGLSSCore
import PNP.Zuck07MaxCliqueInapproxTheorem
import PNP.ConstructiveKarpLipton
import PNP.NaturalProofsBarrier
import PNP.Depth3TC0AndPRFFrontier
import PNP.NFADependencyGraphAndBicliqueLowerBoundsCore

/-!
# Inapproximability of NFA Minimization: Gramlich–Schnitger (`2005`/`2007`) & Gruber–Holzer (`2007`)

This module formalizes the three flagship hardness-of-approximation theorems for nondeterministic
finite automata minimization (`NFA → min-NFA` and `DFA → min-NFA`):

1. **Gramlich & Schnitger (`2005`/`2007`) `o(n)` `NFA → min-NFA` Inapproximability (`Section 1`):**
   Gregor Gramlich and Georg Schnitger, *Minimizing NFA's and Regular Expressions*, in *STACS 2005*,
   LNCS **3404**, pp. 399–411, `doi:10.1007/978-3-540-31856-9_33`, and *J. Comput. Syst. Sci.*
   **73**(6):908–923 (2007), `doi:10.1016/j.jcss.2006.11.002`. Combining Meyer–Stockmeyer's
   polynomial-size `PSPACE`-hardness of squaring-free regular-expression universality
   (`ms72_plain_regex_univ_pspace_hard`) with an additive prime-cycle padding gadget `gsGapNFA`
   of length modulo a prime `p`, every `L ∈ InPSpace` polynomial-time reduces to distinguishing
   `nsc ≤ 2` (`L x`) from `p ≤ nsc` (`¬ L x`), yielding `n^{1 - ε}` / arbitrary `o(n)`
   `NFA → min-NFA` inapproximability unless `P = PSPACE`.

2. **Gramlich & Schnitger (`2007`) `√n / polylog n` `DFA → min-NFA` Inapproximability (`Section 2`):**
   Assuming strong pseudorandom functions computable by polynomial-size branching programs
   (`L/poly`) — wired directly to `NaturalProofsBarrier.PRFEnsemble` and `CircuitPRFSecure` —
   defining `gsLang n t T = { u_0 ··· u_{t-1} | ¬(u_0 = ··· = u_{t-1} ∧ T(u_0) = 1) }` over
   `Bool` proves:
   - Binary DFA representation of size `O(t · n · 2^n)` (`gsDFA`),
   - Counting lower bound `nsc(gsLang n t T) > s = Ω(2^{n/2}) = Ω(√N / polylog N)` for at least
     half of all `2^{2^n}` uniform truth tables (`gs_uniform_majority_hard`),
   - Branching-program NFA simulation upper bound `nsc(gsLang n t (bpTable n BP)) ≤ O(t^2 · n^2)`
     (`bpSimNFA`), contradicting `CircuitPRFSecure` if `DFA → min-NFA` admits a
     `√n / polylog n`-approximation in `P` or `P/poly`.
3. **Gruber & Holzer (`2007`) `n^{1/3 - ε}` & Binary `n^{1/5 - ε}` `DFA → min-NFA` Inapproximability
   (`Section 3`):**
   Hermann Gruber and Markus Holzer, *Inapproximability of Nondeterministic State and Transition
   Complexity Assuming `P ≠ NP`*, in *DLT 2007*, LNCS **4588**, pp. 205–216,
   `doi:10.1007/978-3-540-73208-2_21`. Using Zuckerman's unconditional chromatic-vs-independence
   gap amplification (`zuck07_chromatic_number_inapprox`) with diagonal blowup `t = |V|^2`:
   - `B_t(G)` connects `((u, i), (v, j))` iff `(u = v ∧ i = j) ∨ (u ≠ v ∧ ¬ G.Adj u v)`,
   - Any biclique cover of size `k` covers at most `G.indepNum` diagonal pairs per biclique
     (`gh_bipartite_biclique_lower_bound`), giving `|V|^3 / α(G) ≤ depGraphDim ≤ nsc`,
   - Both general-alphabet `ghGenDFA` (`|Q| ≤ |V|^3 + 3`, `nsc_YES ≤ (χ + 1)|V|^2 + |V|^2`) and
     binary `ghBinDFA` (`|Q| ≤ O(log |V| · |V|^3)`, `nsc_YES ≤ O(log |V| · χ · |V|^2)`) separate
     by `N^{1/3 - ε}` (hence also binary `N^{1/5 - ε}`) under `P ≠ NP`.
-/
set_option autoImplicit false
namespace PNP.NFAMinimizationInapproximabilityCore
open scoped BigOperators
open PNP.Brzoz64DoubleReversalMinTheorem
open PNP.JiangRavikumarNFAMinimizationPSPACETheorem
open PNP.MS72RegexWithSquaringCore
open PNP.MS72ExpSpaceTableauEncodingCore
open PNP.MS72RegexSquaringExpSpaceTheorem
open PNP.NFADependencyGraphAndBicliqueLowerBoundsCore
open PNP.Zuck07DisperserAndFGLSSCore
open PNP.Zuck07MaxCliqueInapproxTheorem
open PNP.ConstructiveKarpLipton
open PNP.NaturalProofsBarrier
open PNP.Depth3TC0AndPRFFrontier
/-- Local alias resolving `Word` across imported barrier modules. -/
abbrev Word := List Bool
/-! ## Section 1: Gramlich–Schnitger (`2005`/`2007`) `o(n)` `NFA → min-NFA` Inapproximability -/
section GramlichSchnitgerPSPACE
/-- Convert any `EpsNFA α` (`MS72RegexWithSquaringCore`) into an equivalent `FinNFA α (Fin A.numStates)`
by saturating transitions with reflexive-transitive ε-closure. -/
noncomputable def epsNFAToFinNFA {α : Type} (A : EpsNFA α) : FinNFA α (Fin A.numStates) where
  start := {A.start}
  accept := by classical exact Finset.univ.filter fun q => A.epsReach q A.accept
  step q a := by
    classical exact Finset.univ.filter fun v =>
      ∃ u₁ u₂, A.epsReach q u₁ ∧ A.charStep u₁ a u₂ = true ∧ A.epsReach u₂ v
private theorem epsNFAToFinNFA_evalFrom_iff {α : Type} (A : EpsNFA α) : ∀ (w : List α) (S : Finset (Fin A.numStates)),
      ((epsNFAToFinNFA A).evalFrom S w ∩ (epsNFAToFinNFA A).accept).Nonempty ↔
        ∃ q ∈ S, A.acceptsFrom q w A.accept := by
  classical
  intro w; induction w with
  | nil =>
      intro S
      simp only [FinNFA.evalFrom, Finset.Nonempty, Finset.mem_inter, epsNFAToFinNFA, Finset.mem_filter,
        Finset.mem_univ, true_and, EpsNFA.acceptsFrom]
  | cons a w ih =>
      intro S; rw [FinNFA.evalFrom, ih ((epsNFAToFinNFA A).stepSet S a)]; constructor
      · rintro ⟨v, hv, hacc⟩
        rw [FinNFA.stepSet, Finset.mem_biUnion] at hv; obtain ⟨q, hqS, hqv⟩ := hv
        simp only [epsNFAToFinNFA, Finset.mem_filter, Finset.mem_univ, true_and] at hqv
        obtain ⟨u₁, u₂, h1, h2, h3⟩ := hqv; exact ⟨q, hqS, u₁, u₂, h1, h2, A.acceptsFrom_eps_left h3 hacc⟩
      · rintro ⟨q, hqS, u₁, u₂, h1, h2, hacc⟩
        refine ⟨u₂, Finset.mem_biUnion.mpr ⟨q, hqS, ?_⟩, hacc⟩
        simp only [epsNFAToFinNFA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u₁, u₂, h1, h2, Relation.ReflTransGen.refl⟩
/-- `epsNFAToFinNFA A` accepts the exact same language as `A`. -/
theorem epsNFAToFinNFA_accepts {α : Type} (A : EpsNFA α) : (epsNFAToFinNFA A).accepts = A.accepts := by
  ext w; change ((epsNFAToFinNFA A).evalFrom {A.start} w ∩ (epsNFAToFinNFA A).accept).Nonempty ↔ A.accepts w
  rw [epsNFAToFinNFA_evalFrom_iff]; simp only [Finset.mem_singleton, exists_eq_left, EpsNFA.accepts]
/-- Target language for the Gramlich–Schnitger `o(n)` `NFA → min-NFA` hardness gap:
`u.map some ++ [none] ++ v.map some ∈ gsGapLang L p a₀ ↔
u ∈ L ∨ (v = List.replicate v.length a₀ ∧ v.length % p ≠ 0)`. -/
def gsGapLang {A : Type} (L : Language A) (p : ℕ) (a₀ : A) : Language (Option A) :=
  { w | ∃ (u v : List A), w = u.map some ++ [none] ++ v.map some ∧
    (u ∈ L ∨ (v = List.replicate v.length a₀ ∧ v.length % p ≠ 0)) }
/-- State type of the Gramlich–Schnitger prime-cycle gap NFA:
`.inl (.inl q)` simulates `N`, `.inl (.inr false)` waits before `none`, `.inl (.inr true)` accepts
any suffix after `none` when `u ∈ N.accepts`, and `.inr r` tracks `v.length % p` along `a₀*`. -/
abbrev GSGapState (σ : Type) (p : ℕ) := (σ ⊕ Bool) ⊕ Fin p
/-- Explicit NFA realizing `gsGapLang N.accepts p a₀` with `|σ| + 2 + p` states (`2 ≤ p`). -/
def gsGapNFA {A σ : Type} [DecidableEq A] [DecidableEq σ]
    (N : FinNFA A σ) (p : ℕ) (hp : 2 ≤ p) (a₀ : A) : FinNFA (Option A) (GSGapState σ p) where
  start := N.start.image (fun q => .inl (.inl q)) ∪ {.inl (.inr false)}
  accept := {.inl (.inr true)} ∪ (Finset.univ.filter fun r : Fin p => r.1 ≠ 0).image Sum.inr
  step s x := match s, x with
    | .inl (.inl q), some a => (N.step q a).image (fun q' => .inl (.inl q'))
    | .inl (.inl q), none => if q ∈ N.accept then {.inl (.inr true)} else ∅
    | .inl (.inr false), some _ => {.inl (.inr false)}
    | .inl (.inr false), none => {.inr ⟨0, by omega⟩}
    | .inl (.inr true), some _ => {.inl (.inr true)}
    | .inl (.inr true), none => ∅
    | .inr r, some a => if a = a₀ then {.inr ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩} else ∅
    | .inr _, none => ∅
private theorem option_list_eq_map_some_or_split {A : Type} : ∀ w : List (Option A), (∃ u : List A, w = u.map some) ∨
      ∃ (u : List A) (v : List (Option A)), w = u.map some ++ [none] ++ v
  | [] => Or.inl ⟨[], rfl⟩
  | none :: v => Or.inr ⟨[], v, rfl⟩
  | some a :: w => match option_list_eq_map_some_or_split w with
    | Or.inl ⟨u, hu⟩ => Or.inl ⟨a :: u, by simp [hu]⟩
    | Or.inr ⟨u, v, huv⟩ => Or.inr ⟨a :: u, v, by simp [huv]⟩
private theorem gsGapNFA_evalFrom_inl_inl {A σ : Type} [DecidableEq A] [DecidableEq σ]
    (N : FinNFA A σ) (p : ℕ) (hp : 2 ≤ p) (a₀ : A) (S : Finset σ) (u : List A) :
    (gsGapNFA N p hp a₀).evalFrom (S.image fun q => .inl (.inl q)) (u.map some) =
      (N.evalFrom S u).image fun q => .inl (.inl q) := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih =>
      simp only [List.map_cons, FinNFA.evalFrom]
      have hst : (gsGapNFA N p hp a₀).stepSet (S.image fun q => .inl (.inl q)) (some a) =
          (N.stepSet S a).image fun q => .inl (.inl q) := by
        ext s; rw [FinNFA.stepSet, Finset.mem_biUnion]; constructor
        · rintro ⟨x, hx, hs⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hs
          exact Finset.mem_image.mpr ⟨q', Finset.mem_biUnion.mpr ⟨y, hy, hq'⟩, rfl⟩
        · intro hs
          obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hs; obtain ⟨y, hy, hqy⟩ := Finset.mem_biUnion.mp hq'
          exact ⟨.inl (.inl y), Finset.mem_image.mpr ⟨y, hy, rfl⟩, Finset.mem_image.mpr ⟨q', hqy, rfl⟩⟩
      rw [hst]; exact ih (N.stepSet S a)
private theorem gsGapNFA_evalFrom_afterTrue {A σ : Type} [DecidableEq A] [DecidableEq σ]
    (N : FinNFA A σ) (p : ℕ) (hp : 2 ≤ p) (a₀ : A) (v : List A) :
    (gsGapNFA N p hp a₀).evalFrom {.inl (.inr true)} (v.map some) = {.inl (.inr true)} := by
  induction v with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.map_cons, FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion, gsGapNFA]; exact ih
private theorem gsGapNFA_evalFrom_waitHash {A σ : Type} [DecidableEq A] [DecidableEq σ]
    (N : FinNFA A σ) (p : ℕ) (hp : 2 ≤ p) (a₀ : A) (u : List A) :
    (gsGapNFA N p hp a₀).evalFrom {.inl (.inr false)} (u.map some) = {.inl (.inr false)} := by
  induction u with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.map_cons, FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion, gsGapNFA]; exact ih
private theorem gsGapNFA_evalFrom_mod {A σ : Type} [DecidableEq A] [DecidableEq σ]
    (N : FinNFA A σ) (p : ℕ) (hp : 2 ≤ p) (a₀ : A) (v : List A) (r : Fin p) :
    (gsGapNFA N p hp a₀).evalFrom {.inr r} (v.map some) =
      if v = List.replicate v.length a₀ then {.inr ⟨(r.1 + v.length) % p, Nat.mod_lt _ (by omega)⟩}
      else ∅ := by
  induction v generalizing r with
  | nil => simp [FinNFA.evalFrom, Nat.mod_eq_of_lt r.isLt]
  | cons a v ih =>
      rw [List.map_cons, FinNFA.evalFrom]
      have hst : (gsGapNFA N p hp a₀).stepSet {.inr r} (some a) =
          if a = a₀ then {.inr ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩} else ∅ := by
        simp [FinNFA.stepSet, gsGapNFA]
      rw [hst]; by_cases ha : a = a₀
      · subst a
        have hif : (if a₀ = a₀ then
            ({Sum.inr ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩} : Finset (GSGapState σ p)) else ∅) =
            ({Sum.inr ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩} : Finset (GSGapState σ p)) := by
          split_ifs with h1
          · rfl
          · exact absurd rfl h1
        rw [hif, ih]; split_ifs with h2 h3 h3
        · congr 2; exact Fin.ext (by
            dsimp only; rw [Nat.mod_add_mod, List.length_cons, Nat.add_assoc, Nat.add_comm 1 v.length])
        · exfalso; apply h3; rw [List.length_cons, List.replicate_succ]; exact congrArg (a₀ :: ·) h2
        · exfalso; apply h2; rw [List.length_cons, List.replicate_succ] at h3; exact (List.cons.inj h3).2
        · rfl
      · have hneq : (a :: v) ≠ List.replicate (a :: v).length a₀ := fun h => ha (by
          rw [List.length_cons, List.replicate_succ] at h; exact (List.cons.inj h).1)
        have hif1 : (if a = a₀ then
            ({Sum.inr ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩} : Finset (GSGapState σ p)) else ∅) = ∅ := by
          simp only [ha, ↓reduceIte]
        have hif2 : (if a :: v = List.replicate (a :: v).length a₀ then
            ({Sum.inr ⟨(r.1 + (a :: v).length) % p, Nat.mod_lt _ (by omega)⟩} : Finset (GSGapState σ p))
            else ∅) = ∅ := by
          simp only [hneq, ↓reduceIte]
        rw [hif1, hif2]; clear ih; induction (v.map some) with
        | nil => rfl
        | cons _ _ ih' => simp only [FinNFA.evalFrom, FinNFA.stepSet, Finset.biUnion_empty]; exact ih'
private theorem gsGapNFA_evalFrom_none_from_after {A σ : Type} [DecidableEq A] [DecidableEq σ]
    (N : FinNFA A σ) (p : ℕ) (hp : 2 ≤ p) (a₀ : A) (s : GSGapState σ p)
    (hs : s = .inl (.inr true) ∨ ∃ r, s = .inr r) (w : List (Option A)) :
    (gsGapNFA N p hp a₀).evalFrom {s} (none :: w) = ∅ := by
  have hst : (gsGapNFA N p hp a₀).stepSet {s} none = ∅ := by
    rcases hs with rfl | ⟨r, rfl⟩ <;> simp [FinNFA.stepSet, gsGapNFA]
  rw [FinNFA.evalFrom, hst]; induction w with
  | nil => rfl
  | cons _ _ ih => simp only [FinNFA.evalFrom, FinNFA.stepSet, Finset.biUnion_empty]; exact ih
private theorem gsGapNFA_evalFrom_none_dead {A σ : Type} [DecidableEq A] [DecidableEq σ]
    (N : FinNFA A σ) (p : ℕ) (hp : 2 ≤ p) (a₀ : A) (s : GSGapState σ p)
    (hs : s = .inl (.inr true) ∨ ∃ r, s = .inr r) :
    ∀ (u : List A) (w : List (Option A)),
      (gsGapNFA N p hp a₀).evalFrom {s} (u.map some ++ [none] ++ w) = ∅ := by
  intro u w; rw [List.append_assoc, FinNFA.evalFrom_append]; rcases hs with rfl | ⟨r, rfl⟩
  · rw [gsGapNFA_evalFrom_afterTrue N p hp a₀ u, List.singleton_append,
      gsGapNFA_evalFrom_none_from_after N p hp a₀ _ (Or.inl rfl)]
  · rw [gsGapNFA_evalFrom_mod, List.singleton_append]; split_ifs
    · exact gsGapNFA_evalFrom_none_from_after N p hp a₀ _ (Or.inr ⟨_, rfl⟩) w
    · clear * -; induction (none :: w) with
      | nil => rfl
      | cons _ _ ih => simp only [FinNFA.evalFrom, FinNFA.stepSet, Finset.biUnion_empty]; exact ih
private theorem map_some_split_unique {A : Type} (u₁ u₂ : List A) (v₁ v₂ : List (Option A))
    (h : u₁.map some ++ [none] ++ v₁ = u₂.map some ++ [none] ++ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil => cases u₂ with | nil => simpa using h | cons _ _ => simp at h
  | cons a u₁ ih =>
      cases u₂ with
      | nil => simp at h
      | cons b u₂ =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨hab, hrest⟩ := h; obtain ⟨rfl, rfl⟩ := ih u₂ hrest
          exact ⟨congrArg (· :: u₁) (Option.some.inj hab), rfl⟩
/-- Exact language equality `(gsGapNFA N p hp a₀).accepts = gsGapLang N.accepts p a₀`. -/
theorem gsGapNFA_accepts {A σ : Type} [DecidableEq A] [DecidableEq σ] (N : FinNFA A σ) (p : ℕ) (hp : 2 ≤ p) (a₀ : A) :
    (gsGapNFA N p hp a₀).accepts = gsGapLang N.accepts p a₀ := by
  ext w; constructor
  · intro hw
    rw [FinNFA.mem_accepts_iff] at hw; obtain ⟨s₀, hs₀, qf, hqf, hreach⟩ := hw
    have hpost : ∀ (s : GSGapState σ p) (v : List (Option A)),
        (s = .inl (.inr true) ∨ ∃ r, s = .inr r) →
        qf ∈ (gsGapNFA N p hp a₀).evalFrom {s} v →
        ∃ va : List A, v = va.map some := fun s v hs hmem => by
      rcases option_list_eq_map_some_or_split v with ⟨va, rfl⟩ | ⟨va, vb, rfl⟩
      · exact ⟨va, rfl⟩
      · rw [gsGapNFA_evalFrom_none_dead N p hp a₀ s hs] at hmem; cases hmem
    rcases option_list_eq_map_some_or_split w with ⟨u, rfl⟩ | ⟨u, v', rfl⟩
    · simp only [gsGapNFA, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs₀
      rcases hs₀ with ⟨q₀, _, rfl⟩ | rfl
      · have hsub := gsGapNFA_evalFrom_inl_inl N p hp a₀ {q₀} u
        simp only [Finset.image_singleton] at hsub; rw [hsub, Finset.mem_image] at hreach
        obtain ⟨q', _, hqeq⟩ := hreach
        simp only [gsGapNFA, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hqf
        rcases hqf with rfl | ⟨_, _, rfl⟩ <;> cases hqeq
      · rw [gsGapNFA_evalFrom_waitHash, Finset.mem_singleton] at hreach
        simp only [gsGapNFA, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hqf
        rcases hqf with rfl | ⟨_, _, rfl⟩ <;> cases hreach
    · rw [List.append_assoc, FinNFA.evalFrom_append] at hreach
      obtain ⟨s₁, hs₁, hs₁qf⟩ := (FinNFA.mem_evalFrom_iff _ _ _ _).mp hreach
      rw [List.singleton_append, FinNFA.evalFrom] at hs₁qf
      obtain ⟨s₂, hs₂, hs₂qf⟩ := (FinNFA.mem_evalFrom_iff _ _ _ _).mp hs₁qf
      simp only [gsGapNFA, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs₀
      rcases hs₀ with ⟨q₀, hq₀, rfl⟩ | rfl
      · have hsub := gsGapNFA_evalFrom_inl_inl N p hp a₀ {q₀} u
        simp only [Finset.image_singleton] at hsub; rw [hsub, Finset.mem_image] at hs₁; obtain ⟨q₁, hq₁, rfl⟩ := hs₁
        simp only [FinNFA.stepSet, Finset.singleton_biUnion, gsGapNFA] at hs₂; split_ifs at hs₂ with hq₁acc
        · rw [Finset.mem_singleton] at hs₂; subst hs₂
          obtain ⟨v, rfl⟩ := hpost _ v' (Or.inl rfl) hs₂qf; refine ⟨u, v, rfl, Or.inl ?_⟩; rw [FinNFA.mem_accepts_iff]
          exact ⟨q₀, hq₀, q₁, hq₁acc, hq₁⟩
        · cases hs₂
      · rw [gsGapNFA_evalFrom_waitHash, Finset.mem_singleton] at hs₁; subst hs₁
        simp only [FinNFA.stepSet, Finset.singleton_biUnion, gsGapNFA, Finset.mem_singleton] at hs₂
        subst hs₂; obtain ⟨v, rfl⟩ := hpost _ v' (Or.inr ⟨_, rfl⟩) hs₂qf; rw [gsGapNFA_evalFrom_mod] at hs₂qf
        split_ifs at hs₂qf with hrep
        · rw [Finset.mem_singleton] at hs₂qf; subst hs₂qf
          simp only [gsGapNFA, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and] at hqf
          rcases hqf with h | ⟨r, hr, hr'⟩
          · cases h
          · cases hr'; exact ⟨u, v, rfl, Or.inr ⟨hrep, by simpa using hr⟩⟩
        · cases hs₂qf
  · rintro ⟨u, v, rfl, hu | ⟨hvrep, hvmod⟩⟩
    · rw [FinNFA.mem_accepts_iff] at hu ⊢
      obtain ⟨q₀, hq₀, q₁, hq₁, hreach⟩ := hu
      refine ⟨.inl (.inl q₀), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩),
        .inl (.inr true), by simp [gsGapNFA], ?_⟩
      have hsub := gsGapNFA_evalFrom_inl_inl N p hp a₀ {q₀} u; simp only [Finset.image_singleton] at hsub
      rw [List.append_assoc, FinNFA.evalFrom_append, hsub, FinNFA.mem_evalFrom_iff]
      refine ⟨.inl (.inl q₁), Finset.mem_image.mpr ⟨q₁, hreach, rfl⟩, ?_⟩; rw [List.singleton_append, FinNFA.evalFrom]
      have hstep : (gsGapNFA N p hp a₀).stepSet {.inl (.inl q₁)} none = {.inl (.inr true)} := by
        simp [FinNFA.stepSet, gsGapNFA, hq₁]
      rw [hstep, gsGapNFA_evalFrom_afterTrue]; exact Finset.mem_singleton_self _
    · rw [FinNFA.mem_accepts_iff]
      refine ⟨.inl (.inr false), by simp [gsGapNFA],
        .inr ⟨v.length % p, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
      · simp only [gsGapNFA, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        right; exact ⟨⟨v.length % p, Nat.mod_lt _ (by omega)⟩, hvmod, rfl⟩
      · rw [List.append_assoc, FinNFA.evalFrom_append, gsGapNFA_evalFrom_waitHash,
          List.singleton_append, FinNFA.evalFrom]
        have hstep : (gsGapNFA N p hp a₀).stepSet {.inl (.inr false)} none =
            {.inr ⟨0, by omega⟩} := rfl
        rw [hstep, gsGapNFA_evalFrom_mod]; split_ifs
        simp [Finset.mem_singleton]
/-- **Positive Case Upper Bound:** when `N.accepts = Set.univ`, `gsGapLang N.accepts p a₀` is
accepted by a `2`-state NFA (`beforeNone` → `afterNone`), so `nsc ≤ 2`. -/
theorem nsc_gsGapLang_le_two_of_univ {A σ : Type} [DecidableEq σ]
    (N : FinNFA A σ) (huniv : N.accepts = Set.univ) (p : ℕ) (a₀ : A) :
    nsc (gsGapLang N.accepts p a₀) ≤ 2 := by
  let U : FinNFA (Option A) Bool :=
    { start := {false}, accept := {true}
      step b x := match b, x with
        | false, some _ => {false} | false, none => {true}
        | true, some _ => {true}   | true, none => ∅ }
  have hacc : U.accepts = gsGapLang N.accepts p a₀ := by
    have hevalF : ∀ u : List A, U.evalFrom {false} (u.map some) = {false} := fun u => by
      induction u with | nil => rfl | cons _ _ ih => simpa [FinNFA.evalFrom, FinNFA.stepSet, U] using ih
    have hevalT : ∀ v : List A, U.evalFrom {true} (v.map some) = {true} := fun v => by
      induction v with | nil => rfl | cons _ _ ih => simpa [FinNFA.evalFrom, FinNFA.stepSet, U] using ih
    have hnone_T : ∀ w : List (Option A), U.evalFrom {true} (none :: w) = ∅ := fun w => by
      rw [FinNFA.evalFrom, show U.stepSet {true} none = ∅ by simp [FinNFA.stepSet, U]]
      induction w with | nil => rfl | cons _ _ ih => simp [FinNFA.evalFrom, FinNFA.stepSet, ih]
    ext w; constructor
    · intro hw; rw [FinNFA.mem_accepts_iff] at hw
      obtain ⟨b₀, hb₀, b₁, hb₁, hreach⟩ := hw; simp only [U, Finset.mem_singleton] at hb₀ hb₁; subst hb₀ hb₁
      rcases option_list_eq_map_some_or_split w with ⟨u, rfl⟩ | ⟨u, v', rfl⟩
      · rw [hevalF, Finset.mem_singleton] at hreach; cases hreach
      · rw [List.append_assoc, FinNFA.evalFrom_append, hevalF, List.singleton_append,
          FinNFA.evalFrom, show U.stepSet {false} none = {true} by rfl] at hreach
        rcases option_list_eq_map_some_or_split v' with ⟨v, rfl⟩ | ⟨va, vb, rfl⟩
        · exact ⟨u, v, rfl, Or.inl (by rw [huniv]; trivial)⟩
        · rw [List.append_assoc, FinNFA.evalFrom_append, hevalT, List.singleton_append, hnone_T] at hreach; cases hreach
    · rintro ⟨u, v, rfl, _⟩; rw [FinNFA.mem_accepts_iff]
      refine ⟨false, Finset.mem_singleton_self _, true, Finset.mem_singleton_self _, ?_⟩
      rw [List.append_assoc, FinNFA.evalFrom_append, hevalF, List.singleton_append,
        FinNFA.evalFrom, show U.stepSet {false} none = {true} by rfl, hevalT]
      exact Finset.mem_singleton_self _
  simpa [Fintype.card_bool] using nsc_le_of_finNFA U hacc
private theorem exists_mul_add_dvd_of_prime {p c m : ℕ} (hp : Nat.Prime p) (hc1 : 1 ≤ c) (hcp : c < p) :
    ∃ t : ℕ, p ∣ m + t * c := by
  have hcop : Nat.Coprime c p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd (by omega : 0 < c) hdvd; omega).symm
  let cInv := Nat.gcdA c p; have hbez : (c : ℤ) * cInv + (p : ℤ) * Nat.gcdB c p = 1 := by
    have := Nat.gcd_eq_gcd_ab c p; rw [hcop.gcd_eq_one] at this; exact this.symm
  let r : ℕ := ((cInv * (p - m % p : ℤ)) % (p : ℤ)).toNat
  have hppos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hr_mod : (r : ℤ) ≡ cInv * (p - m % p : ℤ) [ZMOD p] := by
    have hnn : 0 ≤ (cInv * (p - m % p : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hppos)
    dsimp only [r]; rw [Int.toNat_of_nonneg hnn]; exact Int.mod_modEq _ _
  have hcong : ((m + r * c : ℕ) : ℤ) ≡ 0 [ZMOD p] := by
    have hmul := hr_mod.mul_left (c : ℤ)
    have hbez1 : ((c : ℤ) * cInv) ≡ 1 [ZMOD p] := by
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have : (c : ℤ) * cInv - 1 = (p : ℤ) * (-Nat.gcdB c p) := (by linarith); rw [this]; exact Int.mul_emod_right _ _
    have h1 : (c : ℤ) * (cInv * (p - m % p : ℤ)) ≡ 1 * (p - m % p : ℤ) [ZMOD p] := by
      have := hbez1.mul_right (p - m % p : ℤ); simpa [mul_assoc] using this
    have hm : ((m : ℤ) + (r : ℤ) * (c : ℤ)) ≡ (m % p : ℤ) + (p - m % p : ℤ) [ZMOD p] := by
      have hm1 : (m : ℤ) ≡ (m % p : ℤ) [ZMOD p] := (Int.mod_modEq (m : ℤ) p).symm
      have hm2 : (r : ℤ) * (c : ℤ) ≡ (p - m % p : ℤ) [ZMOD p] := by simpa [mul_comm] using hmul.trans h1
      exact hm1.add hm2
    have hm0 : ((m % p : ℤ) + (p - m % p : ℤ)) ≡ 0 [ZMOD p] := by
      rw [show (m % p : ℤ) + (p - m % p : ℤ) = (p : ℤ) by ring]; exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa [Nat.cast_add, Nat.cast_mul] using hm.trans hm0
  exact ⟨r, Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hcong)⟩
/-- **Negative Case Prime-Cycle Pumping Lower Bound:** when `p` is prime and `uBad ∉ N.accepts`,
every `FinNFA` accepting `gsGapLang N.accepts p a₀` requires at least `p` states (`p ≤ nsc`). -/
theorem prime_le_nsc_gsGapLang_of_not_univ {A σ : Type} [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (N : FinNFA A σ) {uBad : List A} (hu : uBad ∉ N.accepts)
    {p : ℕ} (hp : Nat.Prime p) (a₀ : A) :
    p ≤ nsc (gsGapLang N.accepts p a₀) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hex : ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (M : FinNFA (Option A) τ),
      M.accepts = gsGapLang N.accepts p a₀ := by
    classical exact ⟨GSGapState σ p, inferInstance, inferInstance, gsGapNFA N p hp2 a₀,
      gsGapNFA_accepts N p hp2 a₀⟩
  apply le_nsc_of_exists_and_forall hex; intro τ _ _ M hM
  by_contra hlt; push Not at hlt
  let s := Fintype.card τ; have hs_lt : s < p := hlt
  let wBase := uBad.map some ++ [none] ++ List.replicate (2 * p + 1) (some a₀)
  have hwBase : wBase ∈ M.accepts := by
    rw [hM]; refine ⟨uBad, List.replicate (2 * p + 1) a₀, ?_, Or.inr ⟨by simp, ?_⟩⟩
    · simp [wBase]
    · rw [List.length_replicate,
        show (2 * p + 1) % p = 1 % p by rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod],
        Nat.mod_eq_of_lt (by omega)]
      exact Nat.one_ne_zero
  rw [FinNFA.mem_accepts_iff] at hwBase; obtain ⟨q₀, hq₀, qf, hqf, hreach⟩ := hwBase
  change qf ∈ M.evalFrom {q₀} ((uBad.map some ++ [none]) ++ List.replicate (2 * p + 1) (some a₀)) at hreach
  rw [FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff] at hreach; obtain ⟨qPre, hqPre_reach, hqPre_suf⟩ := hreach
  have hchain : ∀ k : ℕ, k ≤ 2 * p + 1 →
      ∃ st : ℕ → τ, st 0 = qPre ∧
        (∀ i < k, st (i + 1) ∈ M.step (st i) (some a₀)) ∧
        qf ∈ M.evalFrom {st k} (List.replicate (2 * p + 1 - k) (some a₀)) := by
    intro k hk; induction k with
    | zero => exact ⟨fun _ => qPre, rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simpa using hqPre_suf⟩
    | succ k ih =>
        obtain ⟨st, h0, hsteps, hrem⟩ := ih (by omega)
        have hlen_pos : 2 * p + 1 - k = 1 + (2 * p + 1 - (k + 1)) := by omega
        rw [hlen_pos, List.replicate_add, List.replicate_one, List.singleton_append, FinNFA.evalFrom] at hrem
        obtain ⟨qnext, hqnext_step, hqnext_rem⟩ := (FinNFA.mem_evalFrom_iff M _ _ _).mp hrem
        simp only [FinNFA.stepSet, Finset.singleton_biUnion] at hqnext_step
        let st' : ℕ → τ := fun i => if i = k + 1 then qnext else st i
        refine ⟨st', by dsimp only [st']; simp only [Nat.zero_ne_add_one, ↓reduceIte]; exact h0,
          fun i hi => ?_, by simpa only [st', ↓reduceIte] using hqnext_rem⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hik
        · have hi1 : i ≠ k + 1 := by omega
          have hi2 : i + 1 ≠ k + 1 := by omega
          simpa only [st', hi1, hi2, ↓reduceIte] using hsteps i hilt
        · have hk1 : k ≠ k + 1 := by omega
          have hstep_eq : (if k = k + 1 then qnext else st k) = st k := by simp only [hk1, ↓reduceIte]
          have hgoal_eq : st' (i + 1) = qnext := by dsimp only [st']; simp only [hik, ↓reduceIte]
          rw [hgoal_eq]; dsimp only [st']; rw [hik, hstep_eq]; exact hqnext_step
  obtain ⟨st, hst0, hsteps, hrem_end⟩ := hchain (s + 1) (by omega)
  have hnot_inj : ¬ Function.Injective (fun i : Fin (s + 1) => st i.1) := fun hinj => by
    have := Fintype.card_le_of_injective _ hinj; simp only [Fintype.card_fin] at this; omega
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj; obtain ⟨i₁, i₂, heq, hne⟩ := hnot_inj
  have hwlog : ∀ a b : Fin (s + 1), a.1 < b.1 → st a.1 = st b.1 → False := fun a b hab hstab => by
    let c := b.1 - a.1; have hc1 : 1 ≤ c := (by omega); have hcp : c < p := by omega
    have hwalk_seg : ∀ (i d : ℕ), i + d ≤ s + 1 →
        st (i + d) ∈ M.evalFrom {st i} (List.replicate d (some a₀)) := fun i d hid => by
      induction d with
      | zero => simp [FinNFA.evalFrom]
      | succ d ihd =>
          rw [List.replicate_add, List.replicate_one, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
          exact ⟨st (i + d), ihd (by omega), by
            simp only [FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion]; exact hsteps (i + d) (by omega)⟩
    have hloop : ∀ t : ℕ, st a.1 ∈ M.evalFrom {st a.1} (List.replicate (t * c) (some a₀)) := fun t => by
      induction t with
      | zero => simp [FinNFA.evalFrom]
      | succ t iht =>
          rw [Nat.succ_mul, List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
          refine ⟨st a.1, iht, ?_⟩; have hwb := hwalk_seg a.1 c (by omega)
          rw [show a.1 + c = b.1 by omega, ← hstab] at hwb; exact hwb
    have hto_a : st a.1 ∈ M.evalFrom {qPre} (List.replicate a.1 (some a₀)) := by
      simpa [hst0] using hwalk_seg 0 a.1 (by omega)
    have hfrom_b : qf ∈ M.evalFrom {st a.1} (List.replicate (2 * p + 1 - b.1) (some a₀)) := by
      have h1 := hwalk_seg b.1 (s + 1 - b.1) (by omega); rw [show b.1 + (s + 1 - b.1) = s + 1 by omega, ← hstab] at h1
      have hsum : 2 * p + 1 - b.1 = (s + 1 - b.1) + (2 * p + 1 - (s + 1)) := by omega
      rw [hsum, List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]; exact ⟨st (s + 1), h1, hrem_end⟩
    obtain ⟨t, ht⟩ := exists_mul_add_dvd_of_prime hp hc1 hcp (m := 2 * p + 1 - c)
    let len' := a.1 + t * c + (2 * p + 1 - b.1)
    have hlen'_eq : len' = (2 * p + 1 - c) + t * c := by dsimp only [len', c]; omega
    have hacc' : uBad.map some ++ [none] ++ List.replicate len' (some a₀) ∈ M.accepts := by
      rw [FinNFA.mem_accepts_iff]; refine ⟨q₀, hq₀, qf, hqf, ?_⟩
      change qf ∈ M.evalFrom {q₀} ((uBad.map some ++ [none]) ++ List.replicate len' (some a₀))
      rw [FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]; refine ⟨qPre, hqPre_reach, ?_⟩
      have hlen'_split : len' = a.1 + (t * c + (2 * p + 1 - b.1)) := by dsimp only [len']; omega
      have h2 : qf ∈ M.evalFrom {st a.1} (List.replicate (t * c + (2 * p + 1 - b.1)) (some a₀)) := by
        rw [List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]; exact ⟨st a.1, hloop t, hfrom_b⟩
      rw [hlen'_split, List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]; exact ⟨st a.1, hto_a, h2⟩
    rw [hM] at hacc'; rcases hacc' with ⟨u, v, heq', hu_mem | ⟨_, hvmod⟩⟩
    · have hmap : List.replicate len' (some a₀) = (List.replicate len' a₀).map some := by simp
      rw [hmap] at heq'; obtain ⟨rfl, _⟩ := map_some_split_unique uBad u _ _ heq'; exact hu hu_mem
    · have hmap : List.replicate len' (some a₀) = (List.replicate len' a₀).map some := by simp
      rw [hmap] at heq'; obtain ⟨_, hv_eq⟩ := map_some_split_unique uBad u _ _ heq'
      have hlen_v : v.length = len' := by have := congrArg List.length hv_eq; simpa using this.symm
      rw [hlen_v, hlen'_eq] at hvmod; exact hvmod (Nat.dvd_iff_mod_eq_zero.mp ht)
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hwlog i₁ i₂ h heq
  · exact hwlog i₂ i₁ h heq.symm
/-- Lift any `FinNFA A σ` to alphabet `Option A` by accepting every word containing `none` while
preserving exact acceptance of `u.map some` (`(liftOptNFA N).accepts = Set.univ ↔ N.accepts = Set.univ`). -/
def liftOptNFA {A σ : Type} [DecidableEq σ] (N : FinNFA A σ) : FinNFA (Option A) (σ ⊕ Bool) where
  start := N.start.image Sum.inl ∪ {.inr false}
  accept := N.accept.image Sum.inl ∪ {.inr true}
  step s x := match s, x with
    | .inl q, some a => (N.step q a).image Sum.inl
    | .inl _, none => ∅
    | .inr false, some _ => {.inr false}
    | .inr false, none => {.inr true}
    | .inr true, _ => {.inr true}
private theorem liftOptNFA_accepts_univ_iff {A σ : Type} [DecidableEq σ] (N : FinNFA A σ) :
    (liftOptNFA N).accepts = Set.univ ↔ N.accepts = Set.univ := by
  have heval_inl : ∀ (S : Finset σ) (u : List A),
      (liftOptNFA N).evalFrom (S.image Sum.inl) (u.map some) = (N.evalFrom S u).image Sum.inl := by
    intro S u; induction u generalizing S with
    | nil => rfl
    | cons a u ih =>
        simp only [List.map_cons, FinNFA.evalFrom]
        have hst : (liftOptNFA N).stepSet (S.image Sum.inl) (some a) = (N.stepSet S a).image Sum.inl := by
          ext s; rw [FinNFA.stepSet, Finset.mem_biUnion]; constructor
          · rintro ⟨x, hx, hs⟩
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hs
            exact Finset.mem_image.mpr ⟨q', Finset.mem_biUnion.mpr ⟨y, hy, hq'⟩, rfl⟩
          · intro hs
            obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hs; obtain ⟨y, hy, hqy⟩ := Finset.mem_biUnion.mp hq'
            exact ⟨.inl y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, Finset.mem_image.mpr ⟨q', hqy, rfl⟩⟩
        rw [hst]; exact ih (N.stepSet S a)
  have heval_false : ∀ (u : List A),
      (liftOptNFA N).evalFrom {.inr false} (u.map some) = {.inr false} := fun u => by
    induction u with
    | nil => rfl
    | cons _ _ ih =>
        rw [List.map_cons, FinNFA.evalFrom,
          show (liftOptNFA N).stepSet {.inr false} (some _) = {.inr false} by simp [FinNFA.stepSet, liftOptNFA],
          ih]
  have heval_true : ∀ (v : List (Option A)),
      (liftOptNFA N).evalFrom {.inr true} v = {.inr true} := fun v => by
    induction v with
    | nil => rfl
    | cons a _ ih =>
        rw [FinNFA.evalFrom,
          show (liftOptNFA N).stepSet {.inr true} a = {.inr true} by cases a <;> simp [FinNFA.stepSet, liftOptNFA],
          ih]
  constructor
  · intro huniv
    ext u; refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hm : u.map some ∈ (liftOptNFA N).accepts := (by rw [huniv]; trivial); rw [FinNFA.mem_accepts_iff] at hm
    obtain ⟨s₀, hs₀, qf, hqf, hreach⟩ := hm
    simp only [liftOptNFA, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs₀ hqf
    rcases hs₀ with ⟨q₀, hq₀, rfl⟩ | rfl
    · have hsub := heval_inl {q₀} u
      simp only [Finset.image_singleton] at hsub; rw [hsub, Finset.mem_image] at hreach
      obtain ⟨q₁, hq₁, hq₁eq⟩ := hreach
      rcases hqf with ⟨q₂, hq₂, hq₂eq⟩ | hbad
      · have hqeq : q₁ = q₂ := Sum.inl.inj (hq₁eq.trans hq₂eq.symm)
        subst hqeq; rw [FinNFA.mem_accepts_iff]; exact ⟨q₀, hq₀, q₁, hq₂, hq₁⟩
      · exact absurd (hq₁eq.trans hbad) (by simp)
    · rw [heval_false, Finset.mem_singleton] at hreach
      rcases hqf with ⟨_, _, h⟩ | h
      · exact absurd (h.trans hreach) (by simp)
      · exact absurd (hreach.symm.trans h) (by simp)
  · intro huniv
    ext w; refine ⟨fun _ => trivial, fun _ => ?_⟩
    rcases option_list_eq_map_some_or_split w with ⟨u, rfl⟩ | ⟨u, v, rfl⟩
    · have hu : u ∈ N.accepts := by rw [huniv]; trivial
      rw [FinNFA.mem_accepts_iff] at hu ⊢; obtain ⟨q₀, hq₀, q₁, hq₁, hreach⟩ := hu; have hsub := heval_inl {q₀} u
      simp only [Finset.image_singleton] at hsub
      refine ⟨.inl q₀, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩),
        .inl q₁, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q₁, hq₁, rfl⟩), ?_⟩
      rw [hsub]; exact Finset.mem_image.mpr ⟨q₁, hreach, rfl⟩
    · rw [FinNFA.mem_accepts_iff]
      refine ⟨.inr false, by simp [liftOptNFA], .inr true, by simp [liftOptNFA], ?_⟩
      rw [List.append_assoc, FinNFA.evalFrom_append, heval_false, List.singleton_append,
        FinNFA.evalFrom, show (liftOptNFA N).stepSet {.inr false} none = {.inr true} by rfl,
        heval_true]
      exact Finset.mem_singleton_self _
/-- **Gramlich–Schnitger (`2005`/`2007`) `o(n)` `NFA → min-NFA` Inapproximability under `P ≠ PSPACE`:**
for every `L ∈ InPSpace` and every polynomial exponent `K : ℕ`, `L` polynomial-time reduces
(`x ↦ gsGapNFA (liftOptNFA (epsNFAToFinNFA (toNFA (f x)))) (p x) _ none`) to distinguishing
`nsc ≤ 2` (`L x`) from `(x.length + 2) ^ K ≤ p x ≤ nsc` (`¬ L x`), yielding `|Q_N|^{1 - ε}` /
arbitrary `o(|Q_N|)` inapproximability unless `P = PSPACE`. -/
theorem gs07_pspace_nfa_min_inapprox_sublinear :
    ∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
      ∀ K : ℕ, ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
        (C E : ℕ) (σN : List Γ → Type) (_ : ∀ x, Fintype (σN x)) (_ : ∀ x, DecidableEq (σN x))
        (N : ∀ x, FinNFA (Option B) (σN x)) (p : List Γ → ℕ),
        (∀ x, (x.length + 2) ^ K ≤ p x ∧ Nat.Prime (p x)) ∧
        (∀ x, Fintype.card (σN x) ≤ C * (x.length + 1) ^ E + p x + 4) ∧
        (∀ x, (L x → nsc (N x).accepts ≤ 2) ∧ (¬ L x → p x ≤ nsc (N x).accepts)) := by
  classical
  intro Γ _ _ L hL K; obtain ⟨A, instFA, instDA, f, C₀, D₀, hf_sz, hf_univ⟩ := ms72_plain_regex_univ_pspace_hard hL
  let pOf : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes ((n + 2) ^ K))
  have hpSpec : ∀ n, (n + 2) ^ K ≤ pOf n ∧ Nat.Prime (pOf n) :=
    fun n => Classical.choose_spec (Nat.exists_infinite_primes ((n + 2) ^ K))
  let baseNFA : ∀ x : List Γ, FinNFA (Option A) (Fin (toNFA (f x)).numStates ⊕ Bool) :=
    fun x => liftOptNFA (epsNFAToFinNFA (toNFA (f x)))
  refine ⟨Option A, inferInstance, inferInstance, 2 * C₀, D₀,
    fun x => GSGapState (Fin (toNFA (f x)).numStates ⊕ Bool) (pOf x.length),
    fun _ => inferInstance, fun _ => inferInstance,
    fun x => gsGapNFA (baseNFA x) (pOf x.length) (hpSpec x.length).2.two_le none,
    fun x => pOf x.length, fun x => hpSpec x.length, ?_, fun x => ?_⟩
  · intro x
    simp only [GSGapState, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    have hnum : (toNFA (f x)).numStates ≤ 2 * (f x).size := toNFA_numStates_le (f x)
    have hmul : 2 * (f x).size ≤ 2 * C₀ * (x.length + 1) ^ D₀ := by
      have := hf_sz x; calc 2 * (f x).size ≤ 2 * (C₀ * (x.length + 1) ^ D₀) := Nat.mul_le_mul_left 2 this
        _ = 2 * C₀ * (x.length + 1) ^ D₀ := by ring
    omega
  · have hacc_eq : (gsGapNFA (baseNFA x) (pOf x.length) (hpSpec x.length).2.two_le none).accepts =
        gsGapLang (baseNFA x).accepts (pOf x.length) none :=
      gsGapNFA_accepts (baseNFA x) (pOf x.length) (hpSpec x.length).2.two_le none
    have huniv_iff : (baseNFA x).accepts = Set.univ ↔ L x := by
      rw [liftOptNFA_accepts_univ_iff, epsNFAToFinNFA_accepts, hf_univ x]; unfold PlainRegexUniversality; constructor
      · intro h; ext w
        exact ⟨fun _ => trivial, fun _ => (toNFA_accepts_iff (f x) w).mp (by rw [h]; trivial)⟩
      · intro h; change (toNFA (f x)).accepts = (Set.univ : Language A); ext w
        exact ⟨fun _ => trivial, fun _ => (toNFA_accepts_iff (f x) w).mpr (by rw [h]; trivial)⟩
    rw [hacc_eq]; refine ⟨fun hLx => nsc_gsGapLang_le_two_of_univ (baseNFA x) (huniv_iff.mpr hLx) _ _, fun hn => ?_⟩
    have hnot : (baseNFA x).accepts ≠ Set.univ := fun heq => hn (huniv_iff.mp heq)
    have hex : ∃ uBad, uBad ∉ (baseNFA x).accepts := by
      by_contra hall; push Not at hall; exact hnot (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨uBad, huBad⟩ := hex; exact prime_le_nsc_gsGapLang_of_not_univ (baseNFA x) huBad (hpSpec x.length).2 none
end GramlichSchnitgerPSPACE
/-! ## Section 2: Gramlich–Schnitger (`2007`) `√n / polylog n` Inapproximability under `L/poly` PRFs -/
section GramlichSchnitgerPRF
/-- Repeat an `n`-bit block `t` times (`u^t`). -/
def repBlocks (t : ℕ) (u : Word) : Word := (List.replicate t u).flatten
private theorem repBlocks_length (t : ℕ) (u : Word) : (repBlocks t u).length = t * u.length := by
  induction t with
  | zero => simp [repBlocks]
  | succ t ih =>
      unfold repBlocks; rw [List.replicate_succ, List.flatten_cons, List.length_append]
      change u.length + (repBlocks t u).length = (t + 1) * u.length; rw [ih]; ring
private theorem take_repBlocks {t n : ℕ} (ht : 1 ≤ t) {u : Word} (hu : u.length = n) :
    (repBlocks t u).take n = u := by
  have ht' : t = 1 + (t - 1) := by omega
  have hsp : repBlocks t u = u ++ repBlocks (t - 1) u := by
    conv_lhs => rw [ht']
    unfold repBlocks
    rw [List.replicate_add, List.flatten_append, List.replicate_one, List.flatten_cons,
      List.flatten_nil, List.append_nil]
  rw [hsp, List.take_left' hu]
/-- Gramlich–Schnitger PRF-hard language `gsLang n t T` over `{false, true}`:
all words of length `t * n` that are NOT of the form `u^t` with `evalTable n T u = true`. -/
def gsLang (n t : ℕ) (T : Word) : Language Bool :=
  { w | w.length = t * n ∧ ¬ ∃ u : Word, u.length = n ∧ w = repBlocks t u ∧ evalTable n T u = true }
/-- State type for the binary DFA accepting `gsLang n t T` with `≤ 4 * t * n * 2^n + 3` states (`1 ≤ n, 1 ≤ t`). -/
inductive GSDFASig (n t : ℕ) : Type
  | readU (pref : { w : Word // w.length < n })
  | matchRest (u₀ : { w : Word // w.length = n }) (blk : Fin (t - 1)) (pos : Fin n)
  | lenRem (r : Fin ((t - 1) * n + 1))
  deriving DecidableEq
private def gsDFASigEquiv (n t : ℕ) : GSDFASig n t ≃ ({ w : Word // w.length < n } ⊕
        ({ w : Word // w.length = n } × Fin (t - 1) × Fin n) ⊕ Fin ((t - 1) * n + 1)) where
  toFun
    | .readU p => .inl p
    | .matchRest u b p => .inr (.inl (u, b, p))
    | .lenRem r => .inr (.inr r)
  invFun
    | .inl p => .readU p
    | .inr (.inl (u, b, p)) => .matchRest u b p
    | .inr (.inr r) => .lenRem r
  left_inv | .readU _ => rfl | .matchRest _ _ _ => rfl | .lenRem _ => rfl
  right_inv | .inl _ => rfl | .inr (.inl (_, _, _)) => rfl | .inr (.inr _) => rfl
private noncomputable def wordLenLtEquiv (n : ℕ) : { w : Word // w.length < n } ≃ Σ k : Fin n, (Fin k.1 → Bool) where
  toFun w := ⟨⟨w.1.length, w.2⟩, fun i => w.1[i.1]'i.isLt⟩
  invFun p := ⟨List.ofFn p.2, by simp [p.1.isLt]⟩
  left_inv w := Subtype.ext (List.ext_getElem (by simp) fun i hi1 hi2 => by simp)
  right_inv p := by
    obtain ⟨⟨k, hk⟩, f⟩ := p
    dsimp only; refine Sigma.ext (Fin.ext List.length_ofFn) ?_
    refine Function.hfunext (by simp [List.length_ofFn]) fun i j hij => ?_
    have hval : i.1 = j.1 := by
      have := (Fin.heq_ext_iff (by simp [List.length_ofFn])).mp hij
      exact this
    simp [hval]
private noncomputable instance instFintypeWordLenLt (n : ℕ) : Fintype { w : Word // w.length < n } :=
  Fintype.ofEquiv _ (wordLenLtEquiv n).symm
private noncomputable def wordLenEqEquiv (n : ℕ) : { w : Word // w.length = n } ≃ (Fin n → Bool) where
  toFun w i := w.1[i.1]'(by rw [w.2]; exact i.isLt)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := Subtype.ext (List.ext_getElem (by simp [w.2]) fun i hi1 hi2 => by simp)
  right_inv f := by funext i; simp
private noncomputable instance instFintypeWordLenEq (n : ℕ) : Fintype { w : Word // w.length = n } :=
  Fintype.ofEquiv _ (wordLenEqEquiv n).symm
private noncomputable instance instFintypeGSDFASig (n t : ℕ) : Fintype (GSDFASig n t) :=
  Fintype.ofEquiv _ (gsDFASigEquiv n t).symm
private theorem card_wordLenLt_le (n : ℕ) : Fintype.card { w : Word // w.length < n } ≤ 2 ^ n := by classical
  rw [Fintype.card_congr (wordLenLtEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum : ∀ m : ℕ, ∑ k : Fin m, 2 ^ k.1 < 2 ^ m := by intro m; induction m with
    | zero => simp
    | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.pow_succ]; omega
  exact Nat.le_of_lt (hsum n)
private theorem card_wordLenEq (n : ℕ) : Fintype.card { w : Word // w.length = n } = 2 ^ n := by classical
  rw [Fintype.card_congr (wordLenEqEquiv n), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
/-- Exact binary DFA recognizing `gsLang n t T` with `O(t · n · 2^n)` states (`1 ≤ n, 1 ≤ t`). -/
def gsDFA (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (T : Word) : FinDFA Bool (Option (GSDFASig n t)) where
  start := some (.readU ⟨[], hn⟩)
  accept q := decide (q = some (.lenRem ⟨0, by omega⟩))
  step q b := match q with
    | none => none
    | some (.lenRem r) => if h : 0 < r.1 then some (.lenRem ⟨r.1 - 1, by omega⟩) else none
    | some (.readU p) =>
        if h : (p.1 ++ [b]).length < n then some (.readU ⟨p.1 ++ [b], h⟩)
        else
          have hu : (p.1 ++ [b]).length = n := by
            have hp2 : p.1.length < n := p.2
            have hlen : (p.1 ++ [b]).length = p.1.length + 1 := (by simp); rw [hlen] at h ⊢; omega
          if evalTable n T (p.1 ++ [b]) = false then some (.lenRem ⟨(t - 1) * n, by omega⟩)
          else if ht1 : 1 < t then some (.matchRest ⟨p.1 ++ [b], hu⟩ ⟨0, by omega⟩ ⟨0, hn⟩)
          else none
    | some (.matchRest u₀ blk pos) =>
        if b ≠ u₀.1[pos.1]'(by rw [u₀.2]; exact pos.isLt) then
          some (.lenRem ⟨(t - 2 - blk.1) * n + (n - 1 - pos.1), by
            have h1 := blk.isLt; have h2 := pos.isLt
            calc (t - 2 - blk.1) * n + (n - 1 - pos.1) ≤ (t - 2) * n + (n - 1) :=
                  Nat.add_le_add (Nat.mul_le_mul_right n (by omega)) (by omega)
              _ < (t - 1) * n + 1 := by
                have ht2 : 2 ≤ t := by omega
                rw [show t - 1 = (t - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega⟩)
        else if hp : pos.1 + 1 < n then some (.matchRest u₀ blk ⟨pos.1 + 1, hp⟩)
        else if hb : blk.1 + 1 < t - 1 then some (.matchRest u₀ ⟨blk.1 + 1, hb⟩ ⟨0, hn⟩)
        else none
/-- Binary DFA state-count bound: `|Q(gsDFA n t T)| ≤ 4 * t * n * 2^n + 3`. -/
theorem gsDFA_card_le (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    Fintype.card (Option (GSDFASig n t)) ≤ 4 * t * n * 2 ^ n + 3 := by
  classical
  rw [Fintype.card_option, Fintype.card_congr (gsDFASigEquiv n t)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_wordLenEq]; have hlt := card_wordLenLt_le n
  have h1 : 2 ^ n ≤ t * n * 2 ^ n := Nat.le_mul_of_pos_left _ (Nat.mul_pos ht hn)
  have h2 : 2 ^ n * ((t - 1) * n) ≤ t * n * 2 ^ n := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h3 : (t - 1) * n ≤ t * n * 2 ^ n := by
    have : (t - 1) * n ≤ t * n := Nat.mul_le_mul_right _ (by omega)
    exact le_trans this (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  nlinarith
private theorem gsDFA_evalFrom_none (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (T : Word) :
    ∀ w : Word, (gsDFA n t hn ht T).evalFrom none w = none
  | [] => rfl
  | _ :: w => by rw [finDFA_evalFrom_cons]; exact gsDFA_evalFrom_none n t hn ht T w
private theorem gsDFA_evalFrom_lenRem (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (T : Word) :
    ∀ (r : ℕ) (hr : r ≤ (t - 1) * n) (v : Word),
      (gsDFA n t hn ht T).evalFrom (some (.lenRem ⟨r, by omega⟩)) v = some (.lenRem ⟨0, by omega⟩) ↔
        v.length = r
  | 0, hr, [] => by simp [finDFA_evalFrom_nil]
  | 0, hr, b :: v => by
      rw [finDFA_evalFrom_cons]
      have hst : (gsDFA n t hn ht T).step (some (.lenRem ⟨0, by omega⟩)) b = none := by simp [gsDFA]
      rw [hst, gsDFA_evalFrom_none]; simp
  | r + 1, hr, [] => by simp [finDFA_evalFrom_nil]
  | r + 1, hr, b :: v => by
      rw [finDFA_evalFrom_cons]
      have hst : (gsDFA n t hn ht T).step (some (.lenRem ⟨r + 1, by omega⟩)) b =
          some (.lenRem ⟨r, by omega⟩) := by
        simp only [gsDFA, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hst, gsDFA_evalFrom_lenRem n t hn ht T r (by omega) v, List.length_cons]; omega
private theorem gsDFA_evalFrom_readU (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (T : Word) :
    ∀ (m : ℕ) (hm : m < n) (p : Word) (hp : p.length = m) (v : Word) (hv : m + v.length = n),
      (gsDFA n t hn ht T).evalFrom (some (.readU ⟨p, by omega⟩)) v =
        if evalTable n T (p ++ v) = false then some (.lenRem ⟨(t - 1) * n, by omega⟩)
        else if ht1 : 1 < t then
          some (.matchRest ⟨p ++ v, by simp only [List.length_append, hp, hv]⟩ ⟨0, by omega⟩ ⟨0, hn⟩)
        else none := by
  intro m hm p hp v hv; induction v generalizing m p with
  | nil => simp only [List.length_nil, Nat.add_zero] at hv; omega
  | cons b v ih =>
      rcases eq_or_lt_of_le (by simp only [List.length_cons] at hv; omega : m + 1 ≤ n) with heq | hlt
      · have hnil : v = [] := by apply List.eq_nil_of_length_eq_zero; simp only [List.length_cons] at hv; omega
        subst hnil; rw [finDFA_evalFrom_cons, finDFA_evalFrom_nil]
        have hnotlt : ¬ (p ++ [b]).length < n := by simp [hp, heq]
        have hst : (gsDFA n t hn ht T).step (some (.readU ⟨p, by omega⟩)) b =
            if evalTable n T (p ++ [b]) = false then some (.lenRem ⟨(t - 1) * n, by omega⟩)
            else if ht1 : 1 < t then
              some (.matchRest ⟨p ++ [b], by simp [hp, heq]⟩ ⟨0, by omega⟩ ⟨0, hn⟩)
            else none := by
          dsimp only [gsDFA]; simp only [hnotlt, ↓reduceDIte]
        rw [hst]
      · rw [finDFA_evalFrom_cons]
        have hlt' : (p ++ [b]).length < n := by simp [hp, hlt]
        have hst : (gsDFA n t hn ht T).step (some (.readU ⟨p, by omega⟩)) b =
            some (.readU ⟨p ++ [b], hlt'⟩) := by
          dsimp only [gsDFA]; simp only [hlt', ↓reduceDIte]
        rw [hst]; have ih' := ih (m + 1) hlt (p ++ [b]) (by simp [hp]) (by simp only [List.length_cons] at hv; omega)
        simpa [List.append_assoc] using ih'
private theorem gsDFA_evalFrom_readU_short (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (T : Word) :
    ∀ (m : ℕ) (hm : m < n) (p : Word) (hp : p.length = m) (v : Word) (_hv : m + v.length < n),
      ∃ p' : { w : Word // w.length < n },
        (gsDFA n t hn ht T).evalFrom (some (.readU ⟨p, by omega⟩)) v = some (.readU p') := by
  intro m hm p hp v hv; induction v generalizing m p with
  | nil => exact ⟨⟨p, by omega⟩, rfl⟩
  | cons b v ih =>
      simp only [finDFA_evalFrom_cons]; dsimp only [gsDFA]
      have hlt : (p ++ [b]).length < n := by simp only [List.length_cons] at hv; simp [hp]; omega
      simp only [hlt, ↓reduceDIte]
      exact ih (m + 1) (by simp only [List.length_cons] at hv; omega) (p ++ [b]) (by simp [hp])
        (by simp only [List.length_cons] at hv; omega)
private theorem gsDFA_evalFrom_matchRest (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (T : Word)
    (u₀ : { w : Word // w.length = n }) :
    ∀ (w : Word) (blk : Fin (t - 1)) (pos : Fin n),
      (gsDFA n t hn ht T).evalFrom (some (.matchRest u₀ blk pos)) w = some (.lenRem ⟨0, by omega⟩) ↔
        w.length = (t - 2 - blk.1) * n + (n - pos.1) ∧
          ∃ (k : ℕ) (hk : k < w.length),
            w[k]'hk ≠ u₀.1[(pos.1 + k) % n]'(by rw [u₀.2]; exact Nat.mod_lt _ hn) := by
  intro w; induction w with
  | nil =>
      intro blk pos
      simp only [finDFA_evalFrom_nil, List.length_nil, Option.some.injEq, reduceCtorEq, false_iff, not_and]
      intro hlen; have := pos.isLt; omega
  | cons b w ih =>
      intro blk pos; rw [finDFA_evalFrom_cons]
      by_cases hne : b ≠ u₀.1[pos.1]'(by rw [u₀.2]; exact pos.isLt)
      · have hst : (gsDFA n t hn ht T).step (some (.matchRest u₀ blk pos)) b =
            some (.lenRem ⟨(t - 2 - blk.1) * n + (n - 1 - pos.1), by
              have h1 := blk.isLt; have h2 := pos.isLt
              calc (t - 2 - blk.1) * n + (n - 1 - pos.1) ≤ (t - 2) * n + (n - 1) :=
                    Nat.add_le_add (Nat.mul_le_mul_right n (by omega)) (by omega)
                _ < (t - 1) * n + 1 := by
                    have ht2 : 2 ≤ t := by omega
                    rw [show t - 1 = (t - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega⟩) := by
          dsimp only [gsDFA]; split_ifs with hne'; exact rfl; exact absurd hne hne'
        rw [hst, gsDFA_evalFrom_lenRem n t hn ht T _ (by
          have h1 := blk.isLt; have h2 := pos.isLt
          calc (t - 2 - blk.1) * n + (n - 1 - pos.1) ≤ (t - 2) * n + (n - 1) :=
                Nat.add_le_add (Nat.mul_le_mul_right n (by omega)) (by omega)
            _ ≤ (t - 1) * n := by
              have ht2 : 2 ≤ t := by omega
              rw [show t - 1 = (t - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega) w]
        simp only [List.length_cons]; constructor
        · intro hlen; refine ⟨by have := pos.isLt; omega, 0, by omega, ?_⟩
          simpa [Nat.mod_eq_of_lt pos.isLt] using hne
        · rintro ⟨hlen, _⟩; have := pos.isLt; omega
      · have heq : b = u₀.1[pos.1]'(by rw [u₀.2]; exact pos.isLt) := of_not_not hne
        by_cases hpos : pos.1 + 1 < n
        · have hst : (gsDFA n t hn ht T).step (some (.matchRest u₀ blk pos)) b =
              some (.matchRest u₀ blk ⟨pos.1 + 1, hpos⟩) := by
            dsimp only [gsDFA]; simp only [hne, ↓reduceIte, hpos, ↓reduceDIte]
          rw [hst, ih blk ⟨pos.1 + 1, hpos⟩]; simp only [List.length_cons]; constructor
          · rintro ⟨hlen, k, hk, hmis⟩
            refine ⟨by omega, k + 1, by omega, ?_⟩; rw [show pos.1 + (k + 1) = (pos.1 + 1) + k by omega]; exact hmis
          · rintro ⟨hlen, k, hk, hmis⟩
            refine ⟨by omega, ?_⟩; cases k with
            | zero => simp [Nat.mod_eq_of_lt pos.isLt] at hmis; exact absurd heq hmis
            | succ k => refine ⟨k, by omega, ?_⟩; rw [show (pos.1 + 1) + k = pos.1 + (k + 1) by omega]; exact hmis
        · by_cases hblk : blk.1 + 1 < t - 1
          · have hst : (gsDFA n t hn ht T).step (some (.matchRest u₀ blk pos)) b =
                some (.matchRest u₀ ⟨blk.1 + 1, hblk⟩ ⟨0, hn⟩) := by
              dsimp only [gsDFA]; simp only [hne, ↓reduceIte, hpos, ↓reduceDIte, hblk]
            have hpos1 : pos.1 + 1 = n := (by have := pos.isLt; omega); rw [hst, ih ⟨blk.1 + 1, hblk⟩ ⟨0, hn⟩]
            simp only [List.length_cons]
            have hmul : (t - 2 - (blk.1 + 1)) * n + (n - 0) = (t - 2 - blk.1) * n := by
              have ht2 : t - 2 - blk.1 = (t - 2 - (blk.1 + 1)) + 1 := by have := blk.isLt; omega
              rw [ht2, Nat.add_mul, Nat.one_mul]; omega
            constructor
            · rintro ⟨hlen, k, hk, hmis⟩
              refine ⟨by omega, k + 1, by omega, ?_⟩
              have hmod : (pos.1 + (k + 1)) % n = (0 + k) % n := by
                rw [show pos.1 + (k + 1) = n + k by omega, Nat.add_mod_left]; simp
              simpa [hmod] using hmis
            · rintro ⟨hlen, k, hk, hmis⟩
              refine ⟨by omega, ?_⟩; cases k with
              | zero => simp [Nat.mod_eq_of_lt pos.isLt] at hmis; exact absurd heq hmis
              | succ k =>
                  have hmod : (pos.1 + (k + 1)) % n = (0 + k) % n := by
                    rw [show pos.1 + (k + 1) = n + k by omega, Nat.add_mod_left]; simp
                  exact ⟨k, by omega, by simpa [hmod] using hmis⟩
          · have hst : (gsDFA n t hn ht T).step (some (.matchRest u₀ blk pos)) b = none := by
              dsimp only [gsDFA]; simp only [hne, ↓reduceIte, hpos, ↓reduceDIte, hblk]
            have hpos1 : pos.1 + 1 = n := by have := pos.isLt; omega
            have hblk1 : blk.1 + 1 = t - 1 := (by have := blk.isLt; omega); rw [hst, gsDFA_evalFrom_none]
            simp only [reduceCtorEq, false_iff, not_and, List.length_cons]; rintro hlen ⟨k, hk, hmis⟩
            have hw0 : w.length = 0 := by
              have hsub : t - 2 - blk.1 = 0 := by omega
              rw [hsub] at hlen; omega
            have hk0 : k = 0 := (by omega); subst hk0; simp [Nat.mod_eq_of_lt pos.isLt] at hmis; exact hmis heq
private theorem eq_repBlocks_iff {n : ℕ} (hn : 1 ≤ n) (u₀ : Word) (hu₀ : u₀.length = n) :
    ∀ (m : ℕ) (v : Word), v.length = m * n →
      (v = repBlocks m u₀ ↔ ∀ (k : ℕ) (hk : k < v.length),
        v[k]'hk = u₀[k % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn)) := by
  intro m; induction m with
  | zero =>
      intro v hv; have hnil : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv)
      subst hnil; simp [repBlocks]
  | succ m ih =>
      intro v hv; have hlen_n : n ≤ v.length := by rw [hv, Nat.succ_mul]; omega
      have hdrop_len : (v.drop n).length = m * n := by rw [List.length_drop, hv, Nat.succ_mul]; omega
      have htake_len : (v.take n).length = n := List.length_take_of_le hlen_n; constructor
      · intro hrep k hk
        subst hrep; have hsp : repBlocks (m + 1) u₀ = u₀ ++ repBlocks m u₀ := by
          unfold repBlocks; rw [List.replicate_succ, List.flatten_cons]
        have hk' : k < (u₀ ++ repBlocks m u₀).length := (by rwa [← hsp]); let lhs := repBlocks (m + 1) u₀
        by_cases hkn : k < n
        · have hkn_u : k < u₀.length := by rw [hu₀]; exact hkn
          have h1 : lhs[k]'hk = u₀[k]'hkn_u := by
            dsimp only [lhs]; simp only [hsp]; rw [List.getElem_append_left (by omega)]
          have hmod_u : u₀[k]'hkn_u = u₀[k % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn) := by
            congr 1; exact (Nat.mod_eq_of_lt hkn).symm
          exact h1.trans hmod_u
        · have hm_len : k - n < (repBlocks m u₀).length := by
            have := congrArg List.length hsp; simp only [List.length_append, hu₀] at this; omega
          let rhs := repBlocks m u₀; have h1 : lhs[k]'hk = rhs[k - n]'hm_len := by
            dsimp only [lhs, rhs]; simp only [hsp]; rw [List.getElem_append_right (by omega)]; simp [hu₀]
          have ih' := (ih (repBlocks m u₀) (by rw [repBlocks_length, hu₀])).mp rfl
            (k - n) (by rw [repBlocks_length, hu₀]; simp only [List.length_append, hu₀,
              repBlocks_length] at hk'; omega)
          have hmod : (k - n) % n = k % n := (Nat.mod_eq_sub_mod (by omega : n ≤ k)).symm
          have hmod_u : u₀[(k - n) % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn) =
              u₀[k % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn) := by congr 1
          exact h1.trans (ih'.trans hmod_u)
      · intro hall
        have hsp : repBlocks (m + 1) u₀ = u₀ ++ repBlocks m u₀ := by
          unfold repBlocks; rw [List.replicate_succ, List.flatten_cons]
        rw [hsp, ← List.take_append_drop n v]; congr 1
        · refine List.ext_getElem (by rw [htake_len, hu₀]) fun i hi1 hi2 => ?_
          rw [List.getElem_take]; have h1 := hall i (by rw [htake_len] at hi1; exact Nat.lt_of_lt_of_le hi1 hlen_n)
          have hmod : i % n = i := Nat.mod_eq_of_lt (by omega); exact h1.trans (by congr 1)
        · refine (ih (v.drop n) hdrop_len).mpr fun k hk => ?_
          rw [List.getElem_drop]; have hlen_v : v.length = (v.take n).length + (v.drop n).length := by
            rw [← List.length_append, List.take_append_drop]
          have h1 := hall (n + k) (by rw [hlen_v, htake_len, hdrop_len]; omega)
          exact h1.trans (by congr 1; exact Nat.add_mod_left n k)
/-- Exact language acceptance of `gsDFA n t hn ht T`. -/
theorem gsDFA_accepts (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (T : Word) :
    (gsDFA n t hn ht T).accepts = gsLang n t T := by
  ext w; rw [finDFA_mem_accepts_iff, finDFA_eval_eq]
  change decide ((gsDFA n t hn ht T).evalFrom (some (.readU ⟨[], hn⟩)) w = some (.lenRem ⟨0, by omega⟩)) = true ↔ _
  rw [decide_eq_true_eq]; by_cases hwn : w.length < n
  · constructor
    · intro hev
      obtain ⟨p', hp'⟩ := gsDFA_evalFrom_readU_short n t hn ht T 0 hn [] rfl w (by omega); rw [hp'] at hev; cases hev
    · rintro ⟨hlen, _⟩
      have : n ≤ t * n := Nat.le_mul_of_pos_left _ ht; omega
  · have hn_le : n ≤ w.length := by omega
    let u₀ := w.take n; let rest := w.drop n; have hu₀ : u₀.length = n := List.length_take_of_le hn_le
    have hsplit : w = u₀ ++ rest := (List.take_append_drop n w).symm
    have hread : (gsDFA n t hn ht T).evalFrom (some (.readU ⟨[], hn⟩)) u₀ =
        if evalTable n T u₀ = false then some (.lenRem ⟨(t - 1) * n, by omega⟩)
        else if ht1 : 1 < t then some (.matchRest ⟨u₀, hu₀⟩ ⟨0, by omega⟩ ⟨0, hn⟩)
        else none := by
      simpa using gsDFA_evalFrom_readU n t hn ht T 0 hn [] rfl u₀ (by simp [hu₀])
    have hev_eq : (gsDFA n t hn ht T).evalFrom (some (.readU ⟨[], hn⟩)) w =
        (gsDFA n t hn ht T).evalFrom ((gsDFA n t hn ht T).evalFrom (some (.readU ⟨[], hn⟩)) u₀) rest := by
      conv_lhs => rw [hsplit, finDFA_evalFrom_append]
    rw [hev_eq, hread]; by_cases hTu : evalTable n T u₀ = false
    · simp only [hTu, ↓reduceIte, gsDFA_evalFrom_lenRem n t hn ht T ((t - 1) * n) (le_refl _) rest]
      constructor
      · intro hrest
        have hwlen : w.length = t * n := by
          have := congrArg List.length hsplit
          have htn : n + (t - 1) * n = t * n := by
            calc n + (t - 1) * n = 1 * n + (t - 1) * n := by ring
              _ = (1 + (t - 1)) * n := (Nat.add_mul 1 (t - 1) n).symm
              _ = t * n := by rw [Nat.add_sub_of_le ht]
          rw [this, List.length_append, hu₀, hrest, htn]
        refine ⟨hwlen, ?_⟩; rintro ⟨u, hu, rfl, htrue⟩; have hu_eq : u = u₀ := (take_repBlocks ht hu).symm
        rw [hu_eq, hTu] at htrue; cases htrue
      · rintro ⟨hwlen, _⟩
        have hlen_sum : u₀.length + rest.length = w.length := by
          have := congrArg List.length hsplit; rw [this, List.length_append]
        have : t * n = n + (t - 1) * n := by
          calc t * n = (1 + (t - 1)) * n := by rw [Nat.add_sub_of_le ht]
            _ = n + (t - 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        omega
    · have hTu' : evalTable n T u₀ = true := Bool.eq_true_of_not_eq_false hTu
      rw [hTu']; simp only [Bool.true_eq_false, ↓reduceIte]; by_cases ht1 : 1 < t
      · simp only [ht1, ↓reduceDIte]
        rw [gsDFA_evalFrom_matchRest n t hn ht T ⟨u₀, hu₀⟩ rest ⟨0, by omega⟩ ⟨0, hn⟩]; simp only [Nat.sub_zero]
        have hmul : (t - 2) * n + n = (t - 1) * n := by
          calc (t - 2) * n + n = (t - 2) * n + 1 * n := by ring
            _ = (t - 2 + 1) * n := (Nat.add_mul (t - 2) 1 n).symm
            _ = (t - 1) * n := by rw [show t - 2 + 1 = t - 1 by omega]
        constructor
        · rintro ⟨hrest, k, hk, hmis⟩
          have hwlen : w.length = t * n := by
            have := congrArg List.length hsplit
            have htn : n + (t - 1) * n = t * n := by
              calc n + (t - 1) * n = 1 * n + (t - 1) * n := by ring
                _ = (1 + (t - 1)) * n := (Nat.add_mul 1 (t - 1) n).symm
                _ = t * n := by rw [Nat.add_sub_of_le ht]
            rw [this, List.length_append, hu₀, hrest, hmul, htn]
          refine ⟨hwlen, ?_⟩; rintro ⟨u, hu, rfl, _⟩; have hu_eq : u = u₀ := (take_repBlocks ht hu).symm
          have hrest_rep : rest = repBlocks (t - 1) u₀ := by
            have htot : u₀ ++ rest = u₀ ++ repBlocks (t - 1) u₀ := by
              rw [← hsplit, ← hu_eq]
              have ht_sp : t = 1 + (t - 1) := (Nat.add_sub_of_le ht).symm
              conv_lhs => rw [ht_sp, repBlocks, List.replicate_add,
                List.flatten_append, List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]
              rfl
            exact List.append_cancel_left htot
          have hall := (eq_repBlocks_iff hn u₀ hu₀ (t - 1) rest (by omega)).mp hrest_rep k hk
          exact hmis (by simpa only [Nat.zero_add] using hall)
        · rintro ⟨hwlen, hnot⟩
          have hrest : rest.length = (t - 2) * n + n := by
            have h1 := congrArg List.length hsplit; rw [List.length_append, hu₀] at h1
            have : t * n = n + (t - 1) * n := by
              calc t * n = (1 + (t - 1)) * n := by rw [Nat.add_sub_of_le ht]
                _ = n + (t - 1) * n := by rw [Nat.add_mul, Nat.one_mul]
            omega
          refine ⟨hrest, ?_⟩; by_contra hnone; push Not at hnone
          have hall : ∀ (k : ℕ) (hk : k < rest.length),
              rest[k]'hk = u₀[k % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn) := fun k hk => by
            have hnk := hnone k hk; rw [Nat.zero_add] at hnk; exact hnk
          have hrest_rep := (eq_repBlocks_iff hn u₀ hu₀ (t - 1) rest (by omega)).mpr hall
          apply hnot ⟨u₀, hu₀, ?_, hTu'⟩; rw [hsplit, hrest_rep]
          have ht_sp : t = 1 + (t - 1) := (Nat.add_sub_of_le ht).symm
          conv_rhs => rw [ht_sp, repBlocks, List.replicate_add,
            List.flatten_append, List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]
          rfl
      · simp only [ht1, ↓reduceDIte]
        constructor
        · intro h; rw [gsDFA_evalFrom_none n t hn ht T rest] at h; cases h
        · rintro ⟨hwlen, hnot⟩
          exfalso
          have ht_eq : t = 1 := (by omega); subst ht_eq
          have hrest0 : rest = [] := by
            apply List.eq_nil_of_length_eq_zero
            have h1 := congrArg List.length hsplit; rw [List.length_append, hu₀] at h1; omega
          have hw_eq : w = repBlocks 1 u₀ := (by rw [hsplit, hrest0, List.append_nil]; simp [repBlocks])
          exact hnot ⟨u₀, hu₀, hw_eq, hTu'⟩
/-- Compact finite code representing an arbitrary `s`-state binary `FinNFA` over `Bool`. -/
abbrev SmallBoolNFACode (s : ℕ) := (Fin s → Bool) × (Fin s → Bool) × (Fin s → Bool → Fin s → Bool)
/-- Realize a `SmallBoolNFACode s` as a `FinNFA Bool (Fin s)`. -/
def SmallBoolNFACode.toFinNFA {s : ℕ} (c : SmallBoolNFACode s) : FinNFA Bool (Fin s) where
  start := Finset.univ.filter fun q => c.1 q
  accept := Finset.univ.filter fun q => c.2.1 q
  step q b := Finset.univ.filter fun q' => c.2.2 q b q'
private theorem card_smallBoolNFACode (s : ℕ) : Fintype.card (SmallBoolNFACode s) = 2 ^ (2 * s * s + 2 * s) := by
  simp only [SmallBoolNFACode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [show 2 ^ s * (2 ^ s * ((2 ^ s) ^ 2) ^ s) = 2 ^ (s + (s + s * 2 * s)) by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring]
  congr 1; ring
private theorem embed_finNFA_to_smallCode {σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA Bool σ) {s : ℕ} (_hk1 : 1 ≤ Fintype.card σ) (hks : Fintype.card σ ≤ s) :
    ∃ c : SmallBoolNFACode s, c.toFinNFA.accepts = N.accepts := by
  classical
  let e := Fintype.equivFin σ; let k := Fintype.card σ
  let f : Fin s → Option σ := fun i => if h : i.1 < k then some (e.symm ⟨i.1, h⟩) else none
  let c : SmallBoolNFACode s :=
    (fun i => match f i with | some q => decide (q ∈ N.start) | none => false,
     fun i => match f i with | some q => decide (q ∈ N.accept) | none => false,
     fun i b j => match f i, f j with | some q, some q' => decide (q' ∈ N.step q b) | _, _ => false)
  refine ⟨c, ?_⟩; have hlift : ∀ (S : Finset σ) (w : Word),
      c.toFinNFA.evalFrom (Finset.univ.filter fun i => match f i with | some q => decide (q ∈ S) | none => false) w =
        Finset.univ.filter fun i => match f i with | some q => decide (q ∈ N.evalFrom S w) | none => false := by
    intro S w; induction w generalizing S with
    | nil => rfl
    | cons b w ih =>
        rw [FinNFA.evalFrom, FinNFA.evalFrom]
        have hst : c.toFinNFA.stepSet
            (Finset.univ.filter fun i => match f i with | some q => decide (q ∈ S) | none => false) b =
            Finset.univ.filter fun j => match f j with | some q' => decide (q' ∈ N.stepSet S b) | none => false := by
          ext j
          simp only [FinNFA.stepSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            SmallBoolNFACode.toFinNFA]
          constructor
          · rintro ⟨i, hi, hij⟩
            cases hfi : f i with
            | none => simp [hfi] at hi
            | some q =>
                cases hfj : f j with
                | none => simp [c, hfi, hfj] at hij
                | some q' =>
                    simp only [hfi, decide_eq_true_eq] at hi; simp only [c, hfi, hfj, decide_eq_true_eq] at hij
                    simp only [decide_eq_true_eq]; exact ⟨q, hi, hij⟩
          · intro hj
            cases hfj : f j with
            | none => simp [hfj] at hj
            | some q' =>
                simp only [hfj, decide_eq_true_eq] at hj; obtain ⟨q, hqS, hqq'⟩ := hj
                let i : Fin s := ⟨(e q).1, lt_of_lt_of_le (e q).isLt hks⟩
                have hfi : f i = some q := by
                  have hlt_eq : i.1 < k := (e q).isLt
                  simp only [f, hlt_eq, ↓reduceDIte, i, Fin.eta, Equiv.symm_apply_apply]
                exact ⟨i, by simp [hfi, hqS], by simp [c, hfi, hfj, hqq']⟩
        rw [hst]; exact ih (N.stepSet S b)
  ext w; simp only [FinNFA.accepts, FinNFA.acceptsFrom, Finset.Nonempty, Finset.mem_inter]; have h0 := hlift N.start w
  change (∃ x, x ∈ c.toFinNFA.evalFrom c.toFinNFA.start w ∧ x ∈ c.toFinNFA.accept) ↔
    (∃ x, x ∈ N.evalFrom N.start w ∧ x ∈ N.accept)
  have hc_start : c.toFinNFA.start =
      Finset.univ.filter fun i => match f i with | some q => decide (q ∈ N.start) | none => false := by
    ext i; simp only [SmallBoolNFACode.toFinNFA, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [c]; cases f i <;> simp
  rw [hc_start, h0]; constructor
  · rintro ⟨j, hj1, hj2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SmallBoolNFACode.toFinNFA, c] at hj1 hj2
    cases hfj : f j with
    | none => simp [hfj] at hj1
    | some q => simp only [hfj, decide_eq_true_eq] at hj1 hj2; exact ⟨q, hj1, hj2⟩
  · rintro ⟨q, hq1, hq2⟩
    let j : Fin s := ⟨(e q).1, lt_of_lt_of_le (e q).isLt hks⟩
    have hfj : f j = some q := by
      have hlt_eq : j.1 < k := (e q).isLt
      simp only [f, hlt_eq, ↓reduceDIte, j, Fin.eta, Equiv.symm_apply_apply]
    exact ⟨j, by simp [hfj, hq1], by simp [SmallBoolNFACode.toFinNFA, c, hfj, hq2]⟩
private theorem gsLang_nonempty_of_two_le {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) (T : Word) :
    ∃ w : Word, w ∈ gsLang n t T := by
  let u₀ := List.replicate n false; let u₁ := List.replicate n true; let w := u₀ ++ repBlocks (t - 1) u₁
  refine ⟨w, ?_, ?_⟩
  · simp only [w, List.length_append, List.length_replicate, repBlocks_length, u₀, u₁]
    conv_rhs => rw [show t = 1 + (t - 1) by omega, Nat.add_mul, Nat.one_mul]
  · rintro ⟨u, hu, heq, _⟩
    have hsp : repBlocks t u = u ++ repBlocks (t - 1) u := by
      have ht1 : t = 1 + (t - 1) := by omega
      conv_lhs => rw [ht1]
      simp [repBlocks, List.replicate_add]
    rw [hsp] at heq; have htake := congrArg (List.take n) heq
    rw [List.take_left' (by simp [u₀]), List.take_left' hu] at htake; have hdrop := congrArg (List.drop n) heq
    rw [List.drop_left' (by simp [u₀]), List.drop_left' hu] at hdrop; have hdrop_take := congrArg (List.take n) hdrop
    have ht2 : t - 1 = 1 + (t - 2) := by omega
    have hsp2 : repBlocks (t - 1) u₁ = u₁ ++ repBlocks (t - 2) u₁ := by
      conv_lhs => rw [ht2]
      simp [repBlocks, List.replicate_add]
    have hsp3 : repBlocks (t - 1) u = u ++ repBlocks (t - 2) u := by
      conv_lhs => rw [ht2]
      simp [repBlocks, List.replicate_add]
    rw [hsp2, hsp3, List.take_left' (by simp [u₁]), List.take_left' hu] at hdrop_take
    have h0 := congrArg (fun xs => xs.getD 0 false) (htake.trans hdrop_take.symm)
    simp only [u₀, u₁, List.getD_eq_getElem?_getD, List.getElem?_replicate] at h0; have hlt0 : 0 < n := hn
    simp [hlt0] at h0
/-- **Uniform Majority Lower Bound (`gs_uniform_majority_hard`):**
for `1 ≤ n`, `2 ≤ t`, `1 ≤ s`, and `2 * s^2 + 2 * s + 1 ≤ 2^n`, at least half (`2^(2^n - 1)`)
of all `2^(2^n)` truth tables `T` in `allTruthTables n` satisfy **`s < nsc (gsLang n t T)`**. -/
theorem gs_uniform_majority_hard {n t s : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) (_hs : 1 ≤ s)
    (hs_bound : 2 * s * s + 2 * s + 1 ≤ 2 ^ n) :
    2 ^ (2 ^ n - 1) ≤
      ((allTruthTables n).filter fun T => by classical exact decide (s < nsc (gsLang n t T))).length := by
  classical
  let bad := (allTruthTables n).filter fun T => decide (nsc (gsLang n t T) ≤ s)
  let decode : SmallBoolNFACode s → Word := fun c =>
    (wordsOfLen n).map fun u => decide (repBlocks t u ∉ c.toFinNFA.accepts)
  have hcov : bad.toFinset ⊆ (Finset.univ : Finset (SmallBoolNFACode s)).image decode := by
    intro T hT
    simp only [bad, List.mem_toFinset, List.mem_filter, mem_allTruthTables_iff, decide_eq_true_eq] at hT
    obtain ⟨hTlen, hle⟩ := hT
    have hex : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA Bool σ),
        N.accepts = gsLang n t T ∧ Fintype.card σ = nsc (gsLang n t T) := by
      have hne : { m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA Bool σ),
          N.accepts = gsLang n t T ∧ Fintype.card σ = m }.Nonempty := by
        refine ⟨Fintype.card (Option (GSDFASig n t)), Option (GSDFASig n t), inferInstance, inferInstance,
          (gsDFA n t hn (by omega) T).toFinNFA, by rw [FinDFA.toFinNFA_accepts, gsDFA_accepts], rfl⟩
      exact Nat.sInf_mem hne
    obtain ⟨σ, _, _, N, hNacc, hcard⟩ := hex
    have hk1 : 1 ≤ Fintype.card σ := by
      by_contra h0; have h0' : Fintype.card σ = 0 := by omega
      have hemp : IsEmpty σ := Fintype.card_eq_zero_iff.mp h0'; obtain ⟨w, hw⟩ := gsLang_nonempty_of_two_le hn ht T
      rw [← hNacc, FinNFA.mem_accepts_iff] at hw; obtain ⟨q, _⟩ := hw; exact hemp.false q
    obtain ⟨c, hc⟩ := embed_finNFA_to_smallCode N (s := s) hk1 (by omega); rw [hNacc] at hc
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ c, ?_⟩; rw [← map_evalTable_eq_of_length hTlen]
    refine List.map_congr_left fun u hu => ?_; have hu_len : u.length = n := (mem_wordsOfLen_iff n u).mp hu; rw [hc]
    by_cases hrep : repBlocks t u ∈ gsLang n t T
    · have hfalse : evalTable n T u = false := by
        by_contra htrue; have htrue' := Bool.eq_true_of_not_eq_false htrue
        exact hrep.2 ⟨u, hu_len, rfl, htrue'⟩
      simp [hrep, hfalse]
    · have htrue : evalTable n T u = true := by
        by_contra hfalse; apply hrep
        refine ⟨by rw [repBlocks_length, hu_len], ?_⟩; rintro ⟨u', hu', heq, htrue'⟩
        have heq' : u = u' := by
          have := congrArg (List.take n) heq
          rwa [take_repBlocks (by omega) hu_len, take_repBlocks (by omega) hu'] at this
        subst heq'; exact hfalse htrue'
      simp [hrep, htrue]
  have hbad_le : bad.length ≤ 2 ^ (2 ^ n - 1) := by
    have hnodup : bad.Nodup := (allTruthTables_nodup n).filter _
    calc bad.length = bad.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ ((Finset.univ : Finset (SmallBoolNFACode s)).image decode).card := Finset.card_le_card hcov
      _ ≤ (Finset.univ : Finset (SmallBoolNFACode s)).card := Finset.card_image_le
      _ = 2 ^ (2 * s * s + 2 * s) := by rw [Finset.card_univ, card_smallBoolNFACode]
      _ ≤ 2 ^ (2 ^ n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsplit : (allTruthTables n).length =
      ((allTruthTables n).filter fun T => by classical exact decide (s < nsc (gsLang n t T))).length + bad.length := by
    have h := List.length_eq_length_filter_add (f := fun T => decide (s < nsc (gsLang n t T)))
      (l := allTruthTables n)
    have hb : bad = (allTruthTables n).filter (fun T => !decide (s < nsc (gsLang n t T))) := by
      refine List.filter_congr fun T _ => ?_; by_cases hlt : s < nsc (gsLang n t T)
      · simp [hlt, Nat.not_le.mpr hlt]
      · simp [hlt, Nat.not_lt.mp hlt]
    have hgood : ((allTruthTables n).filter fun T => decide (s < nsc (gsLang n t T))).length =
        ((allTruthTables n).filter fun T => by classical exact decide (s < nsc (gsLang n t T))).length := by
      congr 2
    rw [← hb, hgood] at h; exact h
  have hhalf : 2 * 2 ^ (2 ^ n - 1) = 2 ^ (2 ^ n) := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    conv_rhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [allTruthTables_length] at hsplit; omega
/-- Deterministic branching program of size `t` on `n` input variables. -/
structure BranchingProgram (n t : ℕ) where
  start : Fin t
  queryVar : Fin t → Fin n
  next : Fin t → Bool → Bool ⊕ Fin t
/-- Bounded-step execution of a `BranchingProgram` starting at `v` with `fuel` steps remaining. -/
def bpEvalFrom {n t : ℕ} (BP : BranchingProgram n t) (x : Word) : Fin t → ℕ → Bool
  | _, 0 => false
  | v, fuel + 1 => match BP.next v (x.getD (BP.queryVar v).1 false) with
    | .inl b => b
    | .inr v' => bpEvalFrom BP x v' fuel
/-- Truth-table evaluation of a `BranchingProgram` on `x` (`t` step budget). -/
def bpEval {n t : ℕ} (BP : BranchingProgram n t) (x : Word) : Bool :=
  bpEvalFrom BP x BP.start t
/-- Full `2^n`-bit truth table computed by `BP`. -/
def bpTable (n t : ℕ) (BP : BranchingProgram n t) : Word :=
  (wordsOfLen n).map (bpEval BP)
/-- The truth table `bpTable n t BP` has length `2 ^ n`. -/
theorem bpTable_length (n t : ℕ) (BP : BranchingProgram n t) : (bpTable n t BP).length = 2 ^ n := by
  simp [bpTable, wordsOfLen_length]
private theorem evalTable_bpTable {n t : ℕ} (BP : BranchingProgram n t) {u : Word} (hu : u.length = n) :
    evalTable n (bpTable n t BP) u = bpEval BP u := by
  have hmap := map_evalTable_eq_of_length (bpTable_length n t BP)
  have hu_mem : u ∈ wordsOfLen n := (mem_wordsOfLen_iff n u).mpr hu
  have hget : ∀ (xs : List Word) (f g : Word → Bool), xs.map f = xs.map g → u ∈ xs → f u = g u := by
    intro xs f g heq hm; induction xs with
    | nil => cases hm
    | cons a xs ih =>
        simp only [List.map_cons, List.cons.injEq] at heq
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact heq.1
        · exact ih heq.2 hm'
  exact hget (wordsOfLen n) (evalTable n (bpTable n t BP)) (bpEval BP) hmap hu_mem
/-- State type of the polynomial-size NFA simulating `gsLang n t (bpTable n t BP)` (`O(t^2 * n^2)`). -/
inductive BPNFAState (n t : ℕ) : Type
  | pre (ctr : Fin (t * n))
  | wait (ctr target : Fin (t * n)) (b : Bool)
  | finLen (r : Fin (t * n + 1))
  | bp (step : Fin t) (node : Fin t) (pos : Fin n) (queried : Bool)
  deriving DecidableEq
private def bpNFAStateEquiv (n t : ℕ) : BPNFAState n t ≃
      Fin (t * n) ⊕ (Fin (t * n) × Fin (t * n) × Bool) ⊕ Fin (t * n + 1) ⊕
        (Fin t × Fin t × Fin n × Bool) where
  toFun
    | .pre c => .inl c
    | .wait c g b => .inr (.inl (c, g, b))
    | .finLen r => .inr (.inr (.inl r))
    | .bp s nd p q => .inr (.inr (.inr (s, nd, p, q)))
  invFun
    | .inl c => .pre c
    | .inr (.inl (c, g, b)) => .wait c g b
    | .inr (.inr (.inl r)) => .finLen r
    | .inr (.inr (.inr (s, nd, p, q))) => .bp s nd p q
  left_inv | .pre _ => rfl | .wait _ _ _ => rfl | .finLen _ => rfl | .bp _ _ _ _ => rfl; right_inv
    | .inl _ => rfl | .inr (.inl (_, _, _)) => rfl
    | .inr (.inr (.inl _)) => rfl | .inr (.inr (.inr (_, _, _, _))) => rfl
private noncomputable instance instFintypeBPNFAState (n t : ℕ) : Fintype (BPNFAState n t) :=
  Fintype.ofEquiv _ (bpNFAStateEquiv n t).symm
/-- Cardinality bound `|BPNFAState n t| ≤ 4 * t^2 * n^2 + 3 * t * n + 1`. -/
theorem card_bpNFAState_le (n t : ℕ) (_hn : 1 ≤ n) (_ht : 1 ≤ t) :
    Fintype.card (BPNFAState n t) ≤ 4 * t ^ 2 * n ^ 2 + 3 * t * n + 1 := by
  classical
  rw [Fintype.card_congr (bpNFAStateEquiv n t)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h1 : t * t * (n * 2) ≤ 2 * t ^ 2 * n ^ 2 := by
    have : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
    nlinarith [sq t, sq n]
  have h2 : t * n * (t * n * 2) = 2 * t ^ 2 * n ^ 2 := by ring
  nlinarith
/-- Offset function for length conservation inside `bpSimNFA`. -/
private def bpOffset (n t : ℕ) : BPNFAState n t → ℕ
  | .pre c => c.1
  | .wait c _ _ => c.1
  | .finLen r => t * n - r.1
  | .bp s _ p _ => s.1 * n + p.1
/-- Nondeterministic NFA simulating `gsLang n t (bpTable n t BP)` in `≤ 4 * t^2 * n^2 + 3 * t * n + 1`
states (`1 ≤ n, 1 ≤ t`). -/
noncomputable def bpSimNFA (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (BP : BranchingProgram n t) :
    FinNFA Bool (BPNFAState n t) where
  start := {.pre ⟨0, Nat.mul_pos ht hn⟩, .bp ⟨0, ht⟩ BP.start ⟨0, hn⟩ false}
  accept := {.finLen ⟨0, by omega⟩}
  step s bit := by classical exact match s with
    | .pre ctr =>
        Finset.univ.filter fun q =>
          (∃ hlt : ctr.1 + 1 < t * n, q = .pre ⟨ctr.1 + 1, hlt⟩) ∨
          (∃ d : Fin t, ∃ (hd1 : 1 ≤ d.1) (hlt : ctr.1 + d.1 * n < t * n),
            q = .wait ⟨ctr.1 + 1, by nlinarith [hn]⟩ ⟨ctr.1 + d.1 * n, hlt⟩ bit)
    | .wait ctr target b =>
        if hlt : ctr.1 < target.1 then
          {.wait ⟨ctr.1 + 1, by omega⟩ target b}
        else if hne : ctr.1 = target.1 ∧ bit ≠ b then
          {.finLen ⟨t * n - (ctr.1 + 1), by omega⟩}
        else ∅
    | .finLen r => if h0 : 0 < r.1 then {.finLen ⟨r.1 - 1, by omega⟩} else ∅
    | .bp step node pos queried =>
        let afterPos (node' : Fin t) (q' : Bool) : Finset (BPNFAState n t) :=
          if hp : pos.1 + 1 < n then {.bp step node' ⟨pos.1 + 1, hp⟩ q'}
          else if hs : step.1 + 1 < t then {.bp ⟨step.1 + 1, hs⟩ node' ⟨0, hn⟩ false}
          else {.finLen ⟨0, by omega⟩}
        if queried = false ∧ pos = BP.queryVar node then
          match BP.next node bit with
          | .inl true => ∅
          | .inl false => {.finLen ⟨t * n - (step.1 * n + pos.1 + 1), by
              have h1 := step.isLt; have h2 := pos.isLt; have hmul : step.1 * n + pos.1 + 1 ≤ t * n := by
                have : (step.1 + 1) * n ≤ t * n := Nat.mul_le_mul_right n (by omega); nlinarith
              omega⟩}
          | .inr node' => afterPos node' true
        else afterPos node queried
private theorem bpSimNFA_length_inv {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (BP : BranchingProgram n t) :
    ∀ (v : Word) (s : BPNFAState n t),
      .finLen ⟨0, by omega⟩ ∈ (bpSimNFA n t hn ht BP).evalFrom {s} v →
        bpOffset n t s + v.length = t * n := by
  intro v; induction v with
  | nil => intro s hs; simp only [FinNFA.evalFrom, Finset.mem_singleton] at hs; subst hs; simp [bpOffset]
  | cons bit v ih =>
      intro s hs; rw [FinNFA.evalFrom] at hs; obtain ⟨s', hs', hrem⟩ := (FinNFA.mem_evalFrom_iff _ _ _ _).mp hs
      simp only [FinNFA.stepSet, Finset.singleton_biUnion] at hs'; have ih' := ih s' hrem
      have hoff : bpOffset n t s' = bpOffset n t s + 1 := by
        cases s with
        | pre ctr =>
            simp only [bpSimNFA, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
            rcases hs' with ⟨_, rfl⟩ | ⟨d, _, _, rfl⟩ <;> simp [bpOffset]
        | wait c g b =>
            dsimp only [bpSimNFA] at hs'
            split_ifs at hs' with hlt hne
            · rw [Finset.mem_singleton] at hs'; subst hs'; simp [bpOffset]
            · rw [Finset.mem_singleton] at hs'; subst hs'; simp [bpOffset]; omega
            · cases hs'
        | finLen r =>
            dsimp only [bpSimNFA] at hs'
            split_ifs at hs' with h0
            · rw [Finset.mem_singleton] at hs'; subst hs'; simp [bpOffset]; omega
            · cases hs'
        | bp step node pos queried =>
            have hmul : step.1 * n + pos.1 + 1 ≤ t * n := by
              have h1 := step.isLt; have h2 := pos.isLt
              have : (step.1 + 1) * n ≤ t * n := Nat.mul_le_mul_right n (by omega); nlinarith
            dsimp only [bpSimNFA] at hs'; by_cases hq : queried = false ∧ pos = BP.queryVar node
            · simp only [hq, and_self, ↓reduceIte] at hs'
              revert hs'; cases BP.next node bit with
              | inl b =>
                  cases b
                  · intro hs'; rw [Finset.mem_singleton] at hs'; subst hs'; simp [bpOffset]; omega
                  · intro hs'; cases hs'
              | inr node' =>
                  dsimp only; split_ifs with hp' hs'1
                  · intro hm; rw [Finset.mem_singleton] at hm; subst hm; simp [bpOffset]; omega
                  · intro hm; rw [Finset.mem_singleton] at hm; subst hm; simp [bpOffset]
                    have hpos1 : pos.1 + 1 = n := (by have := pos.isLt; omega); rw [Nat.succ_mul]; omega
                  · intro hm; rw [Finset.mem_singleton] at hm; subst hm; simp [bpOffset]
                    have hpos1 : pos.1 + 1 = n := by have := pos.isLt; omega
                    have hstep1 : step.1 + 1 = t := (by have := step.isLt; omega); nlinarith
            · simp only [hq, ↓reduceIte] at hs'
              split_ifs at hs' with hp hs1
              · rw [Finset.mem_singleton] at hs'; subst hs'; simp [bpOffset]; omega
              · rw [Finset.mem_singleton] at hs'; subst hs'; simp [bpOffset]
                have hpos1 : pos.1 + 1 = n := (by have := pos.isLt; omega); rw [Nat.succ_mul]; omega
              · rw [Finset.mem_singleton] at hs'; subst hs'; simp [bpOffset]
                have hpos1 : pos.1 + 1 = n := by have := pos.isLt; omega
                have hstep1 : step.1 + 1 = t := (by have := step.isLt; omega); nlinarith
      simp only [List.length_cons]; omega
private theorem bpSimNFA_finLen_mem {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (BP : BranchingProgram n t) :
    ∀ (r : ℕ) (hr : r ≤ t * n) (v : Word),
      .finLen ⟨0, by omega⟩ ∈ (bpSimNFA n t hn ht BP).evalFrom {.finLen ⟨r, by omega⟩} v ↔
        v.length = r := by
  intro r hr v; induction r generalizing v with
  | zero =>
      cases v with
      | nil => simp [FinNFA.evalFrom]
      | cons b v =>
          rw [FinNFA.evalFrom]
          have hst : (bpSimNFA n t hn ht BP).stepSet {.finLen ⟨0, by omega⟩} b = ∅ := by
            simp [FinNFA.stepSet, bpSimNFA]
          rw [hst]; clear * -; induction v with
          | nil => simp [FinNFA.evalFrom]
          | cons _ _ ih => simpa [FinNFA.evalFrom, FinNFA.stepSet] using ih
  | succ r ih =>
      cases v with
      | nil => simp [FinNFA.evalFrom]
      | cons b v =>
          rw [FinNFA.evalFrom]
          have hst : (bpSimNFA n t hn ht BP).stepSet {.finLen ⟨r + 1, by omega⟩} b =
              {.finLen ⟨r, by omega⟩} := by
            rw [FinNFA.stepSet, Finset.singleton_biUnion]; dsimp only [bpSimNFA]; split_ifs with h0
            · rfl
            · exact absurd (Nat.zero_lt_succ r) h0
          rw [hst, ih (by omega) v, List.length_cons]; omega
private theorem bpSimNFA_wait_mem {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (BP : BranchingProgram n t) :
    ∀ (v : Word) (c g : ℕ) (hc : c ≤ g) (hg : g < t * n) (b : Bool),
      .finLen ⟨0, by omega⟩ ∈
          (bpSimNFA n t hn ht BP).evalFrom {.wait ⟨c, by omega⟩ ⟨g, hg⟩ b} v ↔
        c + v.length = t * n ∧ v[g - c]? = some (!b) := by
  intro v; induction v with
  | nil =>
      intro c g hc hg b
      simp only [FinNFA.evalFrom, Finset.mem_singleton, reduceCtorEq, List.length_nil, Nat.add_zero,
        List.getElem?_nil, and_false]
  | cons bit v ih =>
      intro c g hc hg b; rw [FinNFA.evalFrom]
      by_cases hlt : c < g
      · have hst : (bpSimNFA n t hn ht BP).stepSet {.wait ⟨c, by omega⟩ ⟨g, hg⟩ b} bit =
            {.wait ⟨c + 1, by omega⟩ ⟨g, hg⟩ b} := by
          rw [FinNFA.stepSet, Finset.singleton_biUnion]; dsimp only [bpSimNFA]; simp only [hlt, ↓reduceDIte]
        rw [hst, ih (c + 1) g (by omega) hg b, List.length_cons]; have hsub : g - c = (g - (c + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]; exact and_congr_left' (by omega)
      · have hceq : c = g := by omega
        subst hceq; simp only [Nat.sub_self, List.getElem?_cons_zero]; by_cases hne : bit ≠ b
        · have hst : (bpSimNFA n t hn ht BP).stepSet {.wait ⟨c, by omega⟩ ⟨c, hg⟩ b} bit =
              {.finLen ⟨t * n - (c + 1), by omega⟩} := by
            rw [FinNFA.stepSet, Finset.singleton_biUnion]; dsimp only [bpSimNFA]
            simp only [Nat.lt_irrefl c, ↓reduceDIte]; split_ifs with hc
            · rfl
            · exact absurd ⟨trivial, hne⟩ hc
          rw [hst, bpSimNFA_finLen_mem hn ht BP (t * n - (c + 1)) (by omega) v, List.length_cons]
          have hnb : bit = !b := (by cases bit <;> cases b <;> simp_all); simp [hnb]; omega
        · have hst : (bpSimNFA n t hn ht BP).stepSet {.wait ⟨c, by omega⟩ ⟨c, hg⟩ b} bit = ∅ := by
            rw [FinNFA.stepSet, Finset.singleton_biUnion]; dsimp only [bpSimNFA]
            simp only [Nat.lt_irrefl c, ↓reduceDIte]; split_ifs with hc
            · exact absurd hc.2 hne
            · rfl
          rw [hst]
          clear ih; constructor
          · intro h; exfalso; induction v with
            | nil => simp [FinNFA.evalFrom] at h
            | cons _ _ ihv => exact ihv (by simpa [FinNFA.evalFrom, FinNFA.stepSet] using h)
          · rintro ⟨_, hbad⟩; simp only [Option.some.injEq] at hbad
            cases b <;> simp_all
private theorem bpSimNFA_pre_mem {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (BP : BranchingProgram n t) :
    ∀ (v : Word) (c : ℕ) (hclt : c < t * n),
      .finLen ⟨0, by omega⟩ ∈ (bpSimNFA n t hn ht BP).evalFrom {.pre ⟨c, hclt⟩} v ↔
        c + v.length = t * n ∧ ∃ (k : ℕ) (hk : k < v.length) (d : Fin t),
          1 ≤ d.1 ∧ c + k + d.1 * n < t * n ∧ v[k + d.1 * n]? = some (!(v[k]'hk)) := by
  intro v; induction v with
  | nil =>
      intro c hclt
      simp only [FinNFA.evalFrom, Finset.mem_singleton, reduceCtorEq, List.length_nil, Nat.add_zero,
        Nat.not_lt_zero, false_iff]
      omega
  | cons bit v ih =>
      intro c hclt; rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff]
      have hst : ∀ s', s' ∈ (bpSimNFA n t hn ht BP).stepSet {.pre ⟨c, hclt⟩} bit ↔
          (∃ (hlt' : c + 1 < t * n), s' = .pre ⟨c + 1, hlt'⟩) ∨
          (∃ (d : Fin t) (hd1 : 1 ≤ d.1) (hdlt : c + d.1 * n < t * n),
            s' = .wait ⟨c + 1, by nlinarith [hn]⟩ ⟨c + d.1 * n, hdlt⟩ bit) := fun s' => by
        simp only [FinNFA.stepSet, Finset.singleton_biUnion, bpSimNFA, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [List.length_cons]; constructor
      · rintro ⟨s', hs'_step, hs'⟩
        rcases (hst s').mp hs'_step with ⟨hlt', rfl⟩ | ⟨d, hd1, hdlt, rfl⟩
        · rw [ih (c + 1) hlt'] at hs'
          obtain ⟨hlen, k, hk, d, hd1, hdlt, hmis⟩ := hs'; refine ⟨by omega, k + 1, by omega, d, hd1, by omega, ?_⟩
          rw [show (k + 1) + d.1 * n = (k + d.1 * n) + 1 by omega]; exact hmis
        · rw [bpSimNFA_wait_mem hn ht BP v (c + 1) (c + d.1 * n)
            (by nlinarith [hn]) hdlt bit] at hs'
          obtain ⟨hlen, hmis⟩ := hs'; refine ⟨by omega, 0, by omega, d, hd1, by omega, ?_⟩
          have hdpos : 1 ≤ d.1 * n := Nat.le_trans hn (Nat.le_mul_of_pos_left n hd1)
          have hpos : c + d.1 * n - (c + 1) = d.1 * n - 1 := by omega
          rw [show (0 + d.1 * n) = (d.1 * n - 1) + 1 by omega, List.getElem?_cons_succ, ← hpos]; exact hmis
      · rintro ⟨hlen, k, hk, d, hd1, hdlt, hmis⟩
        cases k with
        | zero =>
            have hc_lt : c + d.1 * n < t * n := by omega
            refine ⟨.wait ⟨c + 1, by nlinarith [hn]⟩ ⟨c + d.1 * n, hc_lt⟩ bit,
              (hst _).mpr (Or.inr ⟨d, hd1, hc_lt, rfl⟩), ?_⟩
            rw [bpSimNFA_wait_mem hn ht BP v (c + 1) (c + d.1 * n) (by nlinarith [hn]) hc_lt bit]
            refine ⟨by omega, ?_⟩; have hdpos : 1 ≤ d.1 * n := Nat.le_trans hn (Nat.le_mul_of_pos_left n hd1)
            have hpos : c + d.1 * n - (c + 1) = d.1 * n - 1 := (by omega); let w' := bit :: v
            have hgs : w'[0 + d.1 * n]? = v[d.1 * n - 1]? := by
              dsimp only [w']; rw [show 0 + d.1 * n = (d.1 * n - 1) + 1 by omega, List.getElem?_cons_succ]
            rw [hpos, ← hgs]; exact hmis
        | succ k =>
            have hlt' : c + 1 < t * n := (by omega); refine ⟨.pre ⟨c + 1, hlt'⟩, (hst _).mpr (Or.inl ⟨hlt', rfl⟩), ?_⟩
            rw [ih (c + 1) hlt']; refine ⟨by omega, k, by omega, d, hd1, by omega, ?_⟩
            rw [show (k + 1) + d.1 * n = (k + d.1 * n) + 1 by omega] at hmis; exact hmis
private theorem bpSimNFA_bp_on_repBlocks {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (BP : BranchingProgram n t)
    (u : Word) (hu : u.length = n) :
    ∀ (m : ℕ) (step : Fin t) (node : Fin t) (pos : Fin n) (queried : Bool),
      m = (t - 1 - step.1) * n + (n - 1 - pos.1) →
      (queried = false → pos.1 ≤ (BP.queryVar node).1) →
      (.finLen ⟨0, by omega⟩ ∈ (bpSimNFA n t hn ht BP).evalFrom {.bp step node pos queried}
          ((repBlocks (t - step.1) u).drop pos.1) ↔
        bpEvalFrom BP u node (if queried then t - (step.1 + 1) else t - step.1) = false) := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro step node pos queried hm hpos_le; let rb := repBlocks (t - step.1) u
      have hlen_rep : rb.length = (t - step.1) * n := by dsimp only [rb]; rw [repBlocks_length, hu]
      have hsp_pos : pos.1 < rb.length := by
        have hstep_pos : 1 ≤ t - step.1 := by have := step.isLt; omega
        have hmul : n ≤ (t - step.1) * n := Nat.le_mul_of_pos_left n hstep_pos; have := pos.isLt; omega
      have hdrop_eq : rb.drop pos.1 = rb[pos.1]'hsp_pos :: rb.drop (pos.1 + 1) :=
        List.drop_eq_getElem_cons hsp_pos
      have hbit_eq : rb[pos.1]'hsp_pos = u[pos.1]'(by rw [hu]; exact pos.isLt) := by
        have hstep1 : t - step.1 = (t - step.1 - 1) + 1 := by have := step.isLt; omega
        let xs := u ++ repBlocks (t - step.1 - 1) u
        have heq_app : rb = xs := by
          dsimp only [rb, xs]; conv_lhs => rw [hstep1]
          unfold repBlocks; rw [List.replicate_succ, List.flatten_cons]
        rw [show rb[pos.1]'hsp_pos = xs[pos.1]'(by rw [← heq_app]; exact hsp_pos) by simp [heq_app]]
        dsimp only [xs]; rw [List.getElem_append_left (by rw [hu]; exact pos.isLt)]
      change .finLen ⟨0, by omega⟩ ∈ (bpSimNFA n t hn ht BP).evalFrom {.bp step node pos queried} (rb.drop pos.1) ↔ _
      rw [hdrop_eq, FinNFA.evalFrom]
      have hdrop_nextBlk : pos.1 + 1 = n →
          rb.drop (pos.1 + 1) = repBlocks (t - (step.1 + 1)) u := by
        intro hp1; have hstep1 : t - step.1 = (t - (step.1 + 1)) + 1 := by have := step.isLt; omega
        have heq_app : rb = u ++ repBlocks (t - (step.1 + 1)) u := by
          dsimp only [rb]; conv_lhs => rw [hstep1]
          unfold repBlocks; rw [List.replicate_succ, List.flatten_cons]
        rw [hp1, heq_app, List.drop_left' hu]
      have h_after : ∀ (node' : Fin t) (q' : Bool)
          (hq_ok : q' = true ∨ pos.1 + 1 < n)
          (hq_inv : q' = false → (pos.1 + 1 < n → pos.1 + 1 ≤ (BP.queryVar node').1)),
          (.finLen ⟨0, by omega⟩ ∈
            (bpSimNFA n t hn ht BP).evalFrom
              (if hp : pos.1 + 1 < n then {.bp step node' ⟨pos.1 + 1, hp⟩ q'}
               else if hs : step.1 + 1 < t then {.bp ⟨step.1 + 1, hs⟩ node' ⟨0, hn⟩ false}
               else {.finLen ⟨0, by omega⟩})
              (rb.drop (pos.1 + 1)) ↔
            bpEvalFrom BP u node' (if q' then t - (step.1 + 1) else t - step.1) = false) := by
        intro node' q' hq_ok hq_inv
        by_cases hp : pos.1 + 1 < n
        · rw [dite_eq_left_of_eq_true (eq_true hp)]
          have hm' : (t - 1 - step.1) * n + (n - 1 - (pos.1 + 1)) < m := by
            have := pos.isLt; have := step.isLt
            rw [hm]; omega
          exact ih _ hm' step node' ⟨pos.1 + 1, hp⟩ q' rfl (fun h => hq_inv h hp)
        · rw [dite_eq_right_of_eq_false (eq_false hp)]
          have hqt : q' = true := by rcases hq_ok with rfl | hbad; rfl; exact absurd hbad hp
          subst hqt; have hp1 : pos.1 + 1 = n := by have := pos.isLt; omega
          by_cases hs : step.1 + 1 < t
          · rw [dite_eq_left_of_eq_true (eq_true hs), hdrop_nextBlk hp1]
            have hm' : (t - 1 - (step.1 + 1)) * n + (n - 1 - 0) < m := by
              have h1 : t - 1 - step.1 = (t - 1 - (step.1 + 1)) + 1 := by omega
              rw [hm, h1, Nat.add_mul, Nat.one_mul]; omega
            have ih' := ih _ hm' ⟨step.1 + 1, hs⟩ node' ⟨0, hn⟩ false rfl (fun _ => Nat.zero_le _)
            simpa using ih'
          · rw [dite_eq_right_of_eq_false (eq_false hs), hdrop_nextBlk hp1]
            have hs1 : t - (step.1 + 1) = 0 := (by omega); rw [hs1]; simp [repBlocks, FinNFA.evalFrom, bpEvalFrom]
      by_cases hq : queried = false ∧ pos = BP.queryVar node
      · rcases hq with ⟨rfl, hpos_eq⟩
        have hstep_pos : 1 ≤ t - step.1 := by have := step.isLt; omega
        have hu_pos : u.getD (BP.queryVar node).1 false = u[pos.1]'(by rw [hu]; exact pos.isLt) := by
          rw [← hpos_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hu]; exact pos.isLt)]; rfl
        have hrem_fuel : t - step.1 = (t - (step.1 + 1)) + 1 := by omega
        rw [show (if false = true then t - (step.1 + 1) else t - step.1) = (t - (step.1 + 1)) + 1 by simp; omega]
        dsimp only [bpEvalFrom]; rw [hu_pos, ← hbit_eq]
        have hstepSet : (bpSimNFA n t hn ht BP).stepSet {.bp step node pos false} (rb[pos.1]'hsp_pos) =
            match BP.next node (rb[pos.1]'hsp_pos) with
            | .inl true => ∅
            | .inl false => {.finLen ⟨t * n - (step.1 * n + pos.1 + 1),
                Nat.lt_succ_of_le (Nat.sub_le _ _)⟩}
            | .inr node' =>
                if hp : pos.1 + 1 < n then {.bp step node' ⟨pos.1 + 1, hp⟩ true}
                else if hs : step.1 + 1 < t then {.bp ⟨step.1 + 1, hs⟩ node' ⟨0, hn⟩ false}
                else {.finLen ⟨0, by omega⟩} := by
          simp only [FinNFA.stepSet, Finset.singleton_biUnion, bpSimNFA, hpos_eq, and_self, ↓reduceIte]
        rw [hstepSet]
        cases hnxt : BP.next node (rb[pos.1]'hsp_pos) with
        | inl b =>
            cases b
            · have hmul_step : (step.1 + 1) * n ≤ t * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt step.isLt)
              have hlen_bound : t * n - (step.1 * n + pos.1 + 1) ≤ t * n := Nat.sub_le _ _
              rw [bpSimNFA_finLen_mem hn ht BP (t * n - (step.1 * n + pos.1 + 1)) hlen_bound (rb.drop (pos.1 + 1))]
              simp only [List.length_drop, hlen_rep]; have hpos_le2 : pos.1 < n := pos.isLt
              have hmul : (t - step.1) * n - (pos.1 + 1) = t * n - (step.1 * n + pos.1 + 1) := by
                have h1 : (t - step.1) * n = t * n - step.1 * n := Nat.sub_mul t step.1 n; omega
              simp [hmul]
            · constructor
              · intro hmem
                exfalso; dsimp only at hmem; clear * - hmem
                have hempty : ∀ xs : Word, .finLen ⟨0, by omega⟩ ∉ (bpSimNFA n t hn ht BP).evalFrom ∅ xs := by
                  intro xs; induction xs with
                  | nil => simp [FinNFA.evalFrom]
                  | cons b _ ihd =>
                      change .finLen ⟨0, by omega⟩ ∉
                        (bpSimNFA n t hn ht BP).evalFrom ((bpSimNFA n t hn ht BP).stepSet ∅ b) _
                      have h0 : (bpSimNFA n t hn ht BP).stepSet ∅ b = ∅ := Finset.biUnion_empty; rw [h0]; exact ihd
                exact hempty (rb.drop (pos.1 + 1)) hmem
              · intro h; cases h
        | inr node' => exact h_after node' true (Or.inl rfl) (fun h => by cases h)
      · have hstepSet : (bpSimNFA n t hn ht BP).stepSet {.bp step node pos queried} (rb[pos.1]'hsp_pos) =
            if hp : pos.1 + 1 < n then {.bp step node ⟨pos.1 + 1, hp⟩ queried}
            else if hs : step.1 + 1 < t then {.bp ⟨step.1 + 1, hs⟩ node ⟨0, hn⟩ false}
            else {.finLen ⟨0, by omega⟩} := by
          simp only [FinNFA.stepSet, Finset.singleton_biUnion, bpSimNFA, hq, ↓reduceIte]
        rw [hstepSet]
        have h_ok : queried = true ∨ pos.1 + 1 < n := by
          cases queried
          · right; have hle := hpos_le rfl
            have hne : pos.1 ≠ (BP.queryVar node).1 := fun h => hq ⟨rfl, Fin.ext h⟩
            have hqv := (BP.queryVar node).isLt; omega
          · exact Or.inl rfl
        exact h_after node queried h_ok (fun h _ => by
          have hle := hpos_le h; have hne : pos.1 ≠ (BP.queryVar node).1 := fun heq => hq ⟨h, Fin.ext heq⟩
          omega)
/-- Exact language equality `(bpSimNFA n t hn ht BP).accepts = gsLang n t (bpTable n t BP)`. -/
theorem bpSimNFA_accepts {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (BP : BranchingProgram n t) :
    (bpSimNFA n t hn ht BP).accepts = gsLang n t (bpTable n t BP) := by
  ext w; constructor
  · intro hw
    rw [FinNFA.mem_accepts_iff] at hw; obtain ⟨s₀, hs₀, qf, hqf, hreach⟩ := hw
    simp only [bpSimNFA, Finset.mem_insert, Finset.mem_singleton] at hs₀ hqf; subst hqf
    have hlen : w.length = t * n := by
      have := bpSimNFA_length_inv hn ht BP w s₀ hreach
      rcases hs₀ with rfl | rfl <;> simpa [bpOffset] using this
    refine ⟨hlen, ?_⟩; rintro ⟨u, hu, rfl, htrue⟩; rw [evalTable_bpTable BP hu] at htrue
    rcases hs₀ with rfl | rfl
    · rw [bpSimNFA_pre_mem hn ht BP (repBlocks t u) 0 (Nat.mul_pos ht hn)] at hreach
      obtain ⟨_, k, hk, d, _, hdlt, hmis⟩ := hreach; let rb := repBlocks t u
      have hk_lt : k + d.1 * n < rb.length := by dsimp only [rb]; rw [repBlocks_length, hu]; simpa using hdlt
      have ha := (eq_repBlocks_iff hn u hu t rb (by dsimp only [rb]; rw [repBlocks_length, hu])).mp rfl
        (k + d.1 * n) hk_lt
      have hb := (eq_repBlocks_iff hn u hu t rb (by dsimp only [rb]; rw [repBlocks_length, hu])).mp rfl k hk
      have hmod : (k + d.1 * n) % n = k % n := by simp [Nat.add_mod]
      have h_eq : rb[k + d.1 * n]'hk_lt = rb[k]'hk := by rw [ha, hb]; congr 2
      rw [List.getElem?_eq_getElem hk_lt, h_eq] at hmis
      cases hval : rb[k]'hk <;> rw [hval] at hmis <;> cases hmis
    · have hbp := bpSimNFA_bp_on_repBlocks hn ht BP u hu ((t - 1) * n + (n - 1))
        ⟨0, ht⟩ BP.start ⟨0, hn⟩ false rfl (fun _ => Nat.zero_le _)
      simp only [Nat.sub_zero, List.drop_zero, Bool.false_eq_true, ↓reduceIte] at hbp; have hbad := hbp.mp hreach
      change bpEval BP u = false at hbad; rw [htrue] at hbad; cases hbad
  · rintro ⟨hlen, hnot⟩
    rw [FinNFA.mem_accepts_iff]; let u₀ := w.take n
    have hu₀ : u₀.length = n := List.length_take_of_le (by have := Nat.le_mul_of_pos_left n ht; omega)
    by_cases hrep : w = repBlocks t u₀
    · have hfalse : bpEval BP u₀ = false := by
        by_contra htrue; have htrue' := Bool.eq_true_of_not_eq_false htrue
        exact hnot ⟨u₀, hu₀, hrep, by rwa [evalTable_bpTable BP hu₀]⟩
      refine ⟨.bp ⟨0, ht⟩ BP.start ⟨0, hn⟩ false, by simp [bpSimNFA], .finLen ⟨0, by omega⟩, by simp [bpSimNFA], ?_⟩
      have hbp := bpSimNFA_bp_on_repBlocks hn ht BP u₀ hu₀ ((t - 1) * n + (n - 1))
        ⟨0, ht⟩ BP.start ⟨0, hn⟩ false rfl (fun _ => Nat.zero_le _)
      simp only [Nat.sub_zero, List.drop_zero, Bool.false_eq_true, ↓reduceIte] at hbp; have hmem := hbp.mpr hfalse
      rwa [← hrep] at hmem
    · have hnot_all : ¬ ∀ (k : ℕ) (hk : k < w.length), w[k]'hk = u₀[k % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn) := by
        intro hall; apply hrep; exact (eq_repBlocks_iff hn u₀ hu₀ t w hlen).mpr hall
      push Not at hnot_all; obtain ⟨g, hg, hmis⟩ := hnot_all
      have hg_ge : n ≤ g := by
        by_contra hlt; have hlt' : g < n := by omega
        have htake : w[g]'hg = u₀[g]'(by omega) := by dsimp only [u₀]; rw [List.getElem_take]
        have hidx : u₀[g % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn) = u₀[g]'(by rw [hu₀]; exact hlt') := by
          congr 1; exact Nat.mod_eq_of_lt hlt'
        exact hmis (htake.trans hidx.symm)
      let k := g % n; let d_val := g / n; have hk_lt : k < n := Nat.mod_lt _ hn
      have hg_eq : g = d_val * n + k := by dsimp only [d_val, k]; rw [Nat.div_add_mod']
      have hd1 : 1 ≤ d_val := Nat.div_pos hg_ge hn; have hdt : d_val < t := by
        by_contra hge
        have : t * n ≤ d_val * n := Nat.mul_le_mul_right n (by omega); omega
      refine ⟨.pre ⟨0, Nat.mul_pos ht hn⟩, by simp [bpSimNFA], .finLen ⟨0, by omega⟩, by simp [bpSimNFA], ?_⟩
      rw [bpSimNFA_pre_mem hn ht BP w 0 (Nat.mul_pos ht hn)]
      refine ⟨by omega, k, by have := Nat.le_mul_of_pos_left n ht; omega, ⟨d_val, hdt⟩, hd1, ?_, ?_⟩
      · simp only [Nat.zero_add]; rw [Nat.add_comm k (d_val * n), ← hg_eq]; omega
      · have hkn : k < w.length := by have := Nat.le_mul_of_pos_left n ht; omega
        have hk_eq : w[k]'hkn = u₀[k]' (by rw [hu₀]; exact hk_lt) := by dsimp only [u₀, k]; rw [List.getElem_take]
        have h_eq : w[k + d_val * n]' (by rw [Nat.add_comm k (d_val * n), ← hg_eq]; exact hg) =
            w[g]'hg := by congr 1; omega
        rw [List.getElem?_eq_getElem (by rw [Nat.add_comm k (d_val * n), ← hg_eq]; exact hg), h_eq, hk_eq]
        have hidx : u₀[g % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn) = u₀[k]' (by rw [hu₀]; exact hk_lt) := rfl
        rw [← hidx]
        cases hwg : w[g]'hg <;> cases hu0 : u₀[g % n]'(by rw [hu₀]; exact Nat.mod_lt _ hn) <;>
          simp_all
/-- Upper bound `nsc(gsLang n t (bpTable n t BP)) ≤ 4 * t^2 * n^2 + 3 * t * n + 1`. -/
theorem nsc_gsLang_bp_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (BP : BranchingProgram n t) :
    nsc (gsLang n t (bpTable n t BP)) ≤ 4 * t ^ 2 * n ^ 2 + 3 * t * n + 1 :=
  le_trans (nsc_le_of_finNFA (bpSimNFA n t hn ht BP) (bpSimNFA_accepts hn ht BP))
    (card_bpNFAState_le n t hn ht)
/-- Non-uniform branching-program PRF ensemble (`L/poly` PRF) compiled into `PRFEnsemble S`. -/
structure BPPRFEnsemble (S t : ℕ → ℕ) where
  ens : PRFEnsemble S
  bp : ∀ n, Fin (ens.seedCount n) → BranchingProgram n (t n)
  table_eq : ∀ n s, circuitTable n (ens.fn n s) = bpTable n (t n) (bp n s)
/-- Circuit-computable `DFA → min-NFA` approximation algorithm of size `≤ D(2^n)` on truth tables
(`N = 2^n`, outputting an `nsc` estimate within multiplicative factor `α` via `gsDFA`). -/
structure CircApproxMinNFA (t approxBound : ℕ → ℕ) (D : ℕ → ℕ) where
  dist : ℕ → OracleCircuit.Circuit
  dist_spec : ∀ n, (dist n).WellFormed ∧ (dist n).varCount = 2 ^ n ∧
    (OracleCircuit.encode (dist n)).length ≤ D (2 ^ n)
  sound_on_hard : ∀ n ≥ 1, ∀ T : Word, T.length = 2 ^ n →
    1 ≤ t n → 1 ≤ approxBound n →
    (evalPure (dist n) T = true ↔ approxBound n < nsc (gsLang n (t n) T))
/-- **Gramlich–Schnitger (`2007`) `√n / polylog n` `DFA → min-NFA` Inapproximability under `L/poly` PRFs
(`gs07_sqrt_over_polylog_inapprox_under_lpoly_prf`):**
given any branching-program PRF `F : BPPRFEnsemble S t` secure against `D(2^n)`-size circuits
(`CircuitPRFSecure F.ens D (fun _ => 2)`), no `D(2^n)`-size `CircApproxMinNFA` can separate
`nsc ≤ 4 * (t n)^2 * n^2 + 3 * (t n) * n + 1 = poly(n)` (on `BP` seeds) from
`nsc > s n = Ω(2^{n/2}) = Ω(√N / polylog N)` (on majority of uniform truth tables). -/
theorem gs07_sqrt_over_polylog_inapprox_under_lpoly_prf {S t D s_lb approxBound : ℕ → ℕ} (F : BPPRFEnsemble S t)
    (hSec : CircuitPRFSecure F.ens D (fun _ => 2))
    (A : CircApproxMinNFA t approxBound D)
    (ht2 : ∃ n₀, ∀ n ≥ n₀, 2 ≤ t n)
    (hs_bd : ∃ n₁, ∀ n ≥ n₁, 1 ≤ s_lb n ∧ 2 * s_lb n * s_lb n + 2 * s_lb n + 1 ≤ 2 ^ n)
    (hgap : ∃ n₂, ∀ n ≥ n₂,
      4 * (t n) ^ 2 * n ^ 2 + 3 * (t n) * n + 1 ≤ approxBound n ∧ approxBound n ≤ s_lb n) :
    False := by
  obtain ⟨n₀, hn₀⟩ := ht2; obtain ⟨n₁, hn₁⟩ := hs_bd; obtain ⟨n₂, hn₂⟩ := hgap
  let nStart := max (max n₀ n₁) (max n₂ 1); apply hSec A.dist A.dist_spec; refine ⟨nStart, fun n hn => ?_⟩
  have h1 : 1 ≤ n := le_trans (le_trans (le_max_right n₂ 1) (le_max_right _ _)) hn
  have ht_ge2 : 2 ≤ t n := hn₀ n (le_trans (le_trans (le_max_left n₀ n₁) (le_max_left _ _)) hn)
  have ⟨hs1, hsb⟩ := hn₁ n (le_trans (le_trans (le_max_right n₀ n₁) (le_max_left _ _)) hn)
  have ⟨hbp_le, happ_le⟩ := hn₂ n (le_trans (le_trans (le_max_left n₂ 1) (le_max_right _ _)) hn)
  have hap1 : 1 ≤ approxBound n := le_trans (by omega) hbp_le
  have hprf0 : prfHits F.ens (fun n T => evalPure (A.dist n) T) n = 0 := by
    unfold prfHits
    have hall : ∀ s ∈ List.finRange (F.ens.seedCount n),
        evalPure (A.dist n) (circuitTable n (F.ens.fn n s)) = false := fun s _ => by
      have hlen := circuitTable_length n (F.ens.fn n s)
      rw [← Bool.not_eq_true, A.sound_on_hard n h1 _ hlen (by omega) hap1, F.table_eq n s]
      have hnsc := nsc_gsLang_bp_le h1 (by omega : 1 ≤ t n) (F.bp n s); omega
    have hnil_gen : ∀ l : List (Fin (F.ens.seedCount n)),
        (∀ s ∈ l, evalPure (A.dist n) (circuitTable n (F.ens.fn n s)) = false) →
        l.filter (fun s => evalPure (A.dist n) (circuitTable n (F.ens.fn n s))) = [] := by
      intro l hl; induction l with
      | nil => rfl
      | cons a xs ih =>
          have ha : evalPure (A.dist n) (circuitTable n (F.ens.fn n a)) = false :=
            hl a (List.mem_cons_self)
          simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
          exact ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    have hnil := hnil_gen (List.finRange (F.ens.seedCount n)) hall; rw [hnil]; rfl
  have huni_ge : 2 ^ (2 ^ n - 1) ≤ uniformHits (fun n T => evalPure (A.dist n) T) n := by
    have hmaj := gs_uniform_majority_hard (n := n) (t := t n) (s := s_lb n) h1 ht_ge2 hs1 hsb; refine le_trans hmaj ?_
    unfold uniformHits
    classical
    have hsub : (allTruthTables n).filter (fun T => by classical exact decide (s_lb n < nsc (gsLang n (t n) T))) ⊆
        (allTruthTables n).filter (fun T => evalPure (A.dist n) T) := by
      intro T hT; simp only [List.mem_filter, mem_allTruthTables_iff, decide_eq_true_eq] at hT ⊢
      exact ⟨hT.1, (A.sound_on_hard n h1 T hT.1 (by omega) hap1).mpr (lt_of_le_of_lt happ_le hT.2)⟩
    have hnd : ((allTruthTables n).filter fun T => by classical exact decide (s_lb n < nsc (gsLang n (t n) T))).Nodup :=
      (allTruthTables_nodup n).filter _
    calc ((allTruthTables n).filter fun T => by classical exact decide (s_lb n < nsc (gsLang n (t n) T))).length
        = ((allTruthTables n).filter fun T =>
            by classical exact decide (s_lb n < nsc (gsLang n (t n) T))).toFinset.card :=
          (List.toFinset_card_of_nodup hnd).symm
      _ ≤ ((allTruthTables n).filter fun T => evalPure (A.dist n) T).toFinset.card :=
          Finset.card_le_card (List.toFinset_mono hsub)
      _ ≤ ((allTruthTables n).filter fun T => evalPure (A.dist n) T).length := List.toFinset_card_le _
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap; dsimp only; rw [hprf0, Nat.zero_mul]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hpow : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    conv_lhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega]
    rw [Nat.pow_succ]; ring
  rw [hpow]
  calc F.ens.seedCount n * (2 * 2 ^ (2 ^ n - 1)) = 2 * (2 ^ (2 ^ n - 1) * F.ens.seedCount n) := by ring
    _ ≤ 2 * (uniformHits (fun n T => evalPure (A.dist n) T) n * F.ens.seedCount n) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ huni_ge)
end GramlichSchnitgerPRF
/-! ## Section 3: Gruber–Holzer (`2007`) `n^{1/3 - ε}` & Binary `n^{1/5 - ε}` under `P ≠ NP` -/
section GruberHolzerNP
/-- Canonical little-endian `k`-bit encoding of `v : ℕ` (`List.ofFn fun i : Fin k => v.testBit i.1`). -/
def encBits (k v : ℕ) : Word := List.ofFn fun i : Fin k => v.testBit i.1
/-- `encBits k v` has exact bit-length `k`. -/
theorem encBits_length (k v : ℕ) : (encBits k v).length = k := List.length_ofFn
/-- Injectivity of `encBits k` on values `< 2 ^ k`. -/
theorem encBits_inj {k v₁ v₂ : ℕ} (h1 : v₁ < 2 ^ k) (h2 : v₂ < 2 ^ k)
    (heq : encBits k v₁ = encBits k v₂) : v₁ = v₂ := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · have := congrArg (fun xs => xs[i]?) heq
    simpa [encBits, List.getElem?_ofFn, hi] using this
  · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hle)).trans
      (Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hle)).symm
/-- Diagonal-blowup bipartite relation `B_t(G)` on `(V × Fin t) × (V × Fin t)`:
diagonal vertices `(v, i)` connect iff `i = j`; distinct vertices `u ≠ v` connect iff `¬ G.Adj u v`. -/
def ghEdgeRel {V : Type} (G : SimpleGraph V) (t : ℕ) (u : V) (i : Fin t) (v : V) (j : Fin t) : Prop :=
  (u = v ∧ i = j) ∨ (u ≠ v ∧ ¬ G.Adj u v)
/-- **Gruber–Holzer Biclique Lower Bound on `B_t(G)`:**
whenever `L` embeds `ghEdgeRel G t` via `(leftW u i, rightW v j) ↦ leftW u i ++ rightW v j ∈ L`
and admits some finite biclique cover (e.g. `L` is accepted by a finite DFA/NFA), every biclique
covers at most `G.indepNum` diagonal pairs, yielding `|V| * t ≤ depGraphDim L * G.indepNum`. -/
theorem gh_bipartite_biclique_lower_bound {V α : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (L : Language α) (leftW rightW : V → Fin t → List α)
    (hemb : ∀ u i v j, leftW u i ++ rightW v j ∈ L ↔ ghEdgeRel G t u i v j)
    (hex : ∃ k X Y, IsDepBicliqueCover L k X Y) :
    Fintype.card V * t ≤ depGraphDim L * G.indepNum := by
  classical
  obtain ⟨X, Y, hsound, hcov⟩ := Nat.sInf_mem hex; let k := depGraphDim L
  have hdiag : ∀ (v : V) (i : Fin t),
      ∃ r : Fin k, X r (Quot.mk (leftEquiv L) (leftW v i)) ∧
        Y r (Quot.mk (rightEquiv L) (rightW v i)) := fun v i =>
    hcov _ _ ((depEdge_mk L _ _).mpr ((hemb v i v i).mpr (Or.inl ⟨rfl, rfl⟩)))
  let pick : V × Fin t → Fin k := fun p => Classical.choose (hdiag p.1 p.2)
  let diagVerts (r : Fin k) : Finset V :=
    Finset.univ.filter fun v => ∃ i : Fin t, pick (v, i) = r
  have hindep : ∀ r : Fin k, G.IsIndepSet (diagVerts r : Set V) := by
    intro r v₁ hv₁ v₂ hv₂ hne hadj
    simp only [diagVerts, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv₁ hv₂
    obtain ⟨i₁, hi₁⟩ := hv₁; obtain ⟨i₂, hi₂⟩ := hv₂; have hp1 := Classical.choose_spec (hdiag v₁ i₁)
    have hp2 := Classical.choose_spec (hdiag v₂ i₂); change X (pick (v₁, i₁)) _ ∧ Y (pick (v₁, i₁)) _ at hp1
    change X (pick (v₂, i₂)) _ ∧ Y (pick (v₂, i₂)) _ at hp2; rw [hi₁] at hp1; rw [hi₂] at hp2
    have hmem : leftW v₁ i₁ ++ rightW v₂ i₂ ∈ L :=
      (depEdge_mk L _ _).mp (hsound r _ _ hp1.1 hp2.2)
    rcases (hemb _ _ _ _).mp hmem with ⟨heq, _⟩ | ⟨_, hnadj⟩
    · exact hne heq
    · exact hnadj hadj
  have hfiber : ∀ r : Fin k,
      (Finset.univ.filter fun p : V × Fin t => pick p = r).card ≤ (diagVerts r).card := by
    intro r; let proj : (V × Fin t) → V := Prod.fst; refine Finset.card_le_card_of_injOn proj ?_ ?_
    · rintro ⟨v, i⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hp⟩⟩)
    · rintro ⟨v₁, i₁⟩ hp₁ ⟨v₂, i₂⟩ hp₂ hfst
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      change v₁ = v₂ at hfst; subst hfst; have h1 := Classical.choose_spec (hdiag v₁ i₁)
      have h2 := Classical.choose_spec (hdiag v₁ i₂); change X (pick (v₁, i₁)) _ ∧ Y (pick (v₁, i₁)) _ at h1
      change X (pick (v₁, i₂)) _ ∧ Y (pick (v₁, i₂)) _ at h2; rw [hp₁] at h1; rw [hp₂] at h2
      have hmem : leftW v₁ i₁ ++ rightW v₁ i₂ ∈ L :=
        (depEdge_mk L _ _).mp (hsound r _ _ h1.1 h2.2)
      rcases (hemb _ _ _ _).mp hmem with ⟨_, hij⟩ | ⟨hne, _⟩
      · subst hij; rfl
      · exact absurd rfl hne
  have htot : Fintype.card V * t = ∑ r : Fin k, (Finset.univ.filter fun p : V × Fin t => pick p = r).card := by
    calc Fintype.card V * t
        = Fintype.card (V × Fin t) := by rw [Fintype.card_prod, Fintype.card_fin]
      _ = (Finset.univ : Finset (V × Fin t)).card := (Finset.card_univ).symm
      _ = ∑ r : Fin k, (Finset.univ.filter fun p : V × Fin t => pick p = r).card :=
          Finset.card_eq_sum_card_fiberwise (f := pick) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
  calc Fintype.card V * t
      = ∑ r : Fin k, (Finset.univ.filter fun p : V × Fin t => pick p = r).card := htot
    _ ≤ ∑ r : Fin k, (diagVerts r).card := Finset.sum_le_sum fun r _ => hfiber r
    _ ≤ ∑ _r : Fin k, G.indepNum := Finset.sum_le_sum fun r _ => (hindep r).card_le_indepNum
    _ = k * G.indepNum := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
/-- General-alphabet DFA (`Σ = V × Fin t`) recognizing the 2-letter language `B_t(G)` in
`(|V| * t) + 3` states (`start`, `stored (u, i)`, `accept`, `none` sink). -/
def ghGenDFA {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    FinDFA (V × Fin t) (Option (Unit ⊕ (V × Fin t) ⊕ Unit)) where
  start := some (.inl ())
  accept q := decide (q = some (.inr (.inr ())))
  step q x := match q with
    | some (.inl ()) => some (.inr (.inl x))
    | some (.inr (.inl p)) =>
        if (p.1 = x.1 ∧ p.2 = x.2) ∨ (p.1 ≠ x.1 ∧ ¬ G.Adj p.1 x.1) then some (.inr (.inr ())) else none
    | _ => none
/-- Exact accepted language characterization of `ghGenDFA G t`. -/
theorem ghGenDFA_accepts_iff {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (w : List (V × Fin t)) :
    w ∈ (ghGenDFA G t).accepts ↔ ∃ u i v j, w = [(u, i), (v, j)] ∧ ghEdgeRel G t u i v j := by
  rw [finDFA_mem_accepts_iff, finDFA_eval_eq]
  cases w with
  | nil => simp [ghGenDFA, finDFA_evalFrom_nil]
  | cons a w =>
      cases w with
      | nil => simp [ghGenDFA, finDFA_evalFrom_cons, finDFA_evalFrom_nil]
      | cons b w =>
          cases w with
          | nil =>
              simp only [ghGenDFA, finDFA_evalFrom_cons, finDFA_evalFrom_nil, decide_eq_true_eq]
              split_ifs with h
              · exact iff_of_true rfl ⟨a.1, a.2, b.1, b.2, rfl, h⟩
              · constructor
                · intro heq; cases heq
                · rintro ⟨u, i, v, j, heq, hr⟩
                  cases heq; exact absurd hr h
          | cons c w =>
              have hnone : (ghGenDFA G t).evalFrom none w = none := by
                induction w with | nil => rfl | cons _ _ ih => rw [finDFA_evalFrom_cons]; exact ih
              dsimp only [ghGenDFA]; simp only [finDFA_evalFrom_cons]
              split_ifs
              · change decide ((ghGenDFA G t).evalFrom none w = some (.inr (.inr ()))) = true ↔ _
                rw [hnone]; simp
              · change decide ((ghGenDFA G t).evalFrom none w = some (.inr (.inr ()))) = true ↔ _
                rw [hnone]; simp
/-- Nondeterministic state complexity lower bound `|V| * t ≤ nsc(L_gen) * α(G)` for `ghGenDFA`. -/
theorem ghGenDFA_nsc_ge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    Fintype.card V * t ≤ nsc (ghGenDFA G t).accepts * G.indepNum := by
  classical
  have hex : ∃ k X Y, IsDepBicliqueCover (ghGenDFA G t).accepts k X Y := by
    have hle := depGraphDim_le_of_finNFA (ghGenDFA G t).toFinNFA (ghGenDFA G t).toFinNFA_accepts
      (Fintype.equivFin _)
    let S : Set ℕ := { k | ∃ X Y, IsDepBicliqueCover (ghGenDFA G t).accepts k X Y }
    have hne : S.Nonempty := by
      let e := Fintype.equivFin (Option (Unit ⊕ (V × Fin t) ⊕ Unit))
      refine ⟨Fintype.card _,
        fun r a => ∃ u, Quot.mk (leftEquiv (ghGenDFA G t).accepts) u = a ∧
          e.symm r ∈ (ghGenDFA G t).toFinNFA.evalFrom (ghGenDFA G t).toFinNFA.start u,
        fun r b => ∃ v, Quot.mk (rightEquiv (ghGenDFA G t).accepts) v = b ∧
          ((ghGenDFA G t).toFinNFA.evalFrom {e.symm r} v ∩ (ghGenDFA G t).toFinNFA.accept).Nonempty,
        ?_, ?_⟩
      · rintro r a b ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
        rw [depEdge_mk, ← (ghGenDFA G t).toFinNFA_accepts, finNFA_mem_accepts_append_iff]; exact ⟨e.symm r, hu, hv⟩
      · intro a b hab
        refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v huv => ?_)) hab
        rw [depEdge_mk, ← (ghGenDFA G t).toFinNFA_accepts, finNFA_mem_accepts_append_iff] at huv
        obtain ⟨s, hs, hv⟩ := huv; exact ⟨e s, ⟨u, rfl, by simpa using hs⟩, ⟨v, rfl, by simpa using hv⟩⟩
    obtain ⟨X, Y, hc⟩ := Nat.sInf_mem hne; exact ⟨_, X, Y, hc⟩
  have hdim := gh_bipartite_biclique_lower_bound G t (ghGenDFA G t).accepts
    (fun u i => [(u, i)]) (fun v j => [(v, j)])
    (fun u i v j => by rw [ghGenDFA_accepts_iff]; exact ⟨fun ⟨u', i', v', j', heq, hr⟩ => by
      cases heq; exact hr, fun hr => ⟨u, i, v, j, rfl, hr⟩⟩) hex
  have hchain := (fs_le_efs_le_depGraphDim_le_nsc ⟨_, inferInstance, inferInstance,
    (ghGenDFA G t).toFinNFA, (ghGenDFA G t).toFinNFA_accepts⟩).2.2
  exact le_trans hdim (Nat.mul_le_mul_right _ hchain)
/-- Small YES-case NFA for `ghGenDFA G t` given a `χ`-coloring `col : V → Fin χ`:
requires only `1 + χ * t + |V| + 1` states (`(χ + 1) * t + |V| + 2` when `t = |V|^2`, i.e., `≤ (χ + 2) * t + 2`)! -/
noncomputable def ghGenYesNFA {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t χ : ℕ)
    (col : V → Fin χ) : FinNFA (V × Fin t) (Unit ⊕ (Fin χ × Fin t) ⊕ V ⊕ Unit) where
  start := {.inl ()}
  accept := {.inr (.inr (.inr ()))}
  step q x := by classical exact match q with
    | .inl () =>
        (Finset.univ.filter fun p : Fin χ × Fin t => p.1 = col x.1 ∧ p.2 = x.2).image (fun p => .inr (.inl p)) ∪
          {.inr (.inr (.inl x.1))}
    | .inr (.inl p) =>
        if col x.1 = p.1 ∧ x.2 = p.2 then {.inr (.inr (.inr ()))} else ∅
    | .inr (.inr (.inl u)) =>
        if u ≠ x.1 ∧ ¬ G.Adj u x.1 then {.inr (.inr (.inr ()))} else ∅
    | .inr (.inr (.inr ())) => ∅
/-- `ghGenYesNFA` accepts the exact same language as `ghGenDFA G t`. -/
theorem ghGenYesNFA_accepts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t χ : ℕ) (col : V → Fin χ) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    (ghGenYesNFA G t χ col).accepts = (ghGenDFA G t).accepts := by
  classical
  ext w; rw [ghGenDFA_accepts_iff]; constructor
  · intro hw; rw [FinNFA.mem_accepts_iff] at hw
    obtain ⟨s₀, hs₀, qf, hqf, hreach⟩ := hw; simp only [ghGenYesNFA, Finset.mem_singleton] at hs₀ hqf; subst hs₀ hqf
    cases w with
    | nil => simp [FinNFA.evalFrom] at hreach
    | cons a w =>
        cases w with
        | nil =>
            rw [FinNFA.evalFrom, FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion] at hreach
            dsimp only [ghGenYesNFA] at hreach
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton] at hreach
            rcases hreach with ⟨_, _, h⟩ | h <;> cases h
        | cons b w =>
            cases w with
            | nil =>
                rw [FinNFA.evalFrom, FinNFA.evalFrom] at hreach
                obtain ⟨s₁, hs₁, hs₂⟩ := (FinNFA.mem_evalFrom_iff _ _ _ _).mp hreach; rw [FinNFA.stepSet] at hs₁
                obtain ⟨s₀, hs₀', hs₁'⟩ := Finset.mem_biUnion.mp hs₁
                rw [FinNFA.stepSet, Finset.singleton_biUnion] at hs₀'; dsimp only [ghGenYesNFA] at hs₀' hs₁'
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and, Finset.mem_singleton] at hs₀'
                rcases hs₀' with ⟨p, ⟨hpc, hpi⟩, rfl⟩ | rfl
                · dsimp only at hs₁'
                  split_ifs at hs₁' with hok
                  · rw [Finset.mem_singleton] at hs₁'; subst hs₁'
                    rw [FinNFA.evalFrom, Finset.mem_singleton] at hs₂; refine ⟨a.1, a.2, b.1, b.2, rfl, ?_⟩
                    by_cases hab : a.1 = b.1
                    · exact Or.inl ⟨hab, hpi.symm.trans hok.2.symm⟩
                    · exact Or.inr ⟨hab, fun hadj => hcol a.1 b.1 hadj (hpc.symm.trans hok.1.symm)⟩
                  · cases hs₁'
                · dsimp only at hs₁'
                  split_ifs at hs₁' with hok
                  · rw [Finset.mem_singleton] at hs₁'; subst hs₁'
                    exact ⟨a.1, a.2, b.1, b.2, rfl, Or.inr hok⟩
                  · cases hs₁'
            | cons c w =>
                exfalso
                rw [FinNFA.evalFrom, FinNFA.evalFrom, FinNFA.evalFrom] at hreach
                have hstep1 : ∀ s ∈ (ghGenYesNFA G t χ col).stepSet {.inl ()} a,
                    (∃ p, s = .inr (.inl p)) ∨ (∃ u, s = .inr (.inr (.inl u))) := by
                  intro s hs; rw [FinNFA.stepSet, Finset.singleton_biUnion] at hs; dsimp only [ghGenYesNFA] at hs
                  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                    Finset.mem_univ, true_and, Finset.mem_singleton] at hs
                  rcases hs with ⟨p, _, rfl⟩ | rfl
                  · exact Or.inl ⟨p, rfl⟩
                  · exact Or.inr ⟨a.1, rfl⟩
                have hstep2 : ∀ s ∈ (ghGenYesNFA G t χ col).stepSet
                      ((ghGenYesNFA G t χ col).stepSet {.inl ()} a) b,
                    s = .inr (.inr (.inr ())) := by
                  intro s hs; rw [FinNFA.stepSet, Finset.mem_biUnion] at hs; obtain ⟨s₀, hs₀, hs'⟩ := hs
                  rcases hstep1 s₀ hs₀ with ⟨p, rfl⟩ | ⟨u, rfl⟩ <;>
                    (dsimp only [ghGenYesNFA] at hs'; split_ifs at hs' <;>
                      [exact Finset.mem_singleton.mp hs'; cases hs'])
                have hstep3 : (ghGenYesNFA G t χ col).stepSet
                      ((ghGenYesNFA G t χ col).stepSet
                        ((ghGenYesNFA G t χ col).stepSet {.inl ()} a) b) c = ∅ := by
                  ext s; rw [FinNFA.stepSet, Finset.mem_biUnion]; constructor
                  · rintro ⟨s₁, hs₁, hs₂⟩
                    have h1 := hstep2 s₁ hs₁; rw [h1] at hs₂; cases hs₂
                  · intro h; simp at h
                rw [hstep3] at hreach
                have hempty : ∀ xs : List (V × Fin t),
                    (ghGenYesNFA G t χ col).evalFrom ∅ xs = ∅ := fun xs => by
                  induction xs with
                  | nil => rfl
                  | cons d _ ih =>
                      rw [FinNFA.evalFrom]; have h0 : (ghGenYesNFA G t χ col).stepSet ∅ d = ∅ := Finset.biUnion_empty
                      rw [h0]; exact ih
                rw [hempty] at hreach; cases hreach
  · rintro ⟨u, i, v, j, rfl, ⟨rfl, rfl⟩ | ⟨hne, hnadj⟩⟩
    · rw [FinNFA.mem_accepts_iff]
      refine ⟨.inl (), Finset.mem_singleton_self _, .inr (.inr (.inr ())), Finset.mem_singleton_self _, ?_⟩
      rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff]; refine ⟨.inr (.inl (col u, i)), ?_, ?_⟩
      · simp [FinNFA.stepSet, ghGenYesNFA]
      · simp [FinNFA.evalFrom, FinNFA.stepSet, ghGenYesNFA]
    · rw [FinNFA.mem_accepts_iff]
      refine ⟨.inl (), Finset.mem_singleton_self _, .inr (.inr (.inr ())), Finset.mem_singleton_self _, ?_⟩
      rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff]
      refine ⟨.inr (.inr (.inl u)), by simp [FinNFA.stepSet, ghGenYesNFA], ?_⟩
      simp [FinNFA.evalFrom, FinNFA.stepSet, ghGenYesNFA, hne, hnadj]
/-- **Binary Gruber–Holzer (`2007`) Language (`ghBinLang`):**
encodes `ghGenDFA G (2^(2n))` over `Bool` via bit order
`encBits n u.1 ++ encBits (2*n) i.1 ++ encBits (2*n) j.1 ++ encBits n v.1` (`length = 6 * n`). -/
def ghBinLang {n : ℕ} (G : SimpleGraph (Fin (2 ^ n))) : Language Bool :=
  { w | ∃ (u v : Fin (2 ^ n)) (i j : Fin (2 ^ (2 * n))),
    w = encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1 ∧
      ghEdgeRel G (2 ^ (2 * n)) u i v j }
private theorem ghBin_split_unique {n : ℕ} {u₁ u₂ v₁ v₂ : Fin (2 ^ n)} {i₁ i₂ j₁ j₂ : Fin (2 ^ (2 * n))}
    (h : encBits n u₁.1 ++ encBits (2 * n) i₁.1 ++ encBits (2 * n) j₁.1 ++ encBits n v₁.1 =
         encBits n u₂.1 ++ encBits (2 * n) i₂.1 ++ encBits (2 * n) j₂.1 ++ encBits n v₂.1) :
    u₁ = u₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ v₁ = v₂ := by
  have h1 := congrArg (List.take n) h
  have hlen3 : ∀ (u : Fin (2 ^ n)) (i : Fin (2 ^ (2 * n))),
      (encBits n u.1 ++ encBits (2 * n) i.1).length = 3 * n := fun u i => by
    simp [encBits_length]; omega
  have hlen5 : ∀ (u : Fin (2 ^ n)) (i j : Fin (2 ^ (2 * n))),
      (encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1).length = 5 * n := fun u i j => by
    simp [encBits_length]; omega
  have hu : u₁ = u₂ := Fin.ext (encBits_inj u₁.isLt u₂.isLt (by
    simp only [List.append_assoc] at h1
    rwa [List.take_left' (encBits_length n u₁.1), List.take_left' (encBits_length n u₂.1)] at h1))
  subst hu
  have h2 := List.append_cancel_left (by simpa [List.append_assoc] using h :
    encBits n u₁.1 ++ (encBits (2 * n) i₁.1 ++ encBits (2 * n) j₁.1 ++ encBits n v₁.1) =
    encBits n u₁.1 ++ (encBits (2 * n) i₂.1 ++ encBits (2 * n) j₂.1 ++ encBits n v₂.1))
  have hi : i₁ = i₂ := Fin.ext (encBits_inj i₁.isLt i₂.isLt (by
    have ht := congrArg (List.take (2 * n)) h2; simp only [List.append_assoc] at ht
    rwa [List.take_left' (encBits_length (2 * n) i₁.1), List.take_left' (encBits_length (2 * n) i₂.1)] at ht))
  subst hi
  have h3 := List.append_cancel_left (by simpa [List.append_assoc] using h2 :
    encBits (2 * n) i₁.1 ++ (encBits (2 * n) j₁.1 ++ encBits n v₁.1) =
    encBits (2 * n) i₁.1 ++ (encBits (2 * n) j₂.1 ++ encBits n v₂.1))
  have hj : j₁ = j₂ := Fin.ext (encBits_inj j₁.isLt j₂.isLt (by
    have ht := congrArg (List.take (2 * n)) h3
    rwa [List.take_left' (encBits_length (2 * n) j₁.1), List.take_left' (encBits_length (2 * n) j₂.1)] at ht))
  subst hj; have h4 := List.append_cancel_left h3; exact ⟨rfl, rfl, rfl, Fin.ext (encBits_inj v₁.isLt v₂.isLt h4)⟩
/-- State type of the binary DFA `ghBinDFA` recognizing `ghBinLang G` (`≤ 8 * n * 2^(3n)` states). -/
inductive GHBinDFAState (n : ℕ) : Type
  | readU (k : Fin n) (val : Fin (2 ^ k.1))
  | readI (u : Fin (2 ^ n)) (k : Fin (2 * n)) (val : Fin (2 ^ k.1))
  | readJ (u : Fin (2 ^ n)) (i : Fin (2 ^ (2 * n))) (eqIJ : Bool) (k : Fin (2 * n))
  | readV (u : Fin (2 ^ n)) (eqIJ : Bool) (k : Fin n) (val : Fin (2 ^ k.1))
  | acc
  deriving DecidableEq
private def ghBinDFAStateEquiv (n : ℕ) : GHBinDFAState n ≃ (Σ k : Fin n, Fin (2 ^ k.1)) ⊕
      (Fin (2 ^ n) × Σ k : Fin (2 * n), Fin (2 ^ k.1)) ⊕
      (Fin (2 ^ n) × Fin (2 ^ (2 * n)) × Bool × Fin (2 * n)) ⊕
      (Fin (2 ^ n) × Bool × Σ k : Fin n, Fin (2 ^ k.1)) ⊕ Unit where
  toFun
    | .readU k v => .inl ⟨k, v⟩
    | .readI u k v => .inr (.inl (u, ⟨k, v⟩))
    | .readJ u i e k => .inr (.inr (.inl (u, i, e, k)))
    | .readV u e k v => .inr (.inr (.inr (.inl (u, e, ⟨k, v⟩))))
    | .acc => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl ⟨k, v⟩ => .readU k v
    | .inr (.inl (u, ⟨k, v⟩)) => .readI u k v
    | .inr (.inr (.inl (u, i, e, k))) => .readJ u i e k
    | .inr (.inr (.inr (.inl (u, e, ⟨k, v⟩)))) => .readV u e k v
    | .inr (.inr (.inr (.inr ()))) => .acc
  left_inv | .readU _ _ => rfl | .readI _ _ _ => rfl | .readJ _ _ _ _ => rfl | .readV _ _ _ _ => rfl | .acc => rfl
  right_inv
    | .inl ⟨_, _⟩ => rfl | .inr (.inl (_, ⟨_, _⟩)) => rfl | .inr (.inr (.inl (_, _, _, _))) => rfl
    | .inr (.inr (.inr (.inl (_, _, ⟨_, _⟩)))) => rfl | .inr (.inr (.inr (.inr ()))) => rfl
private noncomputable instance instFintypeGHBinDFAState (n : ℕ) : Fintype (GHBinDFAState n) :=
  Fintype.ofEquiv _ (ghBinDFAStateEquiv n).symm
/-- Exact binary DFA recognizing `ghBinLang G` with `≤ 8 * n * 2^(3n) + 2` states (`1 ≤ n`). -/
def ghBinDFA {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj] :
    FinDFA Bool (Option (GHBinDFAState n)) where
  start := some (.readU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)
  accept q := decide (q = some .acc)
  step q bit :=
    let extVal (k val : ℕ) (b : Bool) : ℕ := val + (if b then 2 ^ k else 0)
    have hext_lt : ∀ k val (h : val < 2 ^ k) (b : Bool), extVal k val b < 2 ^ (k + 1) := fun k val h b => by
      dsimp only [extVal]; rw [Nat.pow_succ]; cases b <;> simp <;> omega
    match q with
    | some (.readU k val) =>
        let nv := extVal k.1 val.1 bit
        if hk : k.1 + 1 < n then some (.readU ⟨k.1 + 1, hk⟩ ⟨nv, hext_lt k.1 val.1 val.isLt bit⟩)
        else some (.readI ⟨nv, by
            have hlt := hext_lt k.1 val.1 val.isLt bit; rwa [show k.1 + 1 = n by have := k.isLt; omega] at hlt⟩
          ⟨0, by omega⟩ ⟨0, Nat.one_le_two_pow⟩)
    | some (.readI u k val) =>
        let nv := extVal k.1 val.1 bit
        if hk : k.1 + 1 < 2 * n then some (.readI u ⟨k.1 + 1, hk⟩ ⟨nv, hext_lt k.1 val.1 val.isLt bit⟩)
        else some (.readJ u ⟨nv, by
            have hlt := hext_lt k.1 val.1 val.isLt bit
            rwa [show k.1 + 1 = 2 * n by have := k.isLt; omega] at hlt⟩
          true ⟨0, by omega⟩)
    | some (.readJ u i eqIJ k) =>
        let neq := eqIJ && decide (bit = i.1.testBit k.1)
        if hk : k.1 + 1 < 2 * n then some (.readJ u i neq ⟨k.1 + 1, hk⟩)
        else some (.readV u neq ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)
    | some (.readV u eqIJ k val) =>
        let nv := extVal k.1 val.1 bit
        if hk : k.1 + 1 < n then some (.readV u eqIJ ⟨k.1 + 1, hk⟩ ⟨nv, hext_lt k.1 val.1 val.isLt bit⟩)
        else
          let v : Fin (2 ^ n) := ⟨nv, by
            have hlt := hext_lt k.1 val.1 val.isLt bit; rwa [show k.1 + 1 = n by have := k.isLt; omega] at hlt⟩
          if (u = v ∧ eqIJ = true) ∨ (u ≠ v ∧ ¬ G.Adj u v) then some .acc else none
    | _ => none
/-- State count upper bound `≤ 8 * n * 2^(3n) + 2` for `ghBinDFA`. -/
theorem ghBinDFA_card_le {n : ℕ} (_hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj] :
    Fintype.card (Option (GHBinDFAState n)) ≤ 8 * n * 2 ^ (3 * n) + 2 := by
  classical
  have hsum : ∀ m : ℕ, ∑ k : Fin m, 2 ^ k.1 < 2 ^ m := fun m => by
    induction m with | zero => simp | succ m ih => rw [Fin.sum_univ_castSucc]; simp [Nat.pow_succ]; omega
  rw [Fintype.card_option, Fintype.card_congr (ghBinDFAStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_sigma]
  have h1 : ∑ k : Fin n, 2 ^ k.1 ≤ 2 ^ n := Nat.le_of_lt (hsum n)
  have h2 : ∑ k : Fin (2 * n), 2 ^ k.1 ≤ 2 ^ (2 * n) := Nat.le_of_lt (hsum (2 * n))
  have hmul : 2 ^ n * 2 ^ (2 * n) = 2 ^ (3 * n) := by rw [← pow_add, show n + 2 * n = 3 * n by omega]
  have h12 : 2 ^ n * ∑ k : Fin (2 * n), 2 ^ k.1 ≤ 2 ^ (3 * n) := by rw [← hmul]; exact Nat.mul_le_mul_left _ h2
  have h1_le : 2 ^ n ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2_le : 2 ^ (2 * n) ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2n_le : 2 ^ n * (2 ^ (2 * n) * (2 * (2 * n))) ≤ 4 * n * 2 ^ (3 * n) := by
    rw [show 2 ^ n * (2 ^ (2 * n) * (2 * (2 * n))) = 4 * n * (2 ^ n * 2 ^ (2 * n)) by ring, hmul]
  have h3_le : 2 ^ n * (2 * ∑ k : Fin n, 2 ^ k.1) ≤ 2 * 2 ^ (3 * n) := by
    have : 2 * ∑ k : Fin n, 2 ^ k.1 ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 h1
    have h4 : 2 ^ n * (2 * 2 ^ n) = 2 * 2 ^ (2 * n) := by rw [show 2 * n = n + n by omega, pow_add]; ring
    have h5 : 2 ^ n * (2 * ∑ k : Fin n, 2 ^ k.1) ≤ 2 ^ n * (2 * 2 ^ n) := Nat.mul_le_mul_left _ this; linarith [h2_le]
  have hn1 : 2 ^ (3 * n) ≤ n * 2 ^ (3 * n) := by simpa [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (3 * n)) _hn
  have hb1 : ∑ k : Fin n, 2 ^ k.1 ≤ n * 2 ^ (3 * n) := le_trans (le_trans h1 h1_le) hn1
  have hb2 : 2 ^ n * ∑ k : Fin (2 * n), 2 ^ k.1 ≤ n * 2 ^ (3 * n) := le_trans h12 hn1
  have hn2 : 2 * 2 ^ (3 * n) ≤ 2 * n * 2 ^ (3 * n) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hn1
  have hb3 : 2 ^ n * (2 * ∑ k : Fin n, 2 ^ k.1) ≤ 2 * n * 2 ^ (3 * n) := le_trans h3_le hn2
  have hk2 : 2 * (n * 2 ^ (3 * n)) = 2 * n * 2 ^ (3 * n) := by ring
  have hk4 : 4 * (n * 2 ^ (3 * n)) = 4 * n * 2 ^ (3 * n) := by ring
  have hk8 : 8 * (n * 2 ^ (3 * n)) = 8 * n * 2 ^ (3 * n) := (by ring); linarith
private theorem encBits_succ (k v : ℕ) : encBits (k + 1) v = v.testBit 0 :: encBits k (v / 2) := by
  simp only [encBits, List.ofFn_succ, Fin.val_zero, Fin.val_succ]
  refine congrArg (v.testBit 0 :: ·) (congrArg List.ofFn (funext fun i => ?_))
  simp only [Nat.testBit, Nat.add_comm i.1 1, Nat.shiftRight_add, Nat.shiftRight_one]
/-- Little-endian natural value of a `Word = List Bool`. -/
def bitVal (xs : Word) : ℕ :=
  xs.foldr (fun b r => (if b then 1 else 0) + 2 * r) 0
/-- Strict upper bound `bitVal xs < 2 ^ xs.length`. -/
theorem bitVal_lt (xs : Word) : bitVal xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [bitVal]
  | cons b xs ih =>
      unfold bitVal; rw [List.foldr_cons]; rw [List.length_cons, Nat.pow_succ']
      cases b <;> dsimp
      · change 0 + 2 * bitVal xs < 2 * 2 ^ xs.length; omega
      · change 1 + 2 * bitVal xs < 2 * 2 ^ xs.length; omega
/-- Left-inverse identity `bitVal (encBits k v) = v` for `v < 2 ^ k`. -/
theorem bitVal_encBits : ∀ (k v : ℕ), v < 2 ^ k → bitVal (encBits k v) = v
  | 0, v, hv => by simp [encBits, bitVal]; omega
  | k + 1, v, hv => by
      have hv2 : v / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hv; omega
      rw [encBits_succ, bitVal, List.foldr_cons]
      change (if v.testBit 0 then 1 else 0) + 2 * bitVal (encBits k (v / 2)) = v; rw [bitVal_encBits k (v / 2) hv2]
      have htb : v.testBit 0 = decide (v % 2 = 1) := by
        unfold Nat.testBit
        rw [Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
      rw [htb]; by_cases h : v % 2 = 1 <;> simp [h] <;> omega
/-- Right-inverse identity `encBits k (bitVal xs) = xs` for `xs.length = k`. -/
theorem encBits_bitVal : ∀ (k : ℕ) (xs : Word), xs.length = k → encBits k (bitVal xs) = xs
  | 0, [], _ => rfl
  | k + 1, b :: xs, hx => by
      have hx' : xs.length = k := by simp at hx; exact hx
      have hdv : bitVal (b :: xs) / 2 = bitVal xs := by
        simp only [bitVal, List.foldr_cons]; cases b
        · simp
        · simp; omega
      have htb : (bitVal (b :: xs)).testBit 0 = b := by
        unfold Nat.testBit
        rw [Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
        simp only [bitVal, List.foldr_cons]; cases b <;> simp
      rw [encBits_succ, htb, hdv, encBits_bitVal k xs hx']
private theorem ghBinDFA_eval_bits_u {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (hm : m < n) (val : ℕ) (hval : val < 2 ^ m) (v : Word) (hv : m + v.length = n),
      (ghBinDFA hn G).evalFrom (some (.readU ⟨m, hm⟩ ⟨val, hval⟩)) v =
        some (.readI ⟨val + 2 ^ m * bitVal v, by
          have hlt := bitVal_lt v; have hp : 2 ^ m * 2 ^ v.length = 2 ^ n := by rw [← pow_add, hv]
          nlinarith⟩ ⟨0, by omega⟩ ⟨0, Nat.one_le_two_pow⟩)
  | m, hm, val, hval, [], hv => by simp at hv; omega
  | m, hm, val, hval, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hlt_b : val + (if b then 2 ^ m else 0) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; cases b <;> simp <;> omega
      by_cases hm' : m + 1 < n
      · have hs : (ghBinDFA hn G).step (some (.readU ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.readU ⟨m + 1, hm'⟩ ⟨val + (if b then 2 ^ m else 0), hlt_b⟩) := by
          dsimp only [ghBinDFA]; simp [hm']
        rw [hs, ghBinDFA_eval_bits_u hn G (m + 1) hm' _ hlt_b xs (by simp at hv; omega)]; congr 2; ext
        simp only [bitVal, List.foldr_cons, Nat.pow_succ']
        cases b <;> simp <;> ring
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega)
        subst hnil
        have hs : (ghBinDFA hn G).step (some (.readU ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.readI ⟨val + (if b then 2 ^ m else 0), by rwa [show m + 1 = n by omega] at hlt_b⟩
              ⟨0, by omega⟩ ⟨0, Nat.one_le_two_pow⟩) := by
          dsimp only [ghBinDFA]; simp [hm']
        rw [hs, finDFA_evalFrom_nil]; congr 2; ext; simp only [bitVal, List.foldr_cons, List.foldr_nil]
        cases b <;> simp
private theorem ghBinDFA_eval_bits_i {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj]
    (u : Fin (2 ^ n)) :
    ∀ (m : ℕ) (hm : m < 2 * n) (val : ℕ) (hval : val < 2 ^ m) (v : Word) (hv : m + v.length = 2 * n),
      (ghBinDFA hn G).evalFrom (some (.readI u ⟨m, hm⟩ ⟨val, hval⟩)) v =
        some (.readJ u ⟨val + 2 ^ m * bitVal v, by
          have hlt := bitVal_lt v; have hp : 2 ^ m * 2 ^ v.length = 2 ^ (2 * n) := by rw [← pow_add, hv]
          nlinarith⟩ true ⟨0, by omega⟩)
  | m, hm, val, hval, [], hv => by simp at hv; omega
  | m, hm, val, hval, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hlt_b : val + (if b then 2 ^ m else 0) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; cases b <;> simp <;> omega
      by_cases hm' : m + 1 < 2 * n
      · have hs : (ghBinDFA hn G).step (some (.readI u ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.readI u ⟨m + 1, hm'⟩ ⟨val + (if b then 2 ^ m else 0), hlt_b⟩) := by
          dsimp only [ghBinDFA]; simp [hm']
        rw [hs, ghBinDFA_eval_bits_i hn G u (m + 1) hm' _ hlt_b xs (by simp at hv; omega)]; congr 2; ext
        simp only [bitVal, List.foldr_cons, Nat.pow_succ']
        cases b <;> simp <;> ring
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega)
        subst hnil
        have hs : (ghBinDFA hn G).step (some (.readI u ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.readJ u ⟨val + (if b then 2 ^ m else 0), by rwa [show m + 1 = 2 * n by omega] at hlt_b⟩
              true ⟨0, by omega⟩) := by
          dsimp only [ghBinDFA]; simp [hm']
        rw [hs, finDFA_evalFrom_nil]; congr 2; ext; simp only [bitVal, List.foldr_cons, List.foldr_nil]
        cases b <;> simp
private theorem ghBinDFA_eval_bits_j {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj]
    (u : Fin (2 ^ n)) (i : Fin (2 ^ (2 * n))) :
    ∀ (m : ℕ) (hm : m < 2 * n) (eqIJ : Bool) (v : Word) (_hv : m + v.length = 2 * n),
      (ghBinDFA hn G).evalFrom (some (.readJ u i eqIJ ⟨m, hm⟩)) v =
        some (.readV u (eqIJ && decide (v = List.ofFn fun idx : Fin v.length => i.1.testBit (m + idx.1)))
          ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)
  | m, hm, eqIJ, [], hv => by simp at hv; omega
  | m, hm, eqIJ, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have heq_f : (fun idx : Fin xs.length => i.1.testBit (m + (idx.1 + 1))) =
          (fun idx : Fin xs.length => i.1.testBit (m + 1 + idx.1)) := by
        funext idx; rw [show m + (idx.1 + 1) = m + 1 + idx.1 by omega]
      have hcon : (eqIJ && decide (b = i.1.testBit m) &&
          decide (xs = List.ofFn fun idx : Fin xs.length => i.1.testBit (m + 1 + idx.1))) =
          (eqIJ && decide (b :: xs = List.ofFn fun idx : Fin (b :: xs).length => i.1.testBit (m + idx.1))) := by
        rw [List.ofFn_succ]; simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, heq_f]
        let R := List.ofFn fun idx : Fin xs.length => i.1.testBit (m + 1 + idx.1)
        change (eqIJ && decide (b = i.1.testBit m) && decide (xs = R)) =
          (eqIJ && decide (b :: xs = i.1.testBit m :: R))
        by_cases hb : b = i.1.testBit m <;> by_cases hxs : xs = R
        · rw [decide_eq_true hb, decide_eq_true hxs, decide_eq_true (congrArg₂ (· :: ·) hb hxs)]
          cases eqIJ <;> rfl
        · rw [decide_eq_true hb, decide_eq_false hxs,
            decide_eq_false (fun h => hxs (List.cons.inj h).2)]
          cases eqIJ <;> rfl
        · rw [decide_eq_false hb, decide_eq_true hxs,
            decide_eq_false (fun h => hb (List.cons.inj h).1)]
          cases eqIJ <;> rfl
        · rw [decide_eq_false hb, decide_eq_false hxs,
            decide_eq_false (fun h => hb (List.cons.inj h).1)]
          cases eqIJ <;> rfl
      by_cases hm' : m + 1 < 2 * n
      · have hs : (ghBinDFA hn G).step (some (.readJ u i eqIJ ⟨m, hm⟩)) b =
            some (.readJ u i (eqIJ && decide (b = i.1.testBit m)) ⟨m + 1, hm'⟩) := by
          dsimp only [ghBinDFA]; simp [hm']
        simpa only [hs, hcon] using ghBinDFA_eval_bits_j hn G u i (m + 1) hm'
          (eqIJ && decide (b = i.1.testBit m)) xs (by simp at hv; omega)
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega)
        subst hnil
        have hs : (ghBinDFA hn G).step (some (.readJ u i eqIJ ⟨m, hm⟩)) b =
            some (.readV u (eqIJ && decide (b = i.1.testBit m)) ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩) := by
          dsimp only [ghBinDFA]; simp [hm']
        rw [hs, finDFA_evalFrom_nil]
        have hdec_nil : decide ([] = List.ofFn fun idx : Fin ([] : Word).length =>
            i.1.testBit (m + 1 + idx.1)) = true := rfl
        congr 2; rw [← hcon, hdec_nil, Bool.and_true]
private theorem ghBinDFA_eval_bits_v {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj]
    (u : Fin (2 ^ n)) (eqIJ : Bool) :
    ∀ (m : ℕ) (hm : m < n) (val : ℕ) (hval : val < 2 ^ m) (v : Word) (hv : m + v.length = n),
      (ghBinDFA hn G).evalFrom (some (.readV u eqIJ ⟨m, hm⟩ ⟨val, hval⟩)) v =
        (let vf : Fin (2 ^ n) := ⟨val + 2 ^ m * bitVal v, by
          have hlt := bitVal_lt v; have hp : 2 ^ m * 2 ^ v.length = 2 ^ n := by rw [← pow_add, hv]
          nlinarith⟩
         if (u = vf ∧ eqIJ = true) ∨ (u ≠ vf ∧ ¬ G.Adj u vf) then some .acc else none)
  | m, hm, val, hval, [], hv => by simp at hv; omega
  | m, hm, val, hval, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hlt_b : val + (if b then 2 ^ m else 0) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; cases b <;> simp <;> omega
      by_cases hm' : m + 1 < n
      · have hs : (ghBinDFA hn G).step (some (.readV u eqIJ ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.readV u eqIJ ⟨m + 1, hm'⟩ ⟨val + (if b then 2 ^ m else 0), hlt_b⟩) := by
          dsimp only [ghBinDFA]; simp [hm']
        rw [hs, ghBinDFA_eval_bits_v hn G u eqIJ (m + 1) hm' _ hlt_b xs (by simp at hv; omega)]
        have heq : val + (if b then 2 ^ m else 0) + 2 ^ (m + 1) * bitVal xs =
            val + 2 ^ m * bitVal (b :: xs) := by
          simp only [bitVal, List.foldr_cons, Nat.pow_succ']; cases b <;> simp <;> ring
        have hfin : (⟨val + (if b then 2 ^ m else 0) + 2 ^ (m + 1) * bitVal xs, by
            have hlt := bitVal_lt xs; have hxs_len : m + 1 + xs.length = n := by simp at hv; omega
            have hp : 2 ^ (m + 1) * 2 ^ xs.length = 2 ^ n := by rw [← pow_add, hxs_len]
            have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
            cases b <;> simp <;> nlinarith⟩ : Fin (2 ^ n)) = ⟨val + 2 ^ m * bitVal (b :: xs), by
            have hlt := bitVal_lt (b :: xs); have hp : 2 ^ m * 2 ^ (b :: xs).length = 2 ^ n := by rw [← pow_add, hv]
            nlinarith⟩ := Fin.ext heq
        simp only [hfin]
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega)
        subst hnil; dsimp only [ghBinDFA]; simp only [hm', ↓reduceDIte, finDFA_evalFrom_nil]
        have heq : val + (if b then 2 ^ m else 0) = val + 2 ^ m * bitVal [b] := by
          simp only [bitVal, List.foldr_cons, List.foldr_nil]; cases b <;> simp
        have hfin : (⟨val + (if b then 2 ^ m else 0), by
            have : m + 1 = n := by omega
            rwa [← this]⟩ : Fin (2 ^ n)) = ⟨val + 2 ^ m * bitVal [b], by
            have hlt := bitVal_lt [b]; have hp : 2 ^ m * 2 ^ ([b] : Word).length = 2 ^ n := by rw [← pow_add, hv]
            nlinarith⟩ := Fin.ext heq
        simp only [hfin]
private def ghBinPhaseLen (n : ℕ) : Option (GHBinDFAState n) → ℕ
  | some (.readU k _) => 6 * n - k.1
  | some (.readI _ k _) => 5 * n - k.1
  | some (.readJ _ _ _ k) => 3 * n - k.1
  | some (.readV _ _ k _) => n - k.1
  | some .acc => 0
  | none => 0
private theorem ghBinDFA_evalFrom_none {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] : ∀ (w : Word), (ghBinDFA hn G).evalFrom none w ≠ some .acc
  | [] => by simp [finDFA_evalFrom_nil]
  | _ :: w => by rw [finDFA_evalFrom_cons]; exact ghBinDFA_evalFrom_none hn G w
private theorem evalFrom_ite_some_none {α σ : Type} (D : FinDFA α (Option σ))
    (P : Prop) [Decidable P] (s acc : σ) (w : List α)
    (hnone : ∀ xs, D.evalFrom none xs ≠ some acc)
    (h : D.evalFrom (if P then some s else none) w = some acc) :
    D.evalFrom (some s) w = some acc := by
  by_cases hp : P
  · rwa [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h
  · rw [ite_eq_right_iff.mpr (fun hy => absurd hy hp)] at h
    exact absurd h (hnone w)
private theorem ghBinDFA_evalFrom_acc_len {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj] :
    ∀ (w : Word) (st : Option (GHBinDFAState n)),
      (ghBinDFA hn G).evalFrom st w = some .acc → w.length = ghBinPhaseLen n st
  | [], some .acc, _ => rfl
  | [], some (.readU _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.readI _ _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.readJ _ _ _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.readV _ _ _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], none, h => by simp [finDFA_evalFrom_nil] at h
  | b :: w, none, h => absurd h (ghBinDFA_evalFrom_none hn G (b :: w))
  | b :: w, some .acc, h => by
      have hs : (ghBinDFA hn G).step (some .acc) b = none := rfl
      rw [finDFA_evalFrom_cons, hs] at h; exact absurd h (ghBinDFA_evalFrom_none hn G w)
  | b :: w, some (.readU k val), h => by
      rw [finDFA_evalFrom_cons] at h; dsimp only [ghBinDFA] at h
      by_cases hk : k.1 + 1 < n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinDFA_evalFrom_acc_len hn G w _ h
        simp only [ghBinPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinDFA_evalFrom_acc_len hn G w _ h
        simp only [ghBinPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
  | b :: w, some (.readI u k val), h => by
      rw [finDFA_evalFrom_cons] at h; dsimp only [ghBinDFA] at h
      by_cases hk : k.1 + 1 < 2 * n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinDFA_evalFrom_acc_len hn G w _ h
        simp only [ghBinPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinDFA_evalFrom_acc_len hn G w _ h
        simp only [ghBinPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
  | b :: w, some (.readJ u i eqIJ k), h => by
      rw [finDFA_evalFrom_cons] at h; dsimp only [ghBinDFA] at h
      by_cases hk : k.1 + 1 < 2 * n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinDFA_evalFrom_acc_len hn G w _ h
        simp only [ghBinPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinDFA_evalFrom_acc_len hn G w _ h
        simp only [ghBinPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
  | b :: w, some (.readV u eqIJ k val), h => by
      have hif : (if b then 2 ^ k.1 else 0) ≤ 2 ^ k.1 := by cases b <;> simp
      have hv_lt1 : val.1 + (if b then 2 ^ k.1 else 0) < 2 ^ (k.1 + 1) := by have := val.isLt; rw [pow_succ]; omega
      have hv_lt2 : ¬ (k.1 + 1 < n) → val.1 + (if b then 2 ^ k.1 else 0) < 2 ^ n := fun hk => by
        have hk_eq : k.1 + 1 = n := by have := k.isLt; omega
        calc val.1 + (if b then 2 ^ k.1 else 0) < 2 ^ (k.1 + 1) := hv_lt1
          _ = 2 ^ n := by rw [hk_eq]
      have hs : (ghBinDFA hn G).step (some (.readV u eqIJ k val)) b =
          if hk : k.1 + 1 < n then
            some (.readV u eqIJ ⟨k.1 + 1, hk⟩ ⟨val.1 + if b then 2 ^ k.1 else 0, hv_lt1⟩)
          else
            let v : Fin (2 ^ n) := ⟨val.1 + if b then 2 ^ k.1 else 0, hv_lt2 hk⟩
            if (u = v ∧ eqIJ = true) ∨ (u ≠ v ∧ ¬ G.Adj u v) then some .acc else none := rfl
      rw [finDFA_evalFrom_cons, hs] at h
      by_cases hk : k.1 + 1 < n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinDFA_evalFrom_acc_len hn G w _ h
        simp only [ghBinPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have h' := evalFrom_ite_some_none (ghBinDFA hn G) _ .acc .acc w
          (fun xs heq => absurd heq (ghBinDFA_evalFrom_none hn G xs)) h
        have ih := ghBinDFA_evalFrom_acc_len hn G w _ h'
        simp only [ghBinPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
/-- Exact accepted language characterization `ghBinDFA_accepts_iff` (`accepts = ghBinLang G`). -/
theorem ghBinDFA_accepts_iff {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj] (w : Word) :
    w ∈ (ghBinDFA hn G).accepts ↔ w ∈ ghBinLang G := by
  classical
  have heval_word : ∀ (u v : Fin (2 ^ n)) (i j : Fin (2 ^ (2 * n))),
      (ghBinDFA hn G).eval (encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1) =
        (if ghEdgeRel G (2 ^ (2 * n)) u i v j then some (.acc : GHBinDFAState n) else none) := fun u v i j => by
    change (ghBinDFA hn G).evalFrom (some (.readU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩))
      (encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1) = _
    rw [List.append_assoc, List.append_assoc, finDFA_evalFrom_append,
      ghBinDFA_eval_bits_u hn G 0 hn 0 Nat.one_le_two_pow (encBits n u.1) (by simp [encBits_length])]
    have hu_eq : (⟨0 + 2 ^ 0 * bitVal (encBits n u.1), by
        have hlt := bitVal_lt (encBits n u.1)
        have hp : 2 ^ 0 * 2 ^ (encBits n u.1).length = 2 ^ n := by simp [encBits_length]
        nlinarith⟩ : Fin (2 ^ n)) = u := Fin.ext (by simp [bitVal_encBits n u.1 u.isLt])
    rw [hu_eq, finDFA_evalFrom_append,
      ghBinDFA_eval_bits_i hn G u 0 (by omega) 0 Nat.one_le_two_pow (encBits (2 * n) i.1) (by simp [encBits_length])]
    have hi_eq : (⟨0 + 2 ^ 0 * bitVal (encBits (2 * n) i.1), by
        have hlt := bitVal_lt (encBits (2 * n) i.1)
        have hp : 2 ^ 0 * 2 ^ (encBits (2 * n) i.1).length = 2 ^ (2 * n) := by simp [encBits_length]
        nlinarith⟩ : Fin (2 ^ (2 * n))) = i := Fin.ext (by simp [bitVal_encBits (2 * n) i.1 i.isLt])
    rw [hi_eq, finDFA_evalFrom_append,
      ghBinDFA_eval_bits_j hn G u i 0 (by omega) true (encBits (2 * n) j.1) (by simp [encBits_length])]
    have hj_dec : decide (encBits (2 * n) j.1 =
        List.ofFn fun idx : Fin (encBits (2 * n) j.1).length => i.1.testBit (0 + idx.1)) =
        decide (i = j) := by
      have hof : (List.ofFn fun idx : Fin (encBits (2 * n) j.1).length => i.1.testBit (0 + idx.1)) =
          encBits (2 * n) i.1 := by
        dsimp only [encBits]; simp only [Nat.zero_add]; exact List.ext_getElem (by simp) fun idx h1 h2 => by simp
      rw [hof]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, decide_false, decide_eq_false_iff_not]
        exact fun h => hij (Fin.ext (encBits_inj i.isLt j.isLt h.symm))
    rw [hj_dec, Bool.true_and,
      ghBinDFA_eval_bits_v hn G u (decide (i = j)) 0 hn 0 Nat.one_le_two_pow (encBits n v.1) (by simp [encBits_length])]
    have hv_eq : (⟨0 + 2 ^ 0 * bitVal (encBits n v.1), by
        have hlt := bitVal_lt (encBits n v.1)
        have hp : 2 ^ 0 * 2 ^ (encBits n v.1).length = 2 ^ n := by simp [encBits_length]
        nlinarith⟩ : Fin (2 ^ n)) = v := Fin.ext (by simp [bitVal_encBits n v.1 v.isLt])
    simp only [hv_eq, decide_eq_true_eq, ghEdgeRel]; congr 1
  rw [finDFA_mem_accepts_iff]; constructor
  · intro hw
    have hacc_eq : (ghBinDFA hn G).eval w = some .acc := by
      cases hev : (ghBinDFA hn G).eval w with
      | none => rw [hev] at hw; simp [ghBinDFA] at hw
      | some st => cases st <;> (try rfl); all_goals (rw [hev] at hw; simp [ghBinDFA] at hw)
    have hlen : w.length = 6 * n := by
      have hacc_from := hacc_eq; rw [finDFA_eval_eq] at hacc_from
      have hl := ghBinDFA_evalFrom_acc_len hn G w (ghBinDFA hn G).start hacc_from
      simpa [ghBinDFA, ghBinPhaseLen] using hl
    let wu := w.take n; let w1 := w.drop n; let wi := w1.take (2 * n); let w2 := w1.drop (2 * n)
    let wj := w2.take (2 * n); let wv := w2.drop (2 * n); have hwu_len : wu.length = n := by simp [wu, hlen]; omega
    have hwi_len : wi.length = 2 * n := by simp [wi, w1, hlen]; omega
    have hwj_len : wj.length = 2 * n := by simp [wj, w2, w1, hlen]; omega
    have hwv_len : wv.length = n := by simp [wv, w2, w1, hlen]; omega
    have hw_split : w = wu ++ wi ++ wj ++ wv := by
      have h1 : wu ++ w1 = w := List.take_append_drop n w
      have h2 : wi ++ w2 = w1 := List.take_append_drop (2 * n) w1
      have h3 : wj ++ wv = w2 := List.take_append_drop (2 * n) w2
      rw [← h1, ← h2, ← h3, List.append_assoc, List.append_assoc]
    let u : Fin (2 ^ n) := ⟨bitVal wu, by rw [← hwu_len]; exact bitVal_lt wu⟩
    let i : Fin (2 ^ (2 * n)) := ⟨bitVal wi, by rw [← hwi_len]; exact bitVal_lt wi⟩
    let j : Fin (2 ^ (2 * n)) := ⟨bitVal wj, by rw [← hwj_len]; exact bitVal_lt wj⟩
    let v : Fin (2 ^ n) := ⟨bitVal wv, by rw [← hwv_len]; exact bitVal_lt wv⟩
    have hweq : w = encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1 := by
      rw [hw_split, encBits_bitVal n wu hwu_len, encBits_bitVal (2 * n) wi hwi_len,
        encBits_bitVal (2 * n) wj hwj_len, encBits_bitVal n wv hwv_len]
    rw [hweq, heval_word u v i j] at hacc_eq
    split_ifs at hacc_eq with hr
    exact ⟨u, v, i, j, hweq, hr⟩
  · rintro ⟨u, v, i, j, rfl, hr⟩
    rw [heval_word u v i j]; simp [hr, ghBinDFA]
/-- Biclique lower bound `2^(3n) ≤ nsc(ghBinDFA) * α(G)`. -/
theorem ghBinDFA_nsc_ge {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj] :
    2 ^ (3 * n) ≤ nsc (ghBinDFA hn G).accepts * G.indepNum := by
  classical
  have hex : ∃ k X Y, IsDepBicliqueCover (ghBinDFA hn G).accepts k X Y := by
    let e := Fintype.equivFin (Option (GHBinDFAState n))
    let S : Set ℕ := { k | ∃ X Y, IsDepBicliqueCover (ghBinDFA hn G).accepts k X Y }
    have hne : S.Nonempty := by
      refine ⟨Fintype.card _,
        fun r a => ∃ u, Quot.mk (leftEquiv (ghBinDFA hn G).accepts) u = a ∧
          e.symm r ∈ (ghBinDFA hn G).toFinNFA.evalFrom (ghBinDFA hn G).toFinNFA.start u,
        fun r b => ∃ v, Quot.mk (rightEquiv (ghBinDFA hn G).accepts) v = b ∧
          ((ghBinDFA hn G).toFinNFA.evalFrom {e.symm r} v ∩ (ghBinDFA hn G).toFinNFA.accept).Nonempty,
        ?_, ?_⟩
      · rintro r a b ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
        rw [depEdge_mk, ← (ghBinDFA hn G).toFinNFA_accepts, finNFA_mem_accepts_append_iff]; exact ⟨e.symm r, hu, hv⟩
      · intro a b hab
        refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v huv => ?_)) hab
        rw [depEdge_mk, ← (ghBinDFA hn G).toFinNFA_accepts, finNFA_mem_accepts_append_iff] at huv
        obtain ⟨s, hs, hv⟩ := huv; exact ⟨e s, ⟨u, rfl, by simpa using hs⟩, ⟨v, rfl, by simpa using hv⟩⟩
    obtain ⟨X, Y, hc⟩ := Nat.sInf_mem hne; exact ⟨_, X, Y, hc⟩
  have hdim := gh_bipartite_biclique_lower_bound G (2 ^ (2 * n)) (ghBinDFA hn G).accepts
    (fun u i => encBits n u.1 ++ encBits (2 * n) i.1)
    (fun v j => encBits (2 * n) j.1 ++ encBits n v.1)
    (fun u i v j => by
      rw [ghBinDFA_accepts_iff]; simp only [ghBinLang, List.append_assoc]; constructor
      · rintro ⟨u', v', i', j', hweq, hr⟩
        have hsp := ghBin_split_unique (by simpa [List.append_assoc] using hweq)
        rcases hsp with ⟨rfl, rfl, rfl, rfl⟩; exact hr
      · intro hr; exact ⟨u, v, i, j, rfl, hr⟩)
    hex
  rw [Fintype.card_fin, ← pow_add, show n + 2 * n = 3 * n by omega] at hdim
  have hchain := (fs_le_efs_le_depGraphDim_le_nsc ⟨_, inferInstance, inferInstance,
    (ghBinDFA hn G).toFinNFA, (ghBinDFA hn G).toFinNFA_accepts⟩).2.2
  exact le_trans hdim (Nat.mul_le_mul_right _ hchain)
/-- State space of the compact YES-case binary NFA `ghBinYesNFA` for `ghBinLang G`. -/
inductive GHBinYesNFAState (n χ : ℕ) : Type
  | diagU (c : Fin χ) (k : Fin n) (val : Fin (2 ^ k.1))
  | diagI (c : Fin χ) (k : Fin (2 * n)) (val : Fin (2 ^ k.1))
  | diagJ (c : Fin χ) (i : Fin (2 ^ (2 * n))) (k : Fin (2 * n))
  | diagV (c : Fin χ) (k : Fin n) (val : Fin (2 ^ k.1))
  | neU (k : Fin n) (val : Fin (2 ^ k.1))
  | neSkip (u : Fin (2 ^ n)) (pos : Fin (4 * n))
  | neV (u : Fin (2 ^ n)) (k : Fin n) (val : Fin (2 ^ k.1))
  | acc
  deriving DecidableEq
private def ghBinYesNFAStateEquiv (n χ : ℕ) : GHBinYesNFAState n χ ≃ (Fin χ × Σ k : Fin n, Fin (2 ^ k.1)) ⊕
      (Fin χ × Σ k : Fin (2 * n), Fin (2 ^ k.1)) ⊕
      (Fin χ × Fin (2 ^ (2 * n)) × Fin (2 * n)) ⊕
      (Fin χ × Σ k : Fin n, Fin (2 ^ k.1)) ⊕
      (Σ k : Fin n, Fin (2 ^ k.1)) ⊕
      (Fin (2 ^ n) × Fin (4 * n)) ⊕
      (Fin (2 ^ n) × Σ k : Fin n, Fin (2 ^ k.1)) ⊕ Unit where
  toFun
    | .diagU c k v => .inl (c, ⟨k, v⟩)
    | .diagI c k v => .inr (.inl (c, ⟨k, v⟩))
    | .diagJ c i k => .inr (.inr (.inl (c, i, k)))
    | .diagV c k v => .inr (.inr (.inr (.inl (c, ⟨k, v⟩))))
    | .neU k v => .inr (.inr (.inr (.inr (.inl ⟨k, v⟩))))
    | .neSkip u p => .inr (.inr (.inr (.inr (.inr (.inl (u, p))))))
    | .neV u k v => .inr (.inr (.inr (.inr (.inr (.inr (.inl (u, ⟨k, v⟩)))))))
    | .acc => .inr (.inr (.inr (.inr (.inr (.inr (.inr PUnit.unit))))))
  invFun
    | .inl (c, ⟨k, v⟩) => .diagU c k v
    | .inr (.inl (c, ⟨k, v⟩)) => .diagI c k v
    | .inr (.inr (.inl (c, i, k))) => .diagJ c i k
    | .inr (.inr (.inr (.inl (c, ⟨k, v⟩)))) => .diagV c k v
    | .inr (.inr (.inr (.inr (.inl ⟨k, v⟩)))) => .neU k v
    | .inr (.inr (.inr (.inr (.inr (.inl (u, p)))))) => .neSkip u p
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (u, ⟨k, v⟩))))))) => .neV u k v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => .acc
  left_inv
    | .diagU _ _ _ => rfl | .diagI _ _ _ => rfl | .diagJ _ _ _ => rfl | .diagV _ _ _ => rfl
    | .neU _ _ => rfl | .neSkip _ _ => rfl | .neV _ _ _ => rfl | .acc => rfl
  right_inv
    | .inl (_, ⟨_, _⟩) => rfl | .inr (.inl (_, ⟨_, _⟩)) => rfl
    | .inr (.inr (.inl (_, _, _))) => rfl | .inr (.inr (.inr (.inl (_, ⟨_, _⟩)))) => rfl
    | .inr (.inr (.inr (.inr (.inl ⟨_, _⟩)))) => rfl
    | .inr (.inr (.inr (.inr (.inr (.inl (_, _)))))) => rfl
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (_, ⟨_, _⟩))))))) => rfl
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => rfl
private noncomputable instance ghBinYesNFAState_fintype (n χ : ℕ) : Fintype (GHBinYesNFAState n χ) :=
  Fintype.ofEquiv _ (ghBinYesNFAStateEquiv n χ).symm
private def ghBinYesStep? {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj]
    (col : Fin (2 ^ n) → Fin χ) (q : GHBinYesNFAState n χ) (b : Bool) : Option (GHBinYesNFAState n χ) :=
  let extVal (k val : ℕ) (bit : Bool) : ℕ := val + (if bit then 2 ^ k else 0)
  have hext_lt : ∀ k val (h : val < 2 ^ k) (bit : Bool), extVal k val bit < 2 ^ (k + 1) :=
    fun k val h bit => by dsimp only [extVal]; rw [Nat.pow_succ]; cases bit <;> simp <;> omega
  match q with
  | .diagU c k val =>
      let nv := extVal k.1 val.1 b
      if hk : k.1 + 1 < n then some (.diagU c ⟨k.1 + 1, hk⟩ ⟨nv, hext_lt k.1 val.1 val.isLt b⟩)
      else
        let u : Fin (2 ^ n) :=
          ⟨nv, by have hlt := hext_lt k.1 val.1 val.isLt b; rwa [show k.1 + 1 = n by have := k.isLt; omega] at hlt⟩
        if col u = c then some (.diagI c ⟨0, by omega⟩ ⟨0, Nat.one_le_two_pow⟩) else none
  | .diagI c k val =>
      let nv := extVal k.1 val.1 b
      if hk : k.1 + 1 < 2 * n then some (.diagI c ⟨k.1 + 1, hk⟩ ⟨nv, hext_lt k.1 val.1 val.isLt b⟩)
      else some (.diagJ c ⟨nv, by
        have hlt := hext_lt k.1 val.1 val.isLt b; rwa [show k.1 + 1 = 2 * n by have := k.isLt; omega] at hlt⟩
        ⟨0, by omega⟩)
  | .diagJ c i k =>
      if b = i.1.testBit k.1 then
        if hk : k.1 + 1 < 2 * n then some (.diagJ c i ⟨k.1 + 1, hk⟩)
        else some (.diagV c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)
      else none
  | .diagV c k val =>
      let nv := extVal k.1 val.1 b
      if hk : k.1 + 1 < n then some (.diagV c ⟨k.1 + 1, hk⟩ ⟨nv, hext_lt k.1 val.1 val.isLt b⟩)
      else
        let v : Fin (2 ^ n) :=
          ⟨nv, by have hlt := hext_lt k.1 val.1 val.isLt b; rwa [show k.1 + 1 = n by have := k.isLt; omega] at hlt⟩
        if col v = c then some .acc else none
  | .neU k val =>
      let nv := extVal k.1 val.1 b
      if hk : k.1 + 1 < n then some (.neU ⟨k.1 + 1, hk⟩ ⟨nv, hext_lt k.1 val.1 val.isLt b⟩)
      else
        let u : Fin (2 ^ n) :=
          ⟨nv, by have hlt := hext_lt k.1 val.1 val.isLt b; rwa [show k.1 + 1 = n by have := k.isLt; omega] at hlt⟩
        some (.neSkip u ⟨0, by omega⟩)
  | .neSkip u pos =>
      if hp : pos.1 + 1 < 4 * n then some (.neSkip u ⟨pos.1 + 1, hp⟩)
      else some (.neV u ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)
  | .neV u k val =>
      let nv := extVal k.1 val.1 b
      if hk : k.1 + 1 < n then some (.neV u ⟨k.1 + 1, hk⟩ ⟨nv, hext_lt k.1 val.1 val.isLt b⟩)
      else
        let v : Fin (2 ^ n) :=
          ⟨nv, by have hlt := hext_lt k.1 val.1 val.isLt b; rwa [show k.1 + 1 = n by have := k.isLt; omega] at hlt⟩
        if u ≠ v ∧ ¬ G.Adj u v then some .acc else none
  | .acc => none
/-- Compact binary YES-case NFA for `ghBinLang G` given a `χ`-coloring (`≤ 10 * n * (χ + 1) * 2^(2n)` states). -/
def ghBinYesNFA {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj]
    (col : Fin (2 ^ n) → Fin χ) : FinNFA Bool (GHBinYesNFAState n χ) where
  start := (Finset.univ.image fun c : Fin χ => .diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩) ∪
    {.neU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩}
  accept := {.acc}
  step q b := (ghBinYesStep? hn G col q b).toFinset
/-- YES-case binary NFA state bound `≤ 10 * n * (χ + 1) * 2^(2n)`. -/
theorem ghBinYesNFA_card_le {n χ : ℕ} (hn : 1 ≤ n) :
    Fintype.card (GHBinYesNFAState n χ) ≤ 10 * n * (χ + 1) * 2 ^ (2 * n) := by
  classical
  have hsum : ∀ m : ℕ, ∑ k : Fin m, 2 ^ k.1 < 2 ^ m := fun m => by
    induction m with | zero => simp | succ m ih => rw [Fin.sum_univ_castSucc]; simp [Nat.pow_succ]; omega
  rw [Fintype.card_congr (ghBinYesNFAStateEquiv n χ)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  have h1 : (∑ k : Fin n, 2 ^ k.1) ≤ 2 ^ n := Nat.le_of_lt (hsum n)
  have h2 : (∑ k : Fin (2 * n), 2 ^ k.1) ≤ 2 ^ (2 * n) := Nat.le_of_lt (hsum (2 * n))
  have h1_le : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsq : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, show n + n = 2 * n by omega]
  have hpos : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
  have hc1 : χ * ∑ k : Fin n, 2 ^ k.1 ≤ χ * 2 ^ (2 * n) := Nat.mul_le_mul_left _ (le_trans h1 h1_le)
  have hc2 : χ * ∑ k : Fin (2 * n), 2 ^ k.1 ≤ χ * 2 ^ (2 * n) := Nat.mul_le_mul_left _ h2
  have hc3 : 2 ^ n * ∑ k : Fin n, 2 ^ k.1 ≤ 2 ^ (2 * n) := by rw [← hsq]; exact Nat.mul_le_mul_left _ h1
  have hn1 : 2 ^ (2 * n) ≤ n * 2 ^ (2 * n) := by simpa [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (2 * n)) hn
  have hcn : χ * 2 ^ (2 * n) ≤ n * χ * 2 ^ (2 * n) := by
    have := Nat.mul_le_mul_right (2 ^ (2 * n)) (Nat.mul_le_mul_left χ hn)
    simpa [Nat.mul_assoc, Nat.mul_comm χ n] using this
  nlinarith
private theorem toFinset_evalFrom_eq {α σ : Type} [Fintype σ] [DecidableEq σ]
    (f : σ → α → Option σ) (N : FinNFA α σ) (hf : ∀ q a, N.step q a = (f q a).toFinset) :
    ∀ (w : List α) (q q' : σ), q' ∈ N.evalFrom {q} w ↔
      ({ start := some q, accept := fun _ => false,
          step := fun o a => o.bind (fun s => f s a) } : FinDFA α (Option σ)).evalFrom (some q) w = some q'
  | [], q, q' => by
      simp only [FinNFA.evalFrom, finDFA_evalFrom_nil, Finset.mem_singleton, Option.some.injEq]
      exact eq_comm
  | a :: v, q, q' => by
      rw [FinNFA.evalFrom, FinNFA.stepSet, Finset.singleton_biUnion, hf q a, finDFA_evalFrom_cons]
      cases hfa : f q a with
      | none =>
          simp only [Option.toFinset_none]
          have h0 : ∀ (u : List α), N.evalFrom ∅ u = ∅ := fun u => by
            induction u with | nil => rfl | cons x xs ih => simpa [FinNFA.evalFrom, FinNFA.stepSet] using ih
          have hnone : ∀ (u : List α) (q₀ : Option σ),
              ({ start := q₀, accept := fun _ => false,
                  step := fun o b => o.bind (fun s => f s b) } : FinDFA α (Option σ)).evalFrom none u = none :=
            fun u q₀ => by
              induction u with | nil => rfl | cons x xs ih => rw [finDFA_evalFrom_cons]; exact ih
          change q' ∈ N.evalFrom ∅ v ↔
            ({ start := some q, accept := fun _ => false,
                step := fun o b => o.bind (fun s => f s b) } : FinDFA α (Option σ)).evalFrom (f q a) v = some q'
          rw [hfa, h0, hnone]
          simp
      | some s =>
          have hs_eq : (some q).bind (fun t => f t a) = some s := by simp [hfa]
          change q' ∈ N.evalFrom {s} v ↔
            ({ start := some q, accept := fun _ => false,
                step := fun o b => o.bind (fun t => f t b) } : FinDFA α (Option σ)).evalFrom
              ((some q).bind (fun t => f t a)) v = some q'
          rw [hs_eq]; exact toFinset_evalFrom_eq f N hf v s q'
private def ghBinYesPhaseLen (n : ℕ) {χ : ℕ} : Option (GHBinYesNFAState n χ) → ℕ
  | some (.diagU _ k _) => 6 * n - k.1
  | some (.diagI _ k _) => 5 * n - k.1
  | some (.diagJ _ _ k) => 3 * n - k.1
  | some (.diagV _ k _) => n - k.1
  | some (.neU k _) => 6 * n - k.1
  | some (.neSkip _ p) => 5 * n - p.1
  | some (.neV _ k _) => n - k.1
  | some .acc => 0
  | none => 0
private def ghBinYesDFA {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj]
    (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) : FinDFA Bool (Option (GHBinYesNFAState n χ)) where
  start := some st₀
  accept q := decide (q = some .acc)
  step o b := o.bind (fun s => ghBinYesStep? hn G col s b)
private theorem ghBinYesDFA_evalFrom_none {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) :
    ∀ (w : Word), (ghBinYesDFA hn G col st₀).evalFrom none w ≠ some .acc
  | [] => by simp [finDFA_evalFrom_nil]
  | _ :: w => by rw [finDFA_evalFrom_cons]; exact ghBinYesDFA_evalFrom_none hn G col st₀ w
private theorem ghBinYesDFA_acc_len {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) :
    ∀ (w : Word) (st : Option (GHBinYesNFAState n χ)),
      (ghBinYesDFA hn G col st₀).evalFrom st w = some .acc → w.length = ghBinYesPhaseLen n st
  | [], some .acc, _ => rfl
  | [], some (.diagU _ _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.diagI _ _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.diagJ _ _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.diagV _ _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.neU _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.neSkip _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], some (.neV _ _ _), h => by simp [finDFA_evalFrom_nil] at h
  | [], none, h => by simp [finDFA_evalFrom_nil] at h
  | b :: w, none, h => absurd h (ghBinYesDFA_evalFrom_none hn G col st₀ (b :: w))
  | b :: w, some .acc, h => by
      have hs : (ghBinYesDFA hn G col st₀).step (some .acc) b = none := rfl
      rw [finDFA_evalFrom_cons, hs] at h; exact absurd h (ghBinYesDFA_evalFrom_none hn G col st₀ w)
  | b :: w, some (.diagU c k val), h => by
      have hs : (ghBinYesDFA hn G col st₀).step (some (.diagU c k val)) b =
          ghBinYesStep? hn G col (.diagU c k val) b := rfl
      rw [finDFA_evalFrom_cons, hs] at h; dsimp only [ghBinYesStep?] at h
      by_cases hk : k.1 + 1 < n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have h' := evalFrom_ite_some_none (ghBinYesDFA hn G col st₀) _ _ .acc w
          (fun xs heq => absurd heq (ghBinYesDFA_evalFrom_none hn G col st₀ xs)) h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h'
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
  | b :: w, some (.diagI c k val), h => by
      have hs : (ghBinYesDFA hn G col st₀).step (some (.diagI c k val)) b =
          ghBinYesStep? hn G col (.diagI c k val) b := rfl
      rw [finDFA_evalFrom_cons, hs] at h; dsimp only [ghBinYesStep?] at h
      by_cases hk : k.1 + 1 < 2 * n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
  | b :: w, some (.diagJ c i k), h => by
      have hs : (ghBinYesDFA hn G col st₀).step (some (.diagJ c i k)) b =
          ghBinYesStep? hn G col (.diagJ c i k) b := rfl
      rw [finDFA_evalFrom_cons, hs] at h; dsimp only [ghBinYesStep?] at h
      by_cases hb : b = i.1.testBit k.1
      · simp only [hb, ↓reduceIte] at h
        by_cases hk : k.1 + 1 < 2 * n
        · simp only [hk, ↓reduceDIte] at h
          have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
          simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
        · simp only [hk, ↓reduceDIte] at h
          have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
          simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hb, ↓reduceIte] at h
        exact absurd h (ghBinYesDFA_evalFrom_none hn G col st₀ w)
  | b :: w, some (.diagV c k val), h => by
      have hs : (ghBinYesDFA hn G col st₀).step (some (.diagV c k val)) b =
          ghBinYesStep? hn G col (.diagV c k val) b := rfl
      rw [finDFA_evalFrom_cons, hs] at h; dsimp only [ghBinYesStep?] at h
      by_cases hk : k.1 + 1 < n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have h' := evalFrom_ite_some_none (ghBinYesDFA hn G col st₀) _ _ .acc w
          (fun xs heq => absurd heq (ghBinYesDFA_evalFrom_none hn G col st₀ xs)) h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h'
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
  | b :: w, some (.neU k val), h => by
      have hs : (ghBinYesDFA hn G col st₀).step (some (.neU k val)) b =
          ghBinYesStep? hn G col (.neU k val) b := rfl
      rw [finDFA_evalFrom_cons, hs] at h; dsimp only [ghBinYesStep?] at h
      by_cases hk : k.1 + 1 < n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
  | b :: w, some (.neSkip u p), h => by
      have hs : (ghBinYesDFA hn G col st₀).step (some (.neSkip u p)) b =
          ghBinYesStep? hn G col (.neSkip u p) b := rfl
      rw [finDFA_evalFrom_cons, hs] at h; dsimp only [ghBinYesStep?] at h
      by_cases hp : p.1 + 1 < 4 * n
      · simp only [hp, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := p.isLt; omega
      · simp only [hp, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := p.isLt; omega
  | b :: w, some (.neV u k val), h => by
      have hs : (ghBinYesDFA hn G col st₀).step (some (.neV u k val)) b =
          ghBinYesStep? hn G col (.neV u k val) b := rfl
      rw [finDFA_evalFrom_cons, hs] at h; dsimp only [ghBinYesStep?] at h
      by_cases hk : k.1 + 1 < n
      · simp only [hk, ↓reduceDIte] at h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
      · simp only [hk, ↓reduceDIte] at h
        have h' := evalFrom_ite_some_none (ghBinYesDFA hn G col st₀) _ .acc .acc w
          (fun xs heq => absurd heq (ghBinYesDFA_evalFrom_none hn G col st₀ xs)) h
        have ih := ghBinYesDFA_acc_len hn G col st₀ w _ h'
        simp only [ghBinYesPhaseLen, List.length_cons] at ih ⊢; have := k.isLt; omega
private theorem ghBinYesDFA_eval_diagU {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) (c : Fin χ) :
    ∀ (m : ℕ) (hm : m < n) (val : ℕ) (hval : val < 2 ^ m) (v : Word) (hv : m + v.length = n),
      (ghBinYesDFA hn G col st₀).evalFrom (some (.diagU c ⟨m, hm⟩ ⟨val, hval⟩)) v =
        (let u : Fin (2 ^ n) := ⟨val + 2 ^ m * bitVal v, by
          have hlt := bitVal_lt v; have hp : 2 ^ m * 2 ^ v.length = 2 ^ n := by rw [← pow_add, hv]
          nlinarith [Nat.one_le_two_pow (n := m)]⟩
         if col u = c then some (.diagI c ⟨0, by omega⟩ ⟨0, Nat.one_le_two_pow⟩) else none)
  | m, hm, val, hval, [], hv => by simp at hv; omega
  | m, hm, val, hval, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hlt_b : val + (if b then 2 ^ m else 0) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; cases b <;> simp <;> omega
      by_cases hm' : m + 1 < n
      · have hs : (ghBinYesDFA hn G col st₀).step (some (.diagU c ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.diagU c ⟨m + 1, hm'⟩ ⟨val + (if b then 2 ^ m else 0), hlt_b⟩) := by
          dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hm']
        rw [hs, ghBinYesDFA_eval_diagU hn G col st₀ c (m + 1) hm' _ hlt_b xs (by simp at hv; omega)]
        have heq : val + (if b then 2 ^ m else 0) + 2 ^ (m + 1) * bitVal xs =
            val + 2 ^ m * bitVal (b :: xs) := by
          simp only [bitVal, List.foldr_cons, Nat.pow_succ']; cases b <;> simp <;> ring
        have hfin : (⟨val + (if b then 2 ^ m else 0) + 2 ^ (m + 1) * bitVal xs, by
            have hlt := bitVal_lt xs; have hxs_len : m + 1 + xs.length = n := by simp at hv; omega
            have hp : 2 ^ (m + 1) * 2 ^ xs.length = 2 ^ n := by rw [← pow_add, hxs_len]
            have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
            cases b <;> simp <;> nlinarith⟩ : Fin (2 ^ n)) = ⟨val + 2 ^ m * bitVal (b :: xs), by
            have hlt := bitVal_lt (b :: xs); have hp : 2 ^ m * 2 ^ (b :: xs).length = 2 ^ n := by rw [← pow_add, hv]
            nlinarith⟩ := Fin.ext heq
        simp only [hfin]
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega); subst hnil
        dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp only [hm', ↓reduceDIte, finDFA_evalFrom_nil]
        have heq : val + (if b then 2 ^ m else 0) = val + 2 ^ m * bitVal [b] := by
          simp only [bitVal, List.foldr_cons, List.foldr_nil]; cases b <;> simp
        have hfin : (⟨val + (if b then 2 ^ m else 0), by
            have : m + 1 = n := by omega
            rwa [← this]⟩ : Fin (2 ^ n)) = ⟨val + 2 ^ m * bitVal [b], by
            have hlt := bitVal_lt [b]; have hp : 2 ^ m * 2 ^ ([b] : Word).length = 2 ^ n := by rw [← pow_add, hv]
            nlinarith⟩ := Fin.ext heq
        simp only [hfin]
private theorem ghBinYesDFA_eval_diagI {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) (c : Fin χ) :
    ∀ (m : ℕ) (hm : m < 2 * n) (val : ℕ) (hval : val < 2 ^ m) (v : Word) (hv : m + v.length = 2 * n),
      (ghBinYesDFA hn G col st₀).evalFrom (some (.diagI c ⟨m, hm⟩ ⟨val, hval⟩)) v =
        some (.diagJ c ⟨val + 2 ^ m * bitVal v, by
          have hlt := bitVal_lt v; have hp : 2 ^ m * 2 ^ v.length = 2 ^ (2 * n) := by rw [← pow_add, hv]
          nlinarith [Nat.one_le_two_pow (n := m)]⟩
          ⟨0, by omega⟩)
  | m, hm, val, hval, [], hv => by simp at hv; omega
  | m, hm, val, hval, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hlt_b : val + (if b then 2 ^ m else 0) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; cases b <;> simp <;> omega
      by_cases hm' : m + 1 < 2 * n
      · have hs : (ghBinYesDFA hn G col st₀).step (some (.diagI c ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.diagI c ⟨m + 1, hm'⟩ ⟨val + (if b then 2 ^ m else 0), hlt_b⟩) := by
          dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hm']
        rw [hs, ghBinYesDFA_eval_diagI hn G col st₀ c (m + 1) hm' _ hlt_b xs (by simp at hv; omega)]
        congr 2; ext; simp only [bitVal, List.foldr_cons, Nat.pow_succ']; cases b <;> simp <;> ring
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega); subst hnil
        dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp only [hm', ↓reduceDIte, finDFA_evalFrom_nil]
        congr 2; ext; simp only [bitVal, List.foldr_cons, List.foldr_nil]; cases b <;> simp
private theorem ghBinYesDFA_eval_diagJ {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ)
    (c : Fin χ) (i : Fin (2 ^ (2 * n))) :
    ∀ (m : ℕ) (hm : m < 2 * n) (v : Word), m + v.length = 2 * n →
      (ghBinYesDFA hn G col st₀).evalFrom (some (.diagJ c i ⟨m, hm⟩)) v =
        (if v = List.ofFn fun idx : Fin v.length => i.1.testBit (m + idx.1) then
          some (.diagV c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩) else none)
  | m, hm, [], hv => by simp at hv; omega
  | m, hm, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hcon : (b = i.1.testBit m ∧ xs = List.ofFn fun idx : Fin xs.length => i.1.testBit (m + 1 + idx.1)) ↔
          (b :: xs = List.ofFn fun idx : Fin (b :: xs).length => i.1.testBit (m + idx.1)) := by
        rw [List.ofFn_succ]; simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, List.cons.injEq]
        have heq_f : (fun idx : Fin xs.length => i.1.testBit (m + (idx.1 + 1))) =
            (fun idx : Fin xs.length => i.1.testBit (m + 1 + idx.1)) := by
          funext idx; rw [show m + (idx.1 + 1) = m + 1 + idx.1 by omega]
        rw [heq_f]
      by_cases hb : b = i.1.testBit m
      · by_cases hm' : m + 1 < 2 * n
        · have hs : (ghBinYesDFA hn G col st₀).step (some (.diagJ c i ⟨m, hm⟩)) b =
              some (.diagJ c i ⟨m + 1, hm'⟩) := by
            dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hb, hm']
          rw [hs, ghBinYesDFA_eval_diagJ hn G col st₀ c i (m + 1) hm' xs (by simp at hv; omega)]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hcon.mp ⟨hb, h1⟩) h2
          · exact absurd (hcon.mpr h2).2 h1
          · rfl
        · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega); subst hnil
          have h_if_t : [b] = List.ofFn fun idx : Fin ([b] : Word).length => i.1.testBit (m + idx.1) := by
            refine List.ext_getElem (by simp) fun idx h1 _ => by
              have hidx : idx = 0 := (by simp at h1; omega); subst hidx; simp [hb]
          rw [ite_eq_left_iff.mpr (fun h => absurd h_if_t h)]; dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]
          simp only [hb, ↓reduceIte, hm', ↓reduceDIte, finDFA_evalFrom_nil]
      · have hs : (ghBinYesDFA hn G col st₀).step (some (.diagJ c i ⟨m, hm⟩)) b = none := by
          dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hb]
        have hnone : ∀ u : Word, (ghBinYesDFA hn G col st₀).evalFrom none u = none := fun u => by
          induction u with | nil => rfl | cons _ _ ih => exact ih
        have hneq : ¬ (b :: xs = List.ofFn fun idx : Fin (b :: xs).length => i.1.testBit (m + idx.1)) :=
          fun h => hb (hcon.mpr h).1
        rw [hs, hnone]; simp only [hneq, ↓reduceIte]
private theorem ghBinYesDFA_eval_diagV {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) (c : Fin χ) :
    ∀ (m : ℕ) (hm : m < n) (val : ℕ) (hval : val < 2 ^ m) (v : Word) (hv : m + v.length = n),
      (ghBinYesDFA hn G col st₀).evalFrom (some (.diagV c ⟨m, hm⟩ ⟨val, hval⟩)) v =
        (let v' : Fin (2 ^ n) := ⟨val + 2 ^ m * bitVal v, by
          have hlt := bitVal_lt v; have hp : 2 ^ m * 2 ^ v.length = 2 ^ n := by rw [← pow_add, hv]
          nlinarith [Nat.one_le_two_pow (n := m)]⟩
         if col v' = c then some .acc else none)
  | m, hm, val, hval, [], hv => by simp at hv; omega
  | m, hm, val, hval, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hlt_b : val + (if b then 2 ^ m else 0) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; cases b <;> simp <;> omega
      by_cases hm' : m + 1 < n
      · have hs : (ghBinYesDFA hn G col st₀).step (some (.diagV c ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.diagV c ⟨m + 1, hm'⟩ ⟨val + (if b then 2 ^ m else 0), hlt_b⟩) := by
          dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hm']
        rw [hs, ghBinYesDFA_eval_diagV hn G col st₀ c (m + 1) hm' _ hlt_b xs (by simp at hv; omega)]
        have heq : val + (if b then 2 ^ m else 0) + 2 ^ (m + 1) * bitVal xs =
            val + 2 ^ m * bitVal (b :: xs) := by
          simp only [bitVal, List.foldr_cons, Nat.pow_succ']; cases b <;> simp <;> ring
        have hfin : (⟨val + (if b then 2 ^ m else 0) + 2 ^ (m + 1) * bitVal xs, by
            have hlt := bitVal_lt xs; have hxs_len : m + 1 + xs.length = n := by simp at hv; omega
            have hp : 2 ^ (m + 1) * 2 ^ xs.length = 2 ^ n := by rw [← pow_add, hxs_len]
            have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
            cases b <;> simp <;> nlinarith⟩ : Fin (2 ^ n)) = ⟨val + 2 ^ m * bitVal (b :: xs), by
            have hlt := bitVal_lt (b :: xs); have hp : 2 ^ m * 2 ^ (b :: xs).length = 2 ^ n := by rw [← pow_add, hv]
            nlinarith⟩ := Fin.ext heq
        simp only [hfin]
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega); subst hnil
        dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp only [hm', ↓reduceDIte, finDFA_evalFrom_nil]
        have heq : val + (if b then 2 ^ m else 0) = val + 2 ^ m * bitVal [b] := by
          simp only [bitVal, List.foldr_cons, List.foldr_nil]; cases b <;> simp
        have hfin : (⟨val + (if b then 2 ^ m else 0), by
            have : m + 1 = n := by omega
            rwa [← this]⟩ : Fin (2 ^ n)) = ⟨val + 2 ^ m * bitVal [b], by
            have hlt := bitVal_lt [b]; have hp : 2 ^ m * 2 ^ ([b] : Word).length = 2 ^ n := by rw [← pow_add, hv]
            nlinarith⟩ := Fin.ext heq
        simp only [hfin]
private theorem ghBinYesDFA_eval_neU {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) :
    ∀ (m : ℕ) (hm : m < n) (val : ℕ) (hval : val < 2 ^ m) (v : Word) (hv : m + v.length = n),
      (ghBinYesDFA hn G col st₀).evalFrom (some (.neU ⟨m, hm⟩ ⟨val, hval⟩)) v =
        some (.neSkip ⟨val + 2 ^ m * bitVal v, by
          have hlt := bitVal_lt v; have hp : 2 ^ m * 2 ^ v.length = 2 ^ n := by rw [← pow_add, hv]
          nlinarith [Nat.one_le_two_pow (n := m)]⟩
          ⟨0, by omega⟩)
  | m, hm, val, hval, [], hv => by simp at hv; omega
  | m, hm, val, hval, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hlt_b : val + (if b then 2 ^ m else 0) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; cases b <;> simp <;> omega
      by_cases hm' : m + 1 < n
      · have hs : (ghBinYesDFA hn G col st₀).step (some (.neU ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.neU ⟨m + 1, hm'⟩ ⟨val + (if b then 2 ^ m else 0), hlt_b⟩) := by
          dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hm']
        rw [hs, ghBinYesDFA_eval_neU hn G col st₀ (m + 1) hm' _ hlt_b xs (by simp at hv; omega)]
        congr 2; ext; simp only [bitVal, List.foldr_cons, Nat.pow_succ']; cases b <;> simp <;> ring
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega); subst hnil
        dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp only [hm', ↓reduceDIte, finDFA_evalFrom_nil]
        congr 2; ext; simp only [bitVal, List.foldr_cons, List.foldr_nil]; cases b <;> simp
private theorem ghBinYesDFA_eval_neSkip {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) (u : Fin (2 ^ n)) :
    ∀ (m : ℕ) (hm : m < 4 * n) (v : Word) (_hv : m + v.length = 4 * n),
      (ghBinYesDFA hn G col st₀).evalFrom (some (.neSkip u ⟨m, hm⟩)) v =
        some (.neV u ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)
  | m, hm, [], hv => by simp at hv; omega
  | m, hm, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      by_cases hm' : m + 1 < 4 * n
      · have hs : (ghBinYesDFA hn G col st₀).step (some (.neSkip u ⟨m, hm⟩)) b =
            some (.neSkip u ⟨m + 1, hm'⟩) := by
          dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hm']
        rw [hs, ghBinYesDFA_eval_neSkip hn G col st₀ u (m + 1) hm' xs (by simp at hv; omega)]
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega); subst hnil
        dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hm', finDFA_evalFrom_nil]
private theorem ghBinYesDFA_eval_neV {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (st₀ : GHBinYesNFAState n χ) (u : Fin (2 ^ n)) :
    ∀ (m : ℕ) (hm : m < n) (val : ℕ) (hval : val < 2 ^ m) (v : Word) (hv : m + v.length = n),
      (ghBinYesDFA hn G col st₀).evalFrom (some (.neV u ⟨m, hm⟩ ⟨val, hval⟩)) v =
        (let v' : Fin (2 ^ n) := ⟨val + 2 ^ m * bitVal v, by
          have hlt := bitVal_lt v; have hp : 2 ^ m * 2 ^ v.length = 2 ^ n := by rw [← pow_add, hv]
          nlinarith [Nat.one_le_two_pow (n := m)]⟩
         if u ≠ v' ∧ ¬ G.Adj u v' then some .acc else none)
  | m, hm, val, hval, [], hv => by simp at hv; omega
  | m, hm, val, hval, b :: xs, hv => by
      rw [finDFA_evalFrom_cons]
      have hlt_b : val + (if b then 2 ^ m else 0) < 2 ^ (m + 1) := by rw [Nat.pow_succ]; cases b <;> simp <;> omega
      by_cases hm' : m + 1 < n
      · have hs : (ghBinYesDFA hn G col st₀).step (some (.neV u ⟨m, hm⟩ ⟨val, hval⟩)) b =
            some (.neV u ⟨m + 1, hm'⟩ ⟨val + (if b then 2 ^ m else 0), hlt_b⟩) := by
          dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp [hm']
        rw [hs, ghBinYesDFA_eval_neV hn G col st₀ u (m + 1) hm' _ hlt_b xs (by simp at hv; omega)]
        have heq : val + (if b then 2 ^ m else 0) + 2 ^ (m + 1) * bitVal xs =
            val + 2 ^ m * bitVal (b :: xs) := by
          simp only [bitVal, List.foldr_cons, Nat.pow_succ']; cases b <;> simp <;> ring
        have hfin : (⟨val + (if b then 2 ^ m else 0) + 2 ^ (m + 1) * bitVal xs, by
            have hlt := bitVal_lt xs; have hxs_len : m + 1 + xs.length = n := by simp at hv; omega
            have hp : 2 ^ (m + 1) * 2 ^ xs.length = 2 ^ n := by rw [← pow_add, hxs_len]
            have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
            cases b <;> simp <;> nlinarith⟩ : Fin (2 ^ n)) = ⟨val + 2 ^ m * bitVal (b :: xs), by
            have hlt := bitVal_lt (b :: xs); have hp : 2 ^ m * 2 ^ (b :: xs).length = 2 ^ n := by rw [← pow_add, hv]
            nlinarith⟩ := Fin.ext heq
        simp only [hfin]
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hv; omega); subst hnil
        dsimp only [ghBinYesDFA, ghBinYesStep?, Option.bind]; simp only [hm', ↓reduceDIte, finDFA_evalFrom_nil]
        have heq : val + (if b then 2 ^ m else 0) = val + 2 ^ m * bitVal [b] := by
          simp only [bitVal, List.foldr_cons, List.foldr_nil]; cases b <;> simp
        have hfin : (⟨val + (if b then 2 ^ m else 0), by
            have : m + 1 = n := by omega
            rwa [← this]⟩ : Fin (2 ^ n)) = ⟨val + 2 ^ m * bitVal [b], by
            have hlt := bitVal_lt [b]; have hp : 2 ^ m * 2 ^ ([b] : Word).length = 2 ^ n := by rw [← pow_add, hv]
            nlinarith⟩ := Fin.ext heq
        simp only [hfin]
/-- Exact language equivalence `(ghBinYesNFA hn G col).accepts = (ghBinDFA hn G).accepts`. -/
theorem ghBinYesNFA_accepts {n χ : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (col : Fin (2 ^ n) → Fin χ) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    (ghBinYesNFA hn G col).accepts = (ghBinDFA hn G).accepts := by
  classical
  ext w; rw [ghBinDFA_accepts_iff]
  have hdiag_word : ∀ (c : Fin χ) (u v : Fin (2 ^ n)) (i j : Fin (2 ^ (2 * n))),
      (ghBinYesDFA hn G col (.diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)).eval
        (encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1) =
        (if col u = c ∧ i = j ∧ col v = c then some .acc else none) := fun c u v i j => by
    change (ghBinYesDFA hn G col _).evalFrom (some (.diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩))
      (encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1) = _
    rw [List.append_assoc, List.append_assoc, finDFA_evalFrom_append,
      ghBinYesDFA_eval_diagU hn G col _ c 0 hn 0 Nat.one_le_two_pow (encBits n u.1) (by simp [encBits_length])]
    have hu_eq : (⟨0 + 2 ^ 0 * bitVal (encBits n u.1), by
        have hlt := bitVal_lt (encBits n u.1)
        have hp : 2 ^ 0 * 2 ^ (encBits n u.1).length = 2 ^ n := by simp [encBits_length]
        nlinarith⟩ : Fin (2 ^ n)) = u := Fin.ext (by simp [bitVal_encBits n u.1 u.isLt])
    rw [hu_eq]
    by_cases hcu : col u = c
    · simp only [hcu, ↓reduceIte]
      rw [finDFA_evalFrom_append,
        ghBinYesDFA_eval_diagI hn G col _ c 0 (by omega) 0 Nat.one_le_two_pow
          (encBits (2 * n) i.1) (by simp [encBits_length])]
      have hi_eq : (⟨0 + 2 ^ 0 * bitVal (encBits (2 * n) i.1), by
          have hlt := bitVal_lt (encBits (2 * n) i.1)
          have hp : 2 ^ 0 * 2 ^ (encBits (2 * n) i.1).length = 2 ^ (2 * n) := by simp [encBits_length]
          nlinarith⟩ : Fin (2 ^ (2 * n))) = i :=
        Fin.ext (by simp [bitVal_encBits (2 * n) i.1 i.isLt])
      rw [hi_eq, finDFA_evalFrom_append,
        ghBinYesDFA_eval_diagJ hn G col _ c i 0 (by omega) (encBits (2 * n) j.1) (by simp [encBits_length])]
      have hj_iff : (encBits (2 * n) j.1 =
          List.ofFn fun idx : Fin (encBits (2 * n) j.1).length => i.1.testBit (0 + idx.1)) ↔ i = j := by
        have hof : (List.ofFn fun idx : Fin (encBits (2 * n) j.1).length => i.1.testBit (0 + idx.1)) =
            encBits (2 * n) i.1 := by
          dsimp only [encBits]; simp only [Nat.zero_add]; exact List.ext_getElem (by simp) fun idx h1 h2 => by simp
        rw [hof]; exact ⟨fun h => Fin.ext (encBits_inj i.isLt j.isLt h.symm), fun h => by subst h; rfl⟩
      by_cases hij : i = j
      · have hj' : encBits (2 * n) j.1 =
            List.ofFn fun idx : Fin (encBits (2 * n) j.1).length => i.1.testBit (0 + idx.1) := hj_iff.mpr hij
        have hif_pos : (if encBits (2 * n) j.1 =
              List.ofFn fun idx : Fin (encBits (2 * n) j.1).length => i.1.testBit (0 + idx.1) then
              some (.diagV c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩ : GHBinYesNFAState n χ) else none) =
            some (.diagV c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩) :=
          ite_eq_left_iff.mpr (fun hc => absurd hj' hc)
        rw [hif_pos, ghBinYesDFA_eval_diagV hn G col _ c 0 hn 0 Nat.one_le_two_pow (encBits n v.1)
          (by simp [encBits_length])]
        have hv_eq : (⟨0 + 2 ^ 0 * bitVal (encBits n v.1), by
            have hlt := bitVal_lt (encBits n v.1)
            have hp : 2 ^ 0 * 2 ^ (encBits n v.1).length = 2 ^ n := by simp [encBits_length]
            nlinarith⟩ : Fin (2 ^ n)) = v :=
          Fin.ext (by simp [bitVal_encBits n v.1 v.isLt])
        simp only [hv_eq, hij, true_and]
      · have hne_j : ¬ (encBits (2 * n) j.1 =
            List.ofFn fun idx : Fin (encBits (2 * n) j.1).length => i.1.testBit (0 + idx.1)) :=
          mt hj_iff.mp hij
        have hnone_v : ∀ (xs : Word),
            (ghBinYesDFA hn G col (.diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)).evalFrom none xs = none :=
          fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact ih
        have hif_neg : (if encBits (2 * n) j.1 =
              List.ofFn fun idx : Fin (encBits (2 * n) j.1).length => i.1.testBit (0 + idx.1) then
              some (.diagV c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩ : GHBinYesNFAState n χ) else none) = none :=
          ite_eq_right_iff.mpr (fun hbad => absurd hbad hne_j)
        rw [hif_neg, hnone_v]; simp only [hij, and_false, false_and, ↓reduceIte]
    · have hnone_u : ∀ (xs : Word),
          (ghBinYesDFA hn G col (.diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)).evalFrom none xs = none :=
        fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact ih
      simp only [hcu, false_and, ↓reduceIte, hnone_u]
  have hne_word : ∀ (u v : Fin (2 ^ n)) (i j : Fin (2 ^ (2 * n))),
      (ghBinYesDFA hn G col (.neU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)).eval
        (encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1) =
        (if u ≠ v ∧ ¬ G.Adj u v then some .acc else none) := fun u v i j => by
    change (ghBinYesDFA hn G col _).evalFrom (some (.neU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩))
      (encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1) = _
    have hlen_ij : (encBits (2 * n) i.1 ++ encBits (2 * n) j.1).length = 4 * n := by simp [encBits_length]; omega
    have hsp_ne : encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1 =
        encBits n u.1 ++ (encBits (2 * n) i.1 ++ encBits (2 * n) j.1) ++ encBits n v.1 := by
      simp only [List.append_assoc]
    rw [hsp_ne, List.append_assoc (encBits n u.1), finDFA_evalFrom_append,
      ghBinYesDFA_eval_neU hn G col _ 0 hn 0 Nat.one_le_two_pow (encBits n u.1) (by simp [encBits_length])]
    have hu_eq : (⟨0 + 2 ^ 0 * bitVal (encBits n u.1), by
        have hlt := bitVal_lt (encBits n u.1)
        have hp : 2 ^ 0 * 2 ^ (encBits n u.1).length = 2 ^ n := by simp [encBits_length]
        nlinarith⟩ : Fin (2 ^ n)) = u := Fin.ext (by simp [bitVal_encBits n u.1 u.isLt])
    rw [hu_eq, finDFA_evalFrom_append, ghBinYesDFA_eval_neSkip hn G col _ u 0 (by omega) _ (by simpa using hlen_ij),
      ghBinYesDFA_eval_neV hn G col _ u 0 hn 0 Nat.one_le_two_pow (encBits n v.1) (by simp [encBits_length])]
    have hv_eq : (⟨0 + 2 ^ 0 * bitVal (encBits n v.1), by
        have hlt := bitVal_lt (encBits n v.1)
        have hp : 2 ^ 0 * 2 ^ (encBits n v.1).length = 2 ^ n := by simp [encBits_length]
        nlinarith⟩ : Fin (2 ^ n)) = v := Fin.ext (by simp [bitVal_encBits n v.1 v.isLt])
    dsimp only; rw [hv_eq]
  constructor
  · intro hw
    rw [FinNFA.mem_accepts_iff] at hw; obtain ⟨s₀, hs₀, qf, hqf, hreach⟩ := hw
    simp only [ghBinYesNFA, Finset.mem_singleton] at hqf; subst hqf
    rw [toFinset_evalFrom_eq (ghBinYesStep? hn G col) _ (fun _ _ => rfl)] at hreach
    have hlen : w.length = 6 * n := by
      have hL := ghBinYesDFA_acc_len hn G col s₀ w (some s₀) hreach
      simp only [ghBinYesNFA, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hs₀
      rcases hs₀ with ⟨c, rfl⟩ | rfl <;> simpa [ghBinYesPhaseLen] using hL
    let wu := w.take n; let w1 := w.drop n; let wi := w1.take (2 * n); let w2 := w1.drop (2 * n)
    let wj := w2.take (2 * n); let wv := w2.drop (2 * n); have hwu_len : wu.length = n := by simp [wu, hlen]; omega
    have hwi_len : wi.length = 2 * n := by simp [wi, w1, hlen]; omega
    have hwj_len : wj.length = 2 * n := by simp [wj, w2, w1, hlen]; omega
    have hwv_len : wv.length = n := by simp [wv, w2, w1, hlen]; omega
    have hw_split : w = wu ++ wi ++ wj ++ wv := by
      have h1 : wu ++ w1 = w := List.take_append_drop n w
      have h2 : wi ++ w2 = w1 := List.take_append_drop (2 * n) w1
      have h3 : wj ++ wv = w2 := List.take_append_drop (2 * n) w2
      rw [← h1, ← h2, ← h3, List.append_assoc, List.append_assoc]
    let u : Fin (2 ^ n) := ⟨bitVal wu, by rw [← hwu_len]; exact bitVal_lt wu⟩
    let i : Fin (2 ^ (2 * n)) := ⟨bitVal wi, by rw [← hwi_len]; exact bitVal_lt wi⟩
    let j : Fin (2 ^ (2 * n)) := ⟨bitVal wj, by rw [← hwj_len]; exact bitVal_lt wj⟩
    let v : Fin (2 ^ n) := ⟨bitVal wv, by rw [← hwv_len]; exact bitVal_lt wv⟩
    have hweq : w = encBits n u.1 ++ encBits (2 * n) i.1 ++ encBits (2 * n) j.1 ++ encBits n v.1 := by
      rw [hw_split, encBits_bitVal n wu hwu_len, encBits_bitVal (2 * n) wi hwi_len,
        encBits_bitVal (2 * n) wj hwj_len, encBits_bitVal n wv hwv_len]
    rw [hweq] at hreach
    simp only [ghBinYesNFA, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hs₀
    rcases hs₀ with ⟨c, rfl⟩ | rfl
    · have hres := hdiag_word c u v i j
      rw [finDFA_eval_eq] at hres; change (ghBinYesDFA hn G col (.diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)).evalFrom
        (some (.diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)) _ = _ at hres
      change (ghBinYesDFA hn G col (.diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)).evalFrom
        (some (.diagU c ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)) _ = _ at hreach
      rw [hreach] at hres; split_ifs at hres with hc; refine ⟨u, v, i, j, hweq, ?_⟩
      by_cases huv : u = v
      · exact Or.inl ⟨huv, hc.2.1⟩
      · exact Or.inr ⟨huv, fun hadj => hcol u v hadj (hc.1.trans hc.2.2.symm)⟩
    · have hres := hne_word u v i j
      rw [finDFA_eval_eq] at hres; change (ghBinYesDFA hn G col (.neU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)).evalFrom
        (some (.neU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)) _ = _ at hres
      change (ghBinYesDFA hn G col (.neU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)).evalFrom
        (some (.neU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩)) _ = _ at hreach
      rw [hreach] at hres; split_ifs at hres with hne; exact ⟨u, v, i, j, hweq, Or.inr hne⟩
  · rintro ⟨u, v, i, j, rfl, ⟨rfl, rfl⟩ | ⟨hne, hnadj⟩⟩
    · rw [FinNFA.mem_accepts_iff]
      refine ⟨.diagU (col u) ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩, ?_, .acc, Finset.mem_singleton_self _, ?_⟩
      · simp [ghBinYesNFA]
      · rw [toFinset_evalFrom_eq (ghBinYesStep? hn G col) _ (fun _ _ => rfl)]
        exact (hdiag_word (col u) u u i i).trans (by simp)
    · rw [FinNFA.mem_accepts_iff]
      refine ⟨.neU ⟨0, hn⟩ ⟨0, Nat.one_le_two_pow⟩, by simp [ghBinYesNFA], .acc, Finset.mem_singleton_self _, ?_⟩
      rw [toFinset_evalFrom_eq (ghBinYesStep? hn G col) _ (fun _ _ => rfl)]
      exact (hne_word u v i j).trans (by simp [hne, hnadj])
private theorem gh07_gap_of_params {ε γ : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 3) (hγ_eq : γ = ε / 4)
    (u K_mult n k : ℕ) (hu : 1 ≤ u) (hK : 180 * n ^ 2 ≤ 2 ^ (10 * K_mult))
    (hn1 : 1 ≤ n) (hγn_ge_K : (K_mult : ℝ) ≤ γ * (n : ℝ)) (hk_ge : u + 4 ≤ k) (hk1 : 1 ≤ k)
    (hkγ : (k : ℝ) ≤ γ * (n : ℝ)) (hkn : k ≤ n) (h4_le_γu : (4 : ℝ) ≤ γ * (u : ℝ))
    (hB_le_γn : ((u + 4 : ℕ) : ℝ) ≤ γ * (n : ℝ)) :
    ∃ (n' : ℕ) (hn' : 1 ≤ n') (H_yes H_no : SimpleGraph (Fin (2 ^ n'))),
      let _ : DecidableRel H_yes.Adj := Classical.decRel _; let _ : DecidableRel H_no.Adj := Classical.decRel _
      let N_gen := Fintype.card (Option (Unit ⊕ (Fin (2 ^ n') × Fin (2 ^ (2 * n'))) ⊕ Unit))
      let N_bin := Fintype.card (Option (GHBinDFAState n'))
      ((N_gen : ℝ) ^ ((1 : ℝ) / 3 - ε) * (nsc (ghGenDFA H_yes (2 ^ (2 * n'))).accepts : ℝ) ≤
        (nsc (ghGenDFA H_no (2 ^ (2 * n'))).accepts : ℝ)) ∧
      ((N_bin : ℝ) ^ ((1 : ℝ) / 3 - ε) * (nsc (ghBinDFA hn' H_yes).accepts : ℝ) ≤
        (nsc (ghBinDFA hn' H_no).accepts : ℝ)) ∧
      ((N_bin : ℝ) ^ ((1 : ℝ) / 5 - ε) * (nsc (ghBinDFA hn' H_yes).accepts : ℝ) ≤
        (nsc (ghBinDFA hn' H_no).accepts : ℝ)) := by
  classical
  have hγ0 : 0 < γ := (by rw [hγ_eq]; positivity); have hγhalf : γ < 1 / 2 := by rw [hγ_eq]; linarith
  let D : ℕ := (2 * n) / u + 1; let M : ℕ := 2 ^ k * n
  have hD_lt_3n : D < 3 * n := by
    have h1 : (2 * n) / u ≤ 2 * n := Nat.div_le_self (2 * n) u
    omega
  have h2u_le : 2 ^ u * 3 < 2 ^ k := by
    have hpow : 2 ^ (u + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (u + 2) = 2 ^ u * 4 := (by rw [pow_add]; norm_num); have hpos : 0 < 2 ^ u := Nat.pow_pos (by decide)
    omega
  have hDu_lt_M : D * 2 ^ u < M := by
    dsimp only [M]
    calc D * 2 ^ u < (3 * n) * 2 ^ u := Nat.mul_lt_mul_of_pos_right hD_lt_3n (Nat.pow_pos (by decide))
      _ = (2 ^ u * 3) * n := by ring
      _ < 2 ^ k * n := Nat.mul_lt_mul_of_pos_right h2u_le (by omega)
  have hM2 : 2 ≤ M := by
    have h1 : 2 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk1)
    dsimp only [M]; nlinarith
  let s : ℚ := (1 : ℚ) / (M : ℚ); have hs0 : 0 < s := one_div_pos.mpr (by exact_mod_cast (by omega : 0 < M))
  have hs1 : s < 1 := by
    dsimp only [s]; have h1 : (1 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 1 < M)
    rwa [div_lt_one (by linarith)]
  have hsM : 1 ≤ s * (M : ℚ) := by
    dsimp only [s]; have hne : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    field_simp; exact le_rfl
  have hDs : (D : ℚ) * s < (1 : ℚ) / (2 : ℚ) ^ u := by
    dsimp only [s]; have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
    have h2u_posQ : (0 : ℚ) < (2 : ℚ) ^ u := (by positivity); rw [mul_one_div, div_lt_div_iff₀ hMposQ h2u_posQ, one_mul]
    have hq : ((D * 2 ^ u : ℕ) : ℚ) < (M : ℚ) := by exact_mod_cast hDu_lt_M
    simpa [Nat.cast_mul, Nat.cast_pow] using hq
  have hfD : ((1 * D : ℕ) : ℝ) ≤ γ * (n : ℝ) := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hdiv_le : (((2 * n) / u : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (u : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.mul_div_le (2 * n) u)
    have hterm1 : (((2 * n) / u : ℕ) : ℝ) ≤ (γ / 2) * (n : ℝ) := by
      calc (((2 * n) / u : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (u : ℝ) := hdiv_le
        _ = (2 / (u : ℝ)) * (n : ℝ) := by ring
        _ ≤ (γ / 2) * (n : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
              rw [div_le_iff₀ hu_pos]; linarith
    have hterm2 : (1 : ℝ) ≤ (γ / 2) * (n : ℝ) := by
      have : (2 : ℝ) ≤ ((u + 4 : ℕ) : ℝ) := (by exact_mod_cast (by omega : 2 ≤ u + 4)); linarith
    have hD_cast : ((1 * D : ℕ) : ℝ) = (((2 * n) / u : ℕ) : ℝ) + 1 := (by dsimp only [D]; push_cast; ring); linarith
  let Iyes := concreteChromaticGapYes M 2 (by omega) (by decide) s hs0 hs1
  let Ino := concreteChromaticGapNo M 2 hM2 (by decide) s hs0 hs1 hsM
  obtain ⟨Γyes, _, hY, _⟩ := zuck07_chromatic_number_gap_amplification Iyes
    hkn hu (by show 2 ≤ 2 ^ 1; decide) le_rfl hDs hfD hkγ
  obtain ⟨Γno, hdisp_no, _⟩ := zuck07_chromatic_number_gap_amplification Ino
    hkn hu (by show 2 ≤ 2 ^ 1; decide) le_rfl hDs hfD hkγ
  have hisY : Iyes.IsYes := concreteChromaticGapYes_isYes M 2 (by omega) (by decide) s hs0 hs1
  have hisN : Ino.IsNo := concreteChromaticGapNo_isNo M 2 hM2 (by decide) s hs0 hs1 hsM
  let Hy := zuckermanColoringGraph Iyes.graph Γyes; let Hn := zuckermanColoringGraph Ino.graph Γno
  have hχY : (chromaticNum Hy : ℝ) ≤ (2 : ℝ) ^ (γ * (n : ℝ)) := by
    have h := hY hisY
    rwa [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ) γ] at h
  have hαN : Hn.indepNum ≤ 2 ^ k := by
    have hMpos : (0 : ℚ) < (Ino.M : ℚ) := by exact_mod_cast Ino.hM
    have hD_nonneg : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    have halpha : (D : ℚ) * (Ino.graph.indepNum : ℚ) <
        (1 - (1 - (1 : ℚ) / (2 : ℚ) ^ u)) * (Ino.M : ℚ) := by
      have h1 : (D : ℚ) * (Ino.graph.indepNum : ℚ) ≤ (D : ℚ) * (Ino.soundness * (Ino.M : ℚ)) :=
        mul_le_mul_of_nonneg_left hisN hD_nonneg
      have h2 : (D : ℚ) * Ino.soundness * (Ino.M : ℚ) < ((1 : ℚ) / (2 : ℚ) ^ u) * (Ino.M : ℚ) :=
        mul_lt_mul_of_pos_right hDs hMpos
      have h3 : (1 - (1 - (1 : ℚ) / (2 : ℚ) ^ u)) * (Ino.M : ℚ) =
          ((1 : ℚ) / (2 : ℚ) ^ u) * (Ino.M : ℚ) := by ring
      linarith
    exact Nat.le_of_lt (zuckermanColoringGraph_sound Ino.graph Γno hdisp_no halpha).1
  have hαN_R : (Hn.indepNum : ℝ) ≤ (2 : ℝ) ^ (γ * (n : ℝ)) := by
    have h1 : (Hn.indepNum : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hαN
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h1
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hkγ)
  have hαN_pos : (0 : ℝ) < (Hn.indepNum : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => by
      have hle := card_le_indepNum_mul_chromaticNum Hn; rw [h0, Nat.zero_mul, Fintype.card_fin] at hle
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  have h2_3n : (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ)) = ((2 ^ (3 * n) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have hgen_yes_R : (nsc (ghGenDFA Hy (2 ^ (2 * n))).accepts : ℝ) ≤
      (4 : ℝ) * (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ)) := by
    obtain ⟨col, hcol⟩ := chromaticNum_spec Hy
    have hcard_yes : nsc (ghGenDFA Hy (2 ^ (2 * n))).accepts ≤
        1 + chromaticNum Hy * 2 ^ (2 * n) + 2 ^ n + 1 := by
      have hle := nsc_le_of_finNFA (ghGenYesNFA Hy (2 ^ (2 * n)) (chromaticNum Hy) col)
        (ghGenYesNFA_accepts Hy (2 ^ (2 * n)) (chromaticNum Hy) col hcol)
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin] at hle; omega
    have hχ1 : (1 : ℝ) ≤ (chromaticNum Hy : ℝ) := by exact_mod_cast one_le_chromaticNum Hy
    have h2n_le : (2 ^ n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    have h1_le : (1 : ℝ) ≤ (chromaticNum Hy : ℝ) * (2 : ℝ) ^ (2 * n) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 * n))
      nlinarith
    have hsum : (nsc (ghGenDFA Hy (2 ^ (2 * n))).accepts : ℝ) ≤ 4 * (chromaticNum Hy : ℝ) * (2 : ℝ) ^ (2 * n) := by
      have hcast : (nsc (ghGenDFA Hy (2 ^ (2 * n))).accepts : ℝ) ≤
          1 + (chromaticNum Hy : ℝ) * (2 : ℝ) ^ (2 * n) + (2 : ℝ) ^ n + 1 := by exact_mod_cast hcard_yes
      nlinarith
    have hr : (chromaticNum Hy : ℝ) * (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ)) := by
      rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring]
      calc (chromaticNum Hy : ℝ) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ))
          ≤ (2 : ℝ) ^ (γ * (n : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hχY (by positivity)
        _ = (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    nlinarith
  have hbin_yes_R : (nsc (ghBinDFA hn1 Hy).accepts : ℝ) ≤
      (20 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ)) := by
    obtain ⟨col, hcol⟩ := chromaticNum_spec Hy
    have hle := le_trans (nsc_le_of_finNFA (ghBinYesNFA hn1 Hy col) (ghBinYesNFA_accepts hn1 Hy col hcol))
      (ghBinYesNFA_card_le hn1)
    have hχ1 : (1 : ℝ) ≤ (chromaticNum Hy : ℝ) := by exact_mod_cast one_le_chromaticNum Hy
    have hleR : (nsc (ghBinDFA hn1 Hy).accepts : ℝ) ≤
        (10 : ℝ) * (n : ℝ) * ((chromaticNum Hy : ℝ) + 1) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := by
      have hcast : (nsc (ghBinDFA hn1 Hy).accepts : ℝ) ≤
          (10 : ℝ) * (n : ℝ) * ((chromaticNum Hy : ℝ) + 1) * ((2 ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast hle
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        show ((2 * n : ℕ) : ℝ) = (2 : ℝ) * (n : ℝ) by push_cast; ring] at hcast
    have h1 : (10 : ℝ) * (n : ℝ) * ((chromaticNum Hy : ℝ) + 1) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) ≤
        (20 : ℝ) * (n : ℝ) * (chromaticNum Hy : ℝ) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := by positivity
      have hsub : 0 ≤ (chromaticNum Hy : ℝ) - 1 := sub_nonneg.mpr hχ1; nlinarith
    have h2 : (20 : ℝ) * (n : ℝ) * (chromaticNum Hy : ℝ) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) ≤
        (20 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (γ * (n : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχY (by positivity)) (by positivity)
    calc (nsc (ghBinDFA hn1 Hy).accepts : ℝ)
        ≤ (10 : ℝ) * (n : ℝ) * ((chromaticNum Hy : ℝ) + 1) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := hleR
      _ ≤ (20 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (γ * (n : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := le_trans h1 h2
      _ = (20 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
  have hgen_no_R : (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) ≤ (nsc (ghGenDFA Hn (2 ^ (2 * n))).accepts : ℝ) := by
    have hLB := ghGenDFA_nsc_ge Hn (2 ^ (2 * n)); simp only [Fintype.card_fin] at hLB
    have hLB' : (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ)) ≤
        (nsc (ghGenDFA Hn (2 ^ (2 * n))).accepts : ℝ) * (Hn.indepNum : ℝ) := by
      have hc : ((2 ^ n * 2 ^ (2 * n) : ℕ) : ℝ) ≤
          (nsc (ghGenDFA Hn (2 ^ (2 * n))).accepts : ℝ) * (Hn.indepNum : ℝ) := by
        exact_mod_cast hLB
      rwa [← pow_add, show n + 2 * n = 3 * n by omega, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) (3 * n), show ((3 * n : ℕ) : ℝ) = (3 : ℝ) * (n : ℝ) by push_cast; ring] at hc
    have hmul : (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) * (Hn.indepNum : ℝ) ≤
        (nsc (ghGenDFA Hn (2 ^ (2 * n))).accepts : ℝ) * (Hn.indepNum : ℝ) := by
      calc (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) * (Hn.indepNum : ℝ)
          ≤ (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) * (2 : ℝ) ^ (γ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hαN_R (by positivity)
        _ = (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (nsc (ghGenDFA Hn (2 ^ (2 * n))).accepts : ℝ) * (Hn.indepNum : ℝ) := hLB'
    exact le_of_mul_le_mul_right hmul hαN_pos
  have hbin_no_R : (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) ≤ (nsc (ghBinDFA hn1 Hn).accepts : ℝ) := by
    have hLB := ghBinDFA_nsc_ge hn1 Hn
    have hLB' : (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ)) ≤ (nsc (ghBinDFA hn1 Hn).accepts : ℝ) * (Hn.indepNum : ℝ) := by
      have hc : ((2 ^ (3 * n) : ℕ) : ℝ) ≤ (nsc (ghBinDFA hn1 Hn).accepts : ℝ) * (Hn.indepNum : ℝ) := by
        exact_mod_cast hLB
      rwa [← h2_3n] at hc
    have hmul : (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) * (Hn.indepNum : ℝ) ≤
        (nsc (ghBinDFA hn1 Hn).accepts : ℝ) * (Hn.indepNum : ℝ) := by
      calc (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) * (Hn.indepNum : ℝ)
          ≤ (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) * (2 : ℝ) ^ (γ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hαN_R (by positivity)
        _ = (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (nsc (ghBinDFA hn1 Hn).accepts : ℝ) * (Hn.indepNum : ℝ) := hLB'
    exact le_of_mul_le_mul_right hmul hαN_pos
  have hexp_10 : (180 : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (10 * γ * (n : ℝ)) := by
    have hr1 : ((180 * n ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (10 * K_mult) : ℕ) : ℝ) := by exact_mod_cast hK
    have hr2 : (180 : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((10 * K_mult : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) (10 * K_mult)] at hr1
      exact hr1
    refine le_trans hr2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hmulK : ((10 * K_mult : ℕ) : ℝ) = (10 : ℝ) * (K_mult : ℝ) := by push_cast; ring
    rw [hmulK]; linarith only [hγn_ge_K]
  have hbin_gap_13 : (Fintype.card (Option (GHBinDFAState n)) : ℝ) ^ ((1 : ℝ) / 3 - ε) *
        (nsc (ghBinDFA hn1 Hy).accepts : ℝ) ≤ (nsc (ghBinDFA hn1 Hn).accepts : ℝ) := by
    have hN_bin_le : (Fintype.card (Option (GHBinDFAState n)) : ℝ) ≤
        (9 : ℝ) * (n : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ)) := by
      have hc := ghBinDFA_card_le hn1 Hy; have h8 : 8 ≤ 2 ^ (3 * n) := le_trans (by decide : 8 ≤ 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ 3 * n))
      have h2_le : 2 ≤ n * 2 ^ (3 * n) := le_trans (by decide : 2 ≤ 1 * 8) (Nat.mul_le_mul hn1 h8)
      have hle9 : Fintype.card (Option (GHBinDFAState n)) ≤ 9 * n * 2 ^ (3 * n) := by
        calc Fintype.card (Option (GHBinDFAState n))
            ≤ 8 * n * 2 ^ (3 * n) + 2 := hc
          _ ≤ 8 * n * 2 ^ (3 * n) + n * 2 ^ (3 * n) := Nat.add_le_add_left h2_le _
          _ = 9 * n * 2 ^ (3 * n) := by ring
      have hcast : ((Fintype.card (Option (GHBinDFAState n)) : ℕ) : ℝ) ≤
          ((9 * n * 2 ^ (3 * n) : ℕ) : ℝ) := by exact_mod_cast hle9
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← h2_3n] at hcast; exact hcast
    have hhexp : 0 ≤ (1 : ℝ) / 3 - ε := by linarith only [hε_lt]
    have hpow_le : (Fintype.card (Option (GHBinDFAState n)) : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤
        ((9 : ℝ) * (n : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ))) ^ ((1 : ℝ) / 3 - ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hN_bin_le hhexp
    have hrhs_le : ((9 : ℝ) * (n : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ))) ^ ((1 : ℝ) / 3 - ε) ≤
        (9 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (((1 : ℝ) - 3 * ε) * (n : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have h9n1 : (1 : ℝ) ≤ (9 : ℝ) * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith only [this]
      have h9p : ((9 : ℝ) * (n : ℝ)) ^ ((1 : ℝ) / 3 - ε) ≤ ((9 : ℝ) * (n : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h9n1 (by linarith only [hε0])
      have h9p' : ((9 : ℝ) * (n : ℝ)) ^ ((1 : ℝ) / 3 - ε) ≤ (9 : ℝ) * (n : ℝ) := by simpa using h9p
      rw [← Real.rpow_mul (by norm_num),
        show (3 : ℝ) * (n : ℝ) * ((1 : ℝ) / 3 - ε) = ((1 : ℝ) - 3 * ε) * (n : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right h9p' (by positivity)
    calc (Fintype.card (Option (GHBinDFAState n)) : ℝ) ^ ((1 : ℝ) / 3 - ε) *
          (nsc (ghBinDFA hn1 Hy).accepts : ℝ)
        ≤ ((9 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (((1 : ℝ) - 3 * ε) * (n : ℝ))) *
            ((20 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ))) :=
          mul_le_mul (le_trans hpow_le hrhs_le) hbin_yes_R (Nat.cast_nonneg _) (by positivity)
      _ = ((180 : ℝ) * (n : ℝ) ^ 2) * (2 : ℝ) ^ (((3 : ℝ) - 3 * ε + γ) * (n : ℝ)) := by
          have hr1 : ((9 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (((1 : ℝ) - 3 * ε) * (n : ℝ))) *
              ((20 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ))) =
              ((180 : ℝ) * (n : ℝ) ^ 2) *
                ((2 : ℝ) ^ (((1 : ℝ) - 3 * ε) * (n : ℝ)) * (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ))) := by ring
          rw [hr1, ← Real.rpow_add (by norm_num)]; congr 2; ring
      _ ≤ (2 : ℝ) ^ (10 * γ * (n : ℝ)) * (2 : ℝ) ^ (((3 : ℝ) - 3 * ε + γ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_10 (by positivity)
      _ = (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hγ_eq]; ring
      _ ≤ (nsc (ghBinDFA hn1 Hn).accepts : ℝ) := hbin_no_R
  refine ⟨n, hn1, Hy, Hn, ?_, hbin_gap_13, ?_⟩
  · have hN_le : (Fintype.card (Option (Unit ⊕ (Fin (2 ^ n) × Fin (2 ^ (2 * n))) ⊕ Unit)) : ℝ) ≤
        (2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ)) := by
      have h8 : 8 ≤ 2 ^ (3 * n) := le_trans (by decide : 8 ≤ 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ 3 * n))
      have hnat : Fintype.card (Option (Unit ⊕ (Fin (2 ^ n) × Fin (2 ^ (2 * n))) ⊕ Unit)) ≤ 2 * 2 ^ (3 * n) := by
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
        have hpow : 2 ^ n * 2 ^ (2 * n) = 2 ^ (3 * n) := (by rw [← pow_add, show n + 2 * n = 3 * n by omega]); omega
      have hcast : ((Fintype.card (Option (Unit ⊕ (Fin (2 ^ n) × Fin (2 ^ (2 * n))) ⊕ Unit)) : ℕ) : ℝ) ≤
          ((2 * 2 ^ (3 * n) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, ← h2_3n] at hcast; exact hcast
    have hhexp : 0 ≤ (1 : ℝ) / 3 - ε := by linarith only [hε_lt]
    have hpow_le : (Fintype.card (Option (Unit ⊕ (Fin (2 ^ n) × Fin (2 ^ (2 * n))) ⊕ Unit)) : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤
        ((2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ))) ^ ((1 : ℝ) / 3 - ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le hhexp
    have hrhs_le : ((2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * (n : ℝ))) ^ ((1 : ℝ) / 3 - ε) ≤
        (2 : ℝ) * (2 : ℝ) ^ (((1 : ℝ) - 3 * ε) * (n : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
      have h2p : (2 : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε0])
      have h2p' : (2 : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ 2 := by simpa using h2p
      have heq : (3 : ℝ) * (n : ℝ) * ((1 : ℝ) / 3 - ε) = ((1 : ℝ) - 3 * ε) * (n : ℝ) := (by ring); rw [heq]
      exact mul_le_mul_of_nonneg_right h2p' (by positivity)
    have h8_le : (8 : ℝ) ≤ (2 : ℝ) ^ (10 * γ * (n : ℝ)) := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h180 : (8 : ℝ) ≤ (180 : ℝ) * (n : ℝ) ^ 2 := by
        have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1R
        linarith only [hnsq]
      exact le_trans h180 hexp_10
    calc (Fintype.card (Option (Unit ⊕ (Fin (2 ^ n) × Fin (2 ^ (2 * n))) ⊕ Unit)) : ℝ) ^ ((1 : ℝ) / 3 - ε) *
          (nsc (ghGenDFA Hy (2 ^ (2 * n))).accepts : ℝ)
        ≤ ((2 : ℝ) * (2 : ℝ) ^ (((1 : ℝ) - 3 * ε) * (n : ℝ))) *
            ((4 : ℝ) * (2 : ℝ) ^ (((2 : ℝ) + γ) * (n : ℝ))) :=
          mul_le_mul (le_trans hpow_le hrhs_le) hgen_yes_R (Nat.cast_nonneg _) (by positivity)
      _ = (8 : ℝ) * (2 : ℝ) ^ (((3 : ℝ) - 3 * ε + γ) * (n : ℝ)) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num)]; congr 1; ring; congr 1; ring
      _ ≤ (2 : ℝ) ^ (10 * γ * (n : ℝ)) * (2 : ℝ) ^ (((3 : ℝ) - 3 * ε + γ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h8_le (by positivity)
      _ = (2 : ℝ) ^ (((3 : ℝ) - γ) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hγ_eq]; ring
      _ ≤ (nsc (ghGenDFA Hn (2 ^ (2 * n))).accepts : ℝ) := hgen_no_R
  · have hN_ge1 : (1 : ℝ) ≤ (Fintype.card (Option (GHBinDFAState n)) : ℝ) := by
      have : 1 ≤ Fintype.card (Option (GHBinDFAState n)) := by simp
      exact_mod_cast this
    have hrp : (Fintype.card (Option (GHBinDFAState n)) : ℝ) ^ ((1 : ℝ) / 5 - ε) ≤
        (Fintype.card (Option (GHBinDFAState n)) : ℝ) ^ ((1 : ℝ) / 3 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right hrp (Nat.cast_nonneg _)) hbin_gap_13
/-- **Gruber & Holzer (`2007`) `n^{1/3 - ε}` & Binary `n^{1/5 - ε}` `DFA → min-NFA` Inapproximability
(`gh07_p_ne_np_polynomial_inapprox`):**
1. General biclique reduction (`B_t(G)`): for any finite graph `G` with chromatic number `χ = χ(G)`
   and independence number `α = α(G)`:
   - General-alphabet DFA `ghGenDFA G (|V|^2)` has `|V|^3 + 3` states, `nsc ≥ |V|^3 / α`, and
     `nsc ≤ 1 + χ * |V|^2 + |V| + 1`.
   - Binary DFA `ghBinDFA hn G` has `≤ 8 * n * |V|^3 + 2` states (`|V| = 2^n`), `nsc ≥ |V|^3 / α`,
     and `nsc ≤ 10 * n * (χ + 1) * |V|^2`.
2. Wired to Zuckerman's (`2007`) linear-degree disperser gap amplification
   (`zuck07_chromatic_number_gap_amplification`),
   for every `ε ∈ (0, 1 / 3)`, there exist YES/NO graphs `H_yes, H_no` on `V = Fin (2 ^ n)`
   whose `nsc` ratio achieves BOTH:
   - General-alphabet `N_gen ^ (1 / 3 - ε)`, and
   - Binary `N_bin ^ (1 / 3 - ε)` (hence in particular `N_bin ^ (1 / 5 - ε)`). -/
theorem gh07_p_ne_np_polynomial_inapprox {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 3) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V * (Fintype.card V ^ 2) ≤ nsc (ghGenDFA G (Fintype.card V ^ 2)).accepts * G.indepNum ∧
      nsc (ghGenDFA G (Fintype.card V ^ 2)).accepts ≤
        Fintype.card (Unit ⊕ (Fin (chromaticNum G) × Fin (Fintype.card V ^ 2)) ⊕ V ⊕ Unit)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      2 ^ (3 * n) ≤ nsc (ghBinDFA hn G).accepts * G.indepNum ∧
      nsc (ghBinDFA hn G).accepts ≤ 10 * n * (chromaticNum G + 1) * 2 ^ (2 * n)) ∧
    ∃ (n : ℕ) (hn : 1 ≤ n) (H_yes H_no : SimpleGraph (Fin (2 ^ n))),
      let _ : DecidableRel H_yes.Adj := Classical.decRel _; let _ : DecidableRel H_no.Adj := Classical.decRel _
      let N_gen := Fintype.card (Option (Unit ⊕ (Fin (2 ^ n) × Fin (2 ^ (2 * n))) ⊕ Unit))
      let N_bin := Fintype.card (Option (GHBinDFAState n))
      ((N_gen : ℝ) ^ ((1 : ℝ) / 3 - ε) * (nsc (ghGenDFA H_yes (2 ^ (2 * n))).accepts : ℝ) ≤
        (nsc (ghGenDFA H_no (2 ^ (2 * n))).accepts : ℝ)) ∧
      ((N_bin : ℝ) ^ ((1 : ℝ) / 3 - ε) * (nsc (ghBinDFA hn H_yes).accepts : ℝ) ≤
        (nsc (ghBinDFA hn H_no).accepts : ℝ)) ∧
      ((N_bin : ℝ) ^ ((1 : ℝ) / 5 - ε) * (nsc (ghBinDFA hn H_yes).accepts : ℝ) ≤
        (nsc (ghBinDFA hn H_no).accepts : ℝ)) := by
  classical
  refine ⟨fun {V} _ _ G _ => ?_, fun {n} hn G _ => ?_, ?_⟩
  · refine ⟨ghGenDFA_nsc_ge G _, ?_⟩
    obtain ⟨col, hcol⟩ := chromaticNum_spec G
    exact nsc_le_of_finNFA (ghGenYesNFA G (Fintype.card V ^ 2) (chromaticNum G) col)
      (ghGenYesNFA_accepts G _ _ col hcol)
  · refine ⟨ghBinDFA_nsc_ge hn G, ?_⟩
    obtain ⟨col, hcol⟩ := chromaticNum_spec G
    exact le_trans (nsc_le_of_finNFA (ghBinYesNFA hn G col) (ghBinYesNFA_accepts hn G col hcol))
      (ghBinYesNFA_card_le hn)
  · let γ : ℝ := ε / 4
    have hγ0 : 0 < γ := (by positivity); have hγhalf : γ < 1 / 2 := by dsimp only [γ]; linarith
    let u : ℕ := Nat.ceil ((4 : ℝ) / γ) + 1; have hu : 1 ≤ u := by omega
    have h4_le_γu : (4 : ℝ) ≤ γ * (u : ℝ) := by
      have h1 : (4 : ℝ) / γ ≤ (Nat.ceil ((4 : ℝ) / γ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((4 : ℝ) / γ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.le_succ _
      simpa [mul_comm] using (div_le_iff₀ hγ0).mp (le_trans h1 h2)
    let B : ℕ := u + 4; let m : ℕ := Nat.ceil ((1 : ℝ) / γ) + 1; have hm1 : 1 ≤ m := by omega
    have hγm : (1 : ℝ) ≤ γ * (m : ℝ) := by
      have h1 : (1 : ℝ) / γ ≤ (Nat.ceil ((1 : ℝ) / γ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((1 : ℝ) / γ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ _
      simpa [mul_comm] using (div_le_iff₀ hγ0).mp (le_trans h1 h2)
    let K_mult : ℕ := max (180 * m ^ 2 + 10) (B + 4); let n : ℕ := K_mult * m
    have hn1 : 1 ≤ n := Nat.mul_pos (by omega) hm1
    have hγn_ge_K : (K_mult : ℝ) ≤ γ * (n : ℝ) := by
      have hmul : (K_mult : ℝ) * 1 ≤ (K_mult : ℝ) * (γ * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hγm (Nat.cast_nonneg _)
      dsimp only [n]; push_cast; linarith
    have hB_le_γn : ((u + 4 : ℕ) : ℝ) ≤ γ * (n : ℝ) := by
      have : ((u + 4 : ℕ) : ℝ) ≤ (K_mult : ℝ) := (by exact_mod_cast (by omega : u + 4 ≤ K_mult)); linarith
    let k : ℕ := Nat.floor (γ * (n : ℝ)); have hk_ge : u + 4 ≤ k := Nat.le_floor hB_le_γn
    have hk1 : 1 ≤ k := (by omega); have hkγ : (k : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
    have hkn : k ≤ n := by
      have hlt : (k : ℝ) ≤ (n : ℝ) := by
        have : γ * (n : ℝ) ≤ 1 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
        linarith
      exact_mod_cast hlt
    have hnat_pow : 180 * n ^ 2 ≤ 2 ^ (10 * K_mult) := by
      have hk_gt : 180 * m ^ 2 < K_mult := by omega
      have hlt : K_mult < 2 ^ K_mult := Nat.lt_two_pow_self; have hK10 : 10 ≤ K_mult := by omega
      have h3 : K_mult ^ 3 ≤ (2 ^ K_mult) ^ 3 := Nat.pow_le_pow_left hlt.le 3
      have hpow_le : (2 ^ K_mult) ^ 3 ≤ 2 ^ (10 * K_mult) := by
        rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h180 : 180 * n ^ 2 = (180 * m ^ 2) * K_mult ^ 2 := by dsimp only [n]; ring
      have h180_le : (180 * m ^ 2) * K_mult ^ 2 ≤ K_mult * K_mult ^ 2 := Nat.mul_le_mul_right _ hk_gt.le
      have hK3 : K_mult * K_mult ^ 2 = K_mult ^ 3 := (by ring); omega
    exact gh07_gap_of_params hε0 hε_lt rfl u K_mult n k hu hnat_pow hn1 hγn_ge_K hk_ge hk1 hkγ hkn
      h4_le_γu hB_le_γn
end GruberHolzerNP
end PNP.NFAMinimizationInapproximabilityCore
