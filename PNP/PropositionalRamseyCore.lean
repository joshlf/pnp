/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Propositional Ramsey Formulas, Phase Transition, & Pure Finite Counting Bounds

This module formalizes propositional off-diagonal and diagonal Ramsey CNF formulas (`ramseyCNF`,
`diagRamseyCNF`), their exact clause-count and clause-width scaling across polynomial and
quasi-polynomial regimes, the **Erdős–Szekeres (1935)** combinatorial unsatisfiability upper bound,
the **Erdős (1947)** exponential satisfiability lower bound via pure finite `Finset` counting over
all `2 ^ (N * (N - 1) / 2)` undirected graphs, constructive off-diagonal Turán colorings, and the
computable exact Ramsey threshold `ramseyNumber` / `diagRamseyNumber`:

1. **Section 1 — Undirected Edge Variables & Triangular Bijection:**
   - Encodes undirected edges `{u, v}` (`0 ≤ u < v < N`) injectively and surjectively into
     `Fin (ramseyNumVars N)` where `ramseyNumVars N = N * (N - 1) / 2 = Nat.choose N 2`
     (`edgeVar`, `decodeEdgeVar`, `symEdgeVar`, `graphEdge`).
2. **Section 2 — Canonical `k`-Sublists & Propositional `ramseyCNF` / `diagRamseyCNF`:**
   - Enumerates strictly increasing `r`-element vertex subsets via `kSublists`, assembling
     `noCliqueClause`, `noIndepClause`, `ramseyCNF s t N`, and `diagRamseyCNF k N`.
3. **Section 3 — Exact Size, Clause Width, Scaling Regimes, & Semantic Equivalence:**
   - Proves `(ramseyCNF s t N).length = Nat.choose N s + Nat.choose N t`, exact clause width
     `Nat.choose s 2` and `Nat.choose t 2`, polynomial scaling `≤ N ^ s + N ^ t` for fixed `(s, t)`
     versus quasi-polynomial scaling `2 * 2 ^ (k ^ 2) ≤ (diagRamseyCNF k (4 ^ k)).length ≤
     2 * 2 ^ (2 * k ^ 2)` in the logarithmic diagonal regime, and exact graph-theoretic semantics.
4. **Section 4 — Erdős–Szekeres (1935) Combinatorial Unsatisfiability Upper Bound:**
   - Proves constructively without `Classical.choice` (`erdos_szekeres_ramsey_unsat`) that for all
     `s, t ≥ 2` and `N ≥ Nat.choose (s + t - 2) (s - 1)` (in particular `diagRamseyCNF k (4 ^ k)`),
     `ramseyCNF s t N` is unsatisfiable.
5. **Section 5 — Erdős (1947) Pure Finite-Counting Lower Bound, Turán Witness, & `ramseyNumber`:**
   - Proves a general choice-free `Finset` toggle-bijection union bound (`cnf_sat_of_uniform_width`)
     showing any duplicate-free uniform-width-`r` CNF with `< 2 ^ r` clauses is satisfiable,
     deducing `erdos_ramsey_sat_of_count_lt` (`2 * Nat.choose N k < 2 ^ (Nat.choose k 2)`),
     `erdos_ramsey_sat_below_exp` (`N ≤ 2 ^ ((k - 1) / 2)` for `k ≥ 3`, and `N ≤ 2 ^ (k / 2)` for
     `k ≥ 4`), constructive Turán satisfiability `turan_off_diagonal_ramsey_sat` at
     `N = (s - 1) * (t - 1)`, exact `R(3, 3) = 6`, and computable `ramseyNumber` / `diagRamseyNumber`.

## References

- Paul Erdős and George Szekeres, *A combinatorial problem in geometry*, Compositio Mathematica
  2:463–470, 1935.
- Paul Erdős, *Some remarks on the theory of graphs*, Bull. Amer. Math. Soc. 53:292–294, 1947.
- Balakrishnan Krishnamurthy, *Short proofs for tricky formulas*, Acta Informatica 22:253–275, 1985.
- Pavel Pudlák, *Ramsey's theorem in bounded arithmetic*, in Computer Science Logic (CSL '90),
  LNCS 533, pp. 308–317, Springer, 1991.
- Pavel Pudlák, *A lower bound on the size of resolution proofs of the Ramsey theorem*, Information
  Processing Letters 112(14–15):610–611, 2012.
  (Compare standalone combinatorics formalizations of finite Ramsey's theorem in Bhavik Mehta's
  `lean-ramsey` over Lean 3 / Mathlib, which formalize infinite and finite graph Ramsey numbers
  without propositional CNF encodings or proof complexity.)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PropositionalRamseyCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Undirected Edge Variables & Triangular Bijection -/

/-- Number of undirected edges `N * (N - 1) / 2` in the complete graph on `N` vertices. -/
def ramseyNumVars (N : Nat) : Nat :=
  N * (N - 1) / 2

/-- `ramseyNumVars 0 = 0`. -/
@[simp] theorem ramseyNumVars_zero : ramseyNumVars 0 = 0 := rfl

/-- `ramseyNumVars 1 = 0`. -/
@[simp] theorem ramseyNumVars_one : ramseyNumVars 1 = 0 := rfl

/-- Step recurrence `ramseyNumVars (N + 1) = ramseyNumVars N + N`. -/
theorem ramseyNumVars_succ (N : Nat) : ramseyNumVars (N + 1) = ramseyNumVars N + N := by
  cases N with
  | zero => rfl
  | succ m =>
      dsimp only [ramseyNumVars]
      simp only [Nat.add_sub_cancel]
      have heven : 2 ∣ (m + 1) * m := by
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · set q := m / 2
          have hm0 : m = 2 * q := by omega
          exact ⟨(m + 1) * q, by rw [hm0]; ring⟩
        · set q := (m + 1) / 2
          have hm1 : m + 1 = 2 * q := by omega
          exact ⟨q * m, by rw [hm1]; ring⟩
      obtain ⟨q, hq⟩ := heven
      have h2 : (m + 2) * (m + 1) = 2 * (q + (m + 1)) := by
        calc (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          _ = 2 * q + 2 * (m + 1) := by rw [hq]
          _ = 2 * (q + (m + 1)) := by ring
      rw [hq, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

/-- `ramseyNumVars N` equals the binomial coefficient `Nat.choose N 2`. -/
theorem ramseyNumVars_eq_choose (N : Nat) : ramseyNumVars N = Nat.choose N 2 := by
  induction N with
  | zero => rfl
  | succ m ih =>
      rw [ramseyNumVars_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Monotonicity of `ramseyNumVars`: `a ≤ b → ramseyNumVars a ≤ ramseyNumVars b`. -/
theorem ramseyNumVars_mono {a b : Nat} (h : a ≤ b) : ramseyNumVars a ≤ ramseyNumVars b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [ramseyNumVars_succ]; omega

/-- Canonical propositional variable index `ramseyNumVars v + u` for undirected edge `{u, v}`
with `u < v < N`. -/
def edgeVar {N : Nat} (u v : Fin N) (h : u.val < v.val) : Fin (ramseyNumVars N) :=
  ⟨ramseyNumVars v.val + u.val, by
    have hv1 : v.val + 1 ≤ N := v.isLt
    have hstep := ramseyNumVars_mono hv1
    rw [ramseyNumVars_succ] at hstep
    omega⟩

/-- Injectivity of `edgeVar` on strictly ordered vertex pairs `u < v`. -/
theorem edgeVar_inj {N : Nat} {u₁ v₁ u₂ v₂ : Fin N}
    (h₁ : u₁.val < v₁.val) (h₂ : u₂.val < v₂.val)
    (heq : edgeVar u₁ v₁ h₁ = edgeVar u₂ v₂ h₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hval : ramseyNumVars v₁.val + u₁.val = ramseyNumVars v₂.val + u₂.val :=
    congrArg Fin.val heq
  rcases Nat.lt_trichotomy v₁.val v₂.val with hlt | hv | hgt
  · exfalso
    have hm := ramseyNumVars_mono hlt
    rw [ramseyNumVars_succ] at hm
    omega
  ·exact ⟨Fin.ext (by rw [hv] at hval; omega), Fin.ext hv⟩
  · exfalso
    have hm := ramseyNumVars_mono hgt
    rw [ramseyNumVars_succ] at hm
    omega

/-- Computable inverse decoding any variable `e : Fin (ramseyNumVars N)` to its unique strictly
ordered endpoint pair `(u, v)` with `u < v`. -/
def decodeEdgeVar : {N : Nat} → Fin (ramseyNumVars N) →
    { p : Fin N × Fin N // p.1.val < p.2.val }
  | 0, e => Fin.elim0 e
  | m + 1, e =>
      if hlt : e.val < ramseyNumVars m then
        let sub := decodeEdgeVar ⟨e.val, hlt⟩
        ⟨(⟨sub.1.1.val, Nat.lt_succ_of_lt sub.1.1.isLt⟩,
          ⟨sub.1.2.val, Nat.lt_succ_of_lt sub.1.2.isLt⟩), sub.2⟩
      else
        have hu : e.val - ramseyNumVars m < m := by
          have he : e.val < ramseyNumVars m + m := ramseyNumVars_succ m ▸ e.isLt
          omega
        ⟨(⟨e.val - ramseyNumVars m, Nat.lt_succ_of_lt hu⟩,
          ⟨m, Nat.lt_succ_self m⟩), hu⟩

/-- Encoding a decoded edge variable recovers the original variable index. -/
@[simp] theorem edgeVar_decodeEdgeVar {N : Nat} (e : Fin (ramseyNumVars N)) :
    edgeVar (decodeEdgeVar e).1.1 (decodeEdgeVar e).1.2 (decodeEdgeVar e).2 = e := by
  induction N with
  | zero => exact Fin.elim0 e
  | succ m ih =>
      dsimp only [decodeEdgeVar]
      split_ifs with hlt
      · apply Fin.ext
        have ih' := congrArg Fin.val (ih ⟨e.val, hlt⟩)
        simpa only [edgeVar] using ih'
      · apply Fin.ext
        dsimp only [edgeVar]
        omega

/-- Decoding an encoded edge variable recovers the original ordered pair `(u, v)`. -/
@[simp] theorem decodeEdgeVar_edgeVar {N : Nat} (u v : Fin N) (h : u.val < v.val) :
    (decodeEdgeVar (edgeVar u v h)).1 = (u, v) := by
  have heq := edgeVar_decodeEdgeVar (edgeVar u v h)
  obtain ⟨hu, hv⟩ := edgeVar_inj (decodeEdgeVar (edgeVar u v h)).2 h heq
  exact Prod.ext hu hv

/-- Symmetrized undirected edge variable for any two distinct vertices `u ≠ v` in `Fin N`. -/
def symEdgeVar {N : Nat} (u v : Fin N) (hne : u ≠ v) : Fin (ramseyNumVars N) :=
  if h : u.val < v.val then
    edgeVar u v h
  else
    edgeVar v u (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) fun hv => hne (Fin.ext hv.symm))

/-- `symEdgeVar` is symmetric in `u` and `v`. -/
theorem symEdgeVar_symm {N : Nat} (u v : Fin N) (hne : u ≠ v) :
    symEdgeVar u v hne = symEdgeVar v u hne.symm := by
  dsimp only [symEdgeVar]
  rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
  · have hn : ¬ v.val < u.val := by omega
    simp only [hlt, hn, ↓reduceDIte]
  · exact absurd (Fin.ext heq) hne
  · have hn : ¬ u.val < v.val := by omega
    simp only [hgt, hn, ↓reduceDIte]

/-- On `u.val < v.val`, `symEdgeVar` agrees with `edgeVar`. -/
theorem symEdgeVar_of_lt {N : Nat} (u v : Fin N) (h : u.val < v.val) :
    symEdgeVar u v (fun he => Nat.ne_of_lt h (congrArg Fin.val he)) = edgeVar u v h := by
  dsimp only [symEdgeVar]
  simp only [h, ↓reduceDIte]

/-- Undirected simple-graph adjacency on `Fin N` induced by an assignment
`σ : Assignment (ramseyNumVars N)` (`false` on the diagonal `u = v`). -/
def graphEdge {N : Nat} (σ : Assignment (ramseyNumVars N)) (u v : Fin N) : Bool :=
  if hne : u = v then
    false
  else
    σ (symEdgeVar u v hne)

/-- `graphEdge` is irreflexive (`graphEdge σ u u = false`). -/
@[simp] theorem graphEdge_irrefl {N : Nat} (σ : Assignment (ramseyNumVars N)) (u : Fin N) :
    graphEdge σ u u = false := by
  simp [graphEdge]

/-- `graphEdge` is symmetric (`graphEdge σ u v = graphEdge σ v u`). -/
theorem graphEdge_symm {N : Nat} (σ : Assignment (ramseyNumVars N)) (u v : Fin N) :
    graphEdge σ u v = graphEdge σ v u := by
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp only [graphEdge, h, h', ↓reduceDIte, symEdgeVar_symm u v h]

/-- On `u.val < v.val`, `graphEdge σ u v = σ (edgeVar u v h)`. -/
theorem graphEdge_of_lt {N : Nat} (σ : Assignment (ramseyNumVars N)) {u v : Fin N}
    (h : u.val < v.val) : graphEdge σ u v = σ (edgeVar u v h) := by
  have hne : u ≠ v := fun he => Nat.ne_of_lt h (congrArg Fin.val he)
  simp only [graphEdge, hne, ↓reduceDIte, symEdgeVar_of_lt u v h]

/-! ## Section 2: Canonical `k`-Sublists, Ordered Pairs, & Propositional `ramseyCNF` -/

/-- Enumerate all order-preserving `r`-element sublists of a list `xs`. -/
def kSublists {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs => (kSublists r xs).map (x :: ·) ++ kSublists (r + 1) xs

/-- Exact length of `kSublists r xs` equals `Nat.choose xs.length r`. -/
@[simp] theorem length_kSublists {α : Type} :
    ∀ (r : Nat) (xs : List α), (kSublists r xs).length = Nat.choose xs.length r
  | 0, _ => by simp [kSublists]
  | _ + 1, [] => by simp [kSublists]
  | r + 1, _ :: xs => by
      simp only [kSublists, List.length_append, List.length_map, List.length_cons,
        length_kSublists r xs, length_kSublists (r + 1) xs, Nat.choose_succ_succ]

/-- Every member of `kSublists r xs` has length `r`. -/
theorem length_of_mem_kSublists {α : Type} :
    ∀ {r : Nat} {xs S : List α}, S ∈ kSublists r xs → S.length = r
  | 0, _, _, h => by simp only [kSublists, List.mem_singleton] at h; subst h; rfl
  | _ + 1, [], _, h => by simp [kSublists] at h
  | r + 1, _ :: xs, _, h => by
      simp only [kSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨T, hT, rfl⟩ | hT
      · simp [length_of_mem_kSublists hT]
      · exact length_of_mem_kSublists hT

/-- Every element of a sublist `S ∈ kSublists r xs` belongs to `xs`. -/
theorem mem_of_mem_kSublists {α : Type} :
    ∀ {r : Nat} {xs S : List α}, S ∈ kSublists r xs → ∀ u ∈ S, u ∈ xs
  | 0, _, _, h, _, hu => by simp only [kSublists, List.mem_singleton] at h; subst h; cases hu
  | _ + 1, [], _, h, _, _ => by simp [kSublists] at h
  | r + 1, x :: xs, _, h, u, hu => by
      simp only [kSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨T, hT, rfl⟩ | hT
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (mem_of_mem_kSublists hT u hu')
      · exact List.mem_cons_of_mem x (mem_of_mem_kSublists hT u hu)

/-- `kSublists` preserves `List.Pairwise R` for any binary relation `R`. -/
theorem pairwise_of_mem_kSublists {α : Type} {R : α → α → Prop} :
    ∀ {r : Nat} {xs S : List α}, xs.Pairwise R → S ∈ kSublists r xs → S.Pairwise R
  | 0, _, _, _, h => by
      simp only [kSublists, List.mem_singleton] at h; subst h; exact List.Pairwise.nil
  | _ + 1, [], _, _, h => by simp [kSublists] at h
  | r + 1, x :: xs, _, hpw, h => by
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
      simp only [kSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨T, hT, rfl⟩ | hT
      · exact List.pairwise_cons.mpr ⟨fun y hy => hx y (mem_of_mem_kSublists hT y hy),
          pairwise_of_mem_kSublists hxs hT⟩
      · exact pairwise_of_mem_kSublists hxs hT

/-- Filtering `xs` by any Boolean predicate `p` produces a canonical member of `kSublists`. -/
theorem filter_mem_kSublists {α : Type} :
    ∀ (xs : List α) (p : α → Bool), xs.filter p ∈ kSublists (xs.filter p).length xs
  | [], _ => by simp [kSublists]
  | x :: xs, p => by
      cases hp : p x with
      | true =>
          simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, kSublists,
            List.mem_append, List.mem_map]
          exact Or.inl ⟨xs.filter p, filter_mem_kSublists xs p, rfl⟩
      | false =>
          simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
          have ih := filter_mem_kSublists xs p
          cases hlen : (xs.filter p).length with
          | zero =>
              rw [List.length_eq_zero_iff.mp hlen]
              simp [kSublists]
          | succ r' =>
              rw [hlen] at ih
              simp only [kSublists, List.mem_append]
              exact Or.inr ih

/-- Enumerate all ordered pairs `(x, y)` where `x` precedes `y` in `xs`. -/
def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

/-- Length of `orderedPairs xs` equals `Nat.choose xs.length 2`. -/
theorem length_orderedPairs {α : Type} :
    ∀ xs : List α, (orderedPairs xs).length = Nat.choose xs.length 2
  | [] => rfl
  | _ :: xs => by
      simp only [orderedPairs, List.length_append, List.length_map, List.length_cons,
        length_orderedPairs xs, Nat.choose_succ_succ, Nat.choose_one_right]

private theorem mem_orderedPairs_of_pairwise_lt {N : Nat} :
    ∀ {S : List (Fin N)}, S.Pairwise (fun u v => u.val < v.val) →
      ∀ {u v : Fin N}, (u, v) ∈ orderedPairs S ↔ u ∈ S ∧ v ∈ S ∧ u.val < v.val
  | [], _, u, v => by simp [orderedPairs]
  | x :: xs, hpw, u, v => by
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
      simp only [orderedPairs, List.mem_append, List.mem_map]
      rw [mem_orderedPairs_of_pairwise_lt hxs]
      constructor
      · rintro (⟨y, hy, heq⟩ | ⟨hu, hv, hlt⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem x hy, hx y hy⟩
        · exact ⟨List.mem_cons_of_mem x hu, List.mem_cons_of_mem x hv, hlt⟩
      · rintro ⟨hu, hv, hlt⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd hlt (Nat.lt_irrefl _)
          · exact Or.inl ⟨v, hv', rfl⟩
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd (Nat.lt_trans hlt (hx u hu')) (Nat.lt_irrefl _)
          · exact Or.inr ⟨hu', hv', hlt⟩

private theorem nodup_orderedPairs {N : Nat} :
    ∀ {S : List (Fin N)}, S.Pairwise (fun u v => u.val < v.val) → (orderedPairs S).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hpw => by
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
      have hnd_xs : xs.Nodup := hpw.imp (fun h => fun he => Nat.ne_of_lt h (congrArg Fin.val he))
        |>.tail
      dsimp only [orderedPairs]
      refine List.nodup_append.mpr ⟨?_, nodup_orderedPairs hxs, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
      · exact hnd_xs.map fun y₁ y₂ h => (Prod.mk.inj h).2
      · subst heq
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp₁
        obtain ⟨hx_mem, _, _⟩ := (mem_orderedPairs_of_pairwise_lt hxs).mp hp₂
        exact Nat.lt_irrefl x.val (hx x hx_mem)

/-- Ordered list of edge variable indices `edgeVar u v h` across all strictly increasing pairs in `S`. -/
def orderedEdgeVars {N : Nat} (S : List (Fin N)) : List (Fin (ramseyNumVars N)) :=
  (orderedPairs S).filterMap fun p =>
    if h : p.1.val < p.2.val then some (edgeVar p.1 p.2 h) else none

private theorem orderedEdgeVars_eq_map_of_pairwise {N : Nat} {S : List (Fin N)}
    (hpw : S.Pairwise (fun u v => u.val < v.val)) :
    (orderedEdgeVars S).length = Nat.choose S.length 2 ∧
    (orderedEdgeVars S).Nodup ∧
    (∀ e : Fin (ramseyNumVars N), e ∈ orderedEdgeVars S ↔
      ∃ (u v : Fin N) (h : u.val < v.val), u ∈ S ∧ v ∈ S ∧ edgeVar u v h = e) := by
  have hall : ∀ p ∈ orderedPairs S, p.1.val < p.2.val := fun p hp =>
    ((mem_orderedPairs_of_pairwise_lt hpw).mp hp).2.2
  have hlen : (orderedEdgeVars S).length = (orderedPairs S).length := by
    dsimp only [orderedEdgeVars]
    have haux : ∀ (ps : List (Fin N × Fin N)), (∀ p ∈ ps, p.1.val < p.2.val) →
        (ps.filterMap fun p =>
          if h : p.1.val < p.2.val then some (edgeVar p.1 p.2 h) else none).length = ps.length := by
      intro ps hps
      induction ps with
      | nil => rfl
      | cons p ps' ih =>
          have hp := hps p List.mem_cons_self
          simp only [List.filterMap_cons, hp, ↓reduceDIte, List.length_cons]
          exact congrArg Nat.succ (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))
    exact haux (orderedPairs S) hall
  have hmem : ∀ e : Fin (ramseyNumVars N), e ∈ orderedEdgeVars S ↔
      ∃ (u v : Fin N) (h : u.val < v.val), u ∈ S ∧ v ∈ S ∧ edgeVar u v h = e := by
    intro e
    simp only [orderedEdgeVars, List.mem_filterMap]
    constructor
    · rintro ⟨⟨u, v⟩, hp, hopt⟩
      split_ifs at hopt with hlt
      injection hopt with he
      obtain ⟨hu, hv, _⟩ := (mem_orderedPairs_of_pairwise_lt hpw).mp hp
      exact ⟨u, v, hlt, hu, hv, he⟩
    · rintro ⟨u, v, hlt, hu, hv, rfl⟩
      exact ⟨(u, v), (mem_orderedPairs_of_pairwise_lt hpw).mpr ⟨hu, hv, hlt⟩, by simp [hlt]⟩
  have hnd : (orderedEdgeVars S).Nodup := by
    dsimp only [orderedEdgeVars]
    have haux : ∀ (ps : List (Fin N × Fin N)), ps.Nodup → (∀ p ∈ ps, p.1.val < p.2.val) →
        (ps.filterMap fun p =>
          if h : p.1.val < p.2.val then some (edgeVar p.1 p.2 h) else none).Nodup := by
      intro ps hnd_ps hps
      induction ps with
      | nil => exact List.nodup_nil
      | cons p ps' ih =>
          obtain ⟨hp_nin, hnd'⟩ := List.nodup_cons.mp hnd_ps
          have hp := hps p List.mem_cons_self
          simp only [List.filterMap_cons, hp, ↓reduceDIte]
          refine List.nodup_cons.mpr ⟨?_, ih hnd' fun q hq => hps q (List.mem_cons_of_mem _ hq)⟩
          intro hmem'
          rw [List.mem_filterMap] at hmem'
          obtain ⟨q, hq_mem, hq_eq⟩ := hmem'
          have hq := hps q (List.mem_cons_of_mem _ hq_mem)
          simp only [hq, ↓reduceDIte, Option.some.injEq] at hq_eq
          obtain ⟨hu, hv⟩ := edgeVar_inj hq hp hq_eq
          exact hp_nin (Prod.ext hu hv ▸ hq_mem)
    exact haux (orderedPairs S) (nodup_orderedPairs hpw) hall
  exact ⟨hlen.trans (length_orderedPairs S), hnd, hmem⟩

/-- Clause forbidding `S` from forming an all-`true` (`1`-monochromatic) clique:
`⋁_{u < v ∈ S} ¬ e_{u, v}`. -/
def noCliqueClause {N : Nat} (S : List (Fin N)) : Clause (ramseyNumVars N) :=
  (orderedEdgeVars S).map fun e => ⟨e, false⟩

/-- Clause forbidding `T` from forming an all-`false` (`0`-monochromatic) independent set:
`⋁_{u < v ∈ T} e_{u, v}`. -/
def noIndepClause {N : Nat} (T : List (Fin N)) : Clause (ramseyNumVars N) :=
  (orderedEdgeVars T).map fun e => ⟨e, true⟩

/-- All `Nat.choose N s` clique-exclusion clauses on `Fin N`. -/
def cliqueClauses (s N : Nat) : CNF (ramseyNumVars N) :=
  (kSublists s (List.finRange N)).map noCliqueClause

/-- All `Nat.choose N t` independent-set-exclusion clauses on `Fin N`. -/
def indepClauses (t N : Nat) : CNF (ramseyNumVars N) :=
  (kSublists t (List.finRange N)).map noIndepClause

/-- Propositional off-diagonal Ramsey CNF `ramseyCNF s t N` over `N * (N - 1) / 2` undirected edge
variables asserting that `Fin N` contains neither an `s`-clique (`true` edges) nor a `t`-independent
set (`false` edges). -/
def ramseyCNF (s t N : Nat) : CNF (ramseyNumVars N) :=
  cliqueClauses s N ++ indepClauses t N

/-- Propositional diagonal Ramsey CNF `diagRamseyCNF k N := ramseyCNF k k N`. -/
abbrev diagRamseyCNF (k N : Nat) : CNF (ramseyNumVars N) :=
  ramseyCNF k k N

/-! ## Section 3: Exact Size, Clause Width, Scaling Regimes, & Semantic Equivalence -/

private theorem pairwise_finRange_lt (N : Nat) :
    (List.finRange N).Pairwise (fun u v : Fin N => u.val < v.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

/-- Exact clause count of `cliqueClauses s N`. -/
@[simp] theorem length_cliqueClauses (s N : Nat) :
    (cliqueClauses s N).length = Nat.choose N s := by
  simp [cliqueClauses]

/-- Exact clause count of `indepClauses t N`. -/
@[simp] theorem length_indepClauses (t N : Nat) :
    (indepClauses t N).length = Nat.choose N t := by
  simp [indepClauses]

/-- Exact clause count of `ramseyCNF s t N`: `Nat.choose N s + Nat.choose N t`. -/
@[simp] theorem length_ramseyCNF (s t N : Nat) :
    (ramseyCNF s t N).length = Nat.choose N s + Nat.choose N t := by
  simp [ramseyCNF]

/-- Exact clause count of `diagRamseyCNF k N`: `2 * Nat.choose N k`. -/
@[simp] theorem length_diagRamseyCNF (k N : Nat) :
    (diagRamseyCNF k N).length = 2 * Nat.choose N k := by
  simp [diagRamseyCNF, ramseyCNF, Nat.two_mul]

private theorem clauseWidth_eq_length_of_nodup_vars {n : Nat} {c : Clause n}
    (hnd : (c.map Lit.var).Nodup) : clauseWidth c = c.length := by
  have hnd_c : c.Nodup := List.Nodup.of_map Lit.var hnd
  have hperm : (dedupLits c).Perm c :=
    (List.perm_ext_iff_of_nodup (nodup_dedupLits c) hnd_c).mpr fun _ => mem_dedupLits
  exact hperm.length_eq

/-- Every clause in `cliqueClauses s N` has duplicate-free variables and exact length and width
`Nat.choose s 2`. -/
theorem cliqueClauses_vars_and_width {s N : Nat} {c : Clause (ramseyNumVars N)}
    (hc : c ∈ cliqueClauses s N) :
    (c.map Lit.var).Nodup ∧ c.length = Nat.choose s 2 ∧ clauseWidth c = Nat.choose s 2 := by
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hc
  have hpw := pairwise_of_mem_kSublists (pairwise_finRange_lt N) hS
  have hlenS := length_of_mem_kSublists hS
  obtain ⟨hlenE, hndE, _⟩ := orderedEdgeVars_eq_map_of_pairwise hpw
  have hmap : ((noCliqueClause S).map Lit.var) = orderedEdgeVars S := by
    simp [noCliqueClause, List.map_map, Function.comp_def]
  have hnd : ((noCliqueClause S).map Lit.var).Nodup := hmap ▸ hndE
  have hlen : (noCliqueClause S).length = Nat.choose s 2 := by
    simp [noCliqueClause, hlenE, hlenS]
  exact ⟨hnd, hlen, (clauseWidth_eq_length_of_nodup_vars hnd).trans hlen⟩

/-- Every clause in `indepClauses t N` has duplicate-free variables and exact length and width
`Nat.choose t 2`. -/
theorem indepClauses_vars_and_width {t N : Nat} {c : Clause (ramseyNumVars N)}
    (hc : c ∈ indepClauses t N) :
    (c.map Lit.var).Nodup ∧ c.length = Nat.choose t 2 ∧ clauseWidth c = Nat.choose t 2 := by
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hc
  have hpw := pairwise_of_mem_kSublists (pairwise_finRange_lt N) hT
  have hlenT := length_of_mem_kSublists hT
  obtain ⟨hlenE, hndE, _⟩ := orderedEdgeVars_eq_map_of_pairwise hpw
  have hmap : ((noIndepClause T).map Lit.var) = orderedEdgeVars T := by
    simp [noIndepClause, List.map_map, Function.comp_def]
  have hnd : ((noIndepClause T).map Lit.var).Nodup := hmap ▸ hndE
  have hlen : (noIndepClause T).length = Nat.choose t 2 := by
    simp [noIndepClause, hlenE, hlenT]
  exact ⟨hnd, hlen, (clauseWidth_eq_length_of_nodup_vars hnd).trans hlen⟩

/-- Every clause in `diagRamseyCNF k N` has duplicate-free variables and exact length and width
`Nat.choose k 2`. -/
theorem diagRamseyCNF_vars_and_width {k N : Nat} {c : Clause (ramseyNumVars N)}
    (hc : c ∈ diagRamseyCNF k N) :
    (c.map Lit.var).Nodup ∧ c.length = Nat.choose k 2 ∧ clauseWidth c = Nat.choose k 2 := by
  rcases List.mem_append.mp hc with h1 | h2
  · exact cliqueClauses_vars_and_width h1
  · exact indepClauses_vars_and_width h2

/-- Elementary factorial-choose upper bound `r! * Nat.choose N r ≤ N ^ r`. -/
theorem factorial_mul_choose_le_pow :
    ∀ (N r : Nat), Nat.factorial r * Nat.choose N r ≤ N ^ r
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | N + 1, r + 1 => by
      have hdesc : (r + 1) * Nat.choose (N + 1) (r + 1) = (N + 1) * Nat.choose N r := by
        rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq N r]
      calc Nat.factorial (r + 1) * Nat.choose (N + 1) (r + 1)
          = Nat.factorial r * ((r + 1) * Nat.choose (N + 1) (r + 1)) := by
              rw [Nat.factorial_succ]; ring
        _ = (N + 1) * (Nat.factorial r * Nat.choose N r) := by rw [hdesc]; ring
        _ ≤ (N + 1) * N ^ r := Nat.mul_le_mul_left (N + 1) (factorial_mul_choose_le_pow N r)
        _ ≤ (N + 1) * (N + 1) ^ r :=
            Nat.mul_le_mul_left (N + 1) (Nat.pow_le_pow_left (Nat.le_succ N) r)
        _ = (N + 1) ^ (r + 1) := by rw [Nat.pow_succ']

/-- Binomial upper bound `Nat.choose N r ≤ N ^ r` for all `N, r`. -/
theorem choose_le_pow (N r : Nat) : Nat.choose N r ≤ N ^ r :=
  calc Nat.choose N r = 1 * Nat.choose N r := (Nat.one_mul _).symm
    _ ≤ Nat.factorial r * Nat.choose N r := Nat.mul_le_mul_right _ (Nat.factorial_pos r)
    _ ≤ N ^ r := factorial_mul_choose_le_pow N r

private def fallingProd : Nat → Nat → Nat
  | _, 0 => 1
  | n, m + 1 => (n - m) * fallingProd n m

private theorem fallingProd_eq_fact_mul_choose :
    ∀ (n m : Nat), fallingProd n m = Nat.factorial m * Nat.choose n m
  | _, 0 => by simp [fallingProd]
  | 0, m + 1 => by
      simp only [fallingProd, Nat.zero_sub, Nat.zero_mul, Nat.choose_zero_succ, Nat.mul_zero]
  | n + 1, m + 1 => by
      have hrec : ∀ (a b : Nat), fallingProd (a + 1) (b + 1) = (a + 1) * fallingProd a b := by
        intro a b
        induction b with
        | zero => simp [fallingProd]
        | succ b' ih =>
            change (a + 1 - (b' + 1)) * fallingProd (a + 1) (b' + 1) =
              (a + 1) * ((a - b') * fallingProd a b')
            rw [Nat.succ_sub_succ_eq_sub, ih]
            ring
      rw [hrec n m, fallingProd_eq_fact_mul_choose n m, Nat.factorial_succ]
      have hdesc : (m + 1) * Nat.choose (n + 1) (m + 1) = (n + 1) * Nat.choose n m := by
        rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq n m]
      calc (n + 1) * (Nat.factorial m * Nat.choose n m)
          = Nat.factorial m * ((n + 1) * Nat.choose n m) := by ring
        _ = Nat.factorial m * ((m + 1) * Nat.choose (n + 1) (m + 1)) := by rw [← hdesc]
        _ = (m + 1) * Nat.factorial m * Nat.choose (n + 1) (m + 1) := by ring

private theorem pow_mul_fallingProd_le {N k : Nat} (hkN : k ≤ N) :
    ∀ m : Nat, m ≤ k → N ^ m * fallingProd k m ≤ k ^ m * fallingProd N m
  | 0, _ => by simp [fallingProd]
  | m + 1, hmk => by
      have ih := pow_mul_fallingProd_le hkN m (Nat.le_of_succ_le hmk)
      have hstep : N * (k - m) ≤ k * (N - m) := by
        have hmN : m ≤ N := Nat.le_trans (Nat.le_of_succ_le hmk) hkN
        have hmk' : m ≤ k := Nat.le_of_succ_le hmk
        zify [hmN, hmk']
        nlinarith
      calc N ^ (m + 1) * fallingProd k (m + 1)
          = (N * (k - m)) * (N ^ m * fallingProd k m) := by
              simp only [fallingProd, Nat.pow_succ]; ring
        _ ≤ (k * (N - m)) * (k ^ m * fallingProd N m) := Nat.mul_le_mul hstep ih
        _ = k ^ (m + 1) * fallingProd N (m + 1) := by
            simp only [fallingProd, Nat.pow_succ]; ring

/-- Elementary binomial lower bound `N ^ k ≤ k ^ k * Nat.choose N k` for all `k ≤ N`. -/
theorem pow_le_pow_mul_choose {N k : Nat} (hle : k ≤ N) :
    N ^ k ≤ k ^ k * Nat.choose N k := by
  have hprod := pow_mul_fallingProd_le hle k (Nat.le_refl k)
  rw [fallingProd_eq_fact_mul_choose k k, fallingProd_eq_fact_mul_choose N k,
    Nat.choose_self, Nat.mul_one] at hprod
  have hrearranged : Nat.factorial k * N ^ k ≤ Nat.factorial k * (k ^ k * Nat.choose N k) := by
    calc Nat.factorial k * N ^ k = N ^ k * Nat.factorial k := Nat.mul_comm _ _
      _ ≤ k ^ k * (Nat.factorial k * Nat.choose N k) := hprod
      _ = Nat.factorial k * (k ^ k * Nat.choose N k) := by ring
  exact Nat.le_of_mul_le_mul_left hrearranged (Nat.factorial_pos k)

private theorem le_two_pow_self : ∀ k : Nat, k ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
      have ih := le_two_pow_self k
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

/-- **Quasi-Polynomial Diagonal Growth (`two_pow_sq_le_choose_four_pow`):**
For every `k : Nat`, `2 ^ (k ^ 2) ≤ Nat.choose (4 ^ k) k`, establishing that `diagRamseyCNF k (4 ^ k)`
has quasi-polynomially many clauses (`≥ 2 * 2 ^ (k ^ 2)` and `≤ 2 * 2 ^ (2 * k ^ 2)`) in `N = 4 ^ k`. -/
theorem two_pow_sq_le_choose_four_pow (k : Nat) :
    2 ^ (k ^ 2) ≤ Nat.choose (4 ^ k) k := by
  have hk4 : k ≤ 4 ^ k :=
    Nat.le_trans (le_two_pow_self k) (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)
  have h1 := pow_le_pow_mul_choose hk4
  have h4k : (4 ^ k) ^ k = 2 ^ (k ^ 2) * 2 ^ (k ^ 2) := by
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    ring
  have hkk : k ^ k ≤ 2 ^ (k ^ 2) := by
    calc k ^ k ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (le_two_pow_self k) k
      _ = 2 ^ (k * k) := (Nat.pow_mul 2 k k).symm
      _ = 2 ^ (k ^ 2) := by rw [Nat.pow_two]
  have hmul : 2 ^ (k ^ 2) * 2 ^ (k ^ 2) ≤ 2 ^ (k ^ 2) * Nat.choose (4 ^ k) k := by
    calc 2 ^ (k ^ 2) * 2 ^ (k ^ 2) = (4 ^ k) ^ k := h4k.symm
      _ ≤ k ^ k * Nat.choose (4 ^ k) k := h1
      _ ≤ 2 ^ (k ^ 2) * Nat.choose (4 ^ k) k := Nat.mul_le_mul_right _ hkk
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

/-- **Logarithmic Diagonal Quasi-Polynomial Regime (`diagRamseyCNF_quasipoly_regime_bounds`):**
At the Erdős–Szekeres threshold `N = 4 ^ k`, `(diagRamseyCNF k (4 ^ k)).length` satisfies the
two-sided quasi-polynomial sandwich `2 * 2 ^ (k ^ 2) ≤ (diagRamseyCNF k (4 ^ k)).length ≤
2 * 2 ^ (2 * k ^ 2)`, with clause width `Nat.choose k 2`. -/
theorem diagRamseyCNF_quasipoly_regime_bounds (k : Nat) :
    2 * 2 ^ (k ^ 2) ≤ (diagRamseyCNF k (4 ^ k)).length ∧
    (diagRamseyCNF k (4 ^ k)).length ≤ 2 * 2 ^ (2 * k ^ 2) ∧
    ∀ c ∈ diagRamseyCNF k (4 ^ k), clauseWidth c = Nat.choose k 2 := by
  refine ⟨?_, ?_, fun c hc => (diagRamseyCNF_vars_and_width hc).2.2⟩
  · rw [length_diagRamseyCNF]
    exact Nat.mul_le_mul_left 2 (two_pow_sq_le_choose_four_pow k)
  · rw [length_diagRamseyCNF]
    have h4 : (4 ^ k) ^ k = 2 ^ (2 * k ^ 2) := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 1; ring
    exact Nat.mul_le_mul_left 2 (h4 ▸ choose_le_pow (4 ^ k) k)

/-- **Constant-Parameter / Off-Diagonal Polynomial Regime (`ramseyCNF_poly_regime_bound`):**
For fixed parameters `(s, t)` (for example `ramseyCNF 3 t N`), `ramseyCNF s t N` has at most
`N ^ s + N ^ t` clauses of constant width `≤ max (Nat.choose s 2) (Nat.choose t 2)`. -/
theorem ramseyCNF_poly_regime_bound (s t N : Nat) :
    (ramseyCNF s t N).length ≤ N ^ s + N ^ t ∧
    ∀ c ∈ ramseyCNF s t N, clauseWidth c ≤ max (Nat.choose s 2) (Nat.choose t 2) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [length_ramseyCNF]
    exact Nat.add_le_add (choose_le_pow N s) (choose_le_pow N t)
  · rcases List.mem_append.mp hc with h1 | h2
    · rw [(cliqueClauses_vars_and_width h1).2.2]; exact Nat.le_max_left _ _
    · rw [(indepClauses_vars_and_width h2).2.2]; exact Nat.le_max_right _ _

/-- A duplicate-free vertex list `S : List (Fin N)` is `color`-monochromatic under `σ`. -/
def IsMonochromaticList {N : Nat} (σ : Assignment (ramseyNumVars N))
    (color : Bool) (S : List (Fin N)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → graphEdge σ u v = color

/-- A finite vertex set `S : Finset (Fin N)` is `color`-monochromatic under `σ`. -/
def IsMonochromaticFinset {N : Nat} (σ : Assignment (ramseyNumVars N))
    (color : Bool) (S : Finset (Fin N)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → graphEdge σ u v = color

/-- Equivalence between `IsMonochromaticList` of length `r` and `IsMonochromaticFinset` of card `r`. -/
theorem exists_monochromaticList_iff_finset {N : Nat} (σ : Assignment (ramseyNumVars N))
    (color : Bool) (r : Nat) :
    (∃ S : List (Fin N), S.length = r ∧ IsMonochromaticList σ color S) ↔
      (∃ A : Finset (Fin N), A.card = r ∧ IsMonochromaticFinset σ color A) := by
  constructor
  · rintro ⟨S, hlen, hnd, hhom⟩
    refine ⟨S.toFinset, ?_, fun u hu v hv hne =>
      hhom u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) hne⟩
    rw [List.toFinset_card_of_nodup hnd, hlen]
  · rintro ⟨A, hcard, hhom⟩
    let S := (List.finRange N).filter (fun u => decide (u ∈ A))
    have hmem : ∀ u : Fin N, u ∈ S ↔ u ∈ A := by
      intro u; simp [S, List.mem_finRange]
    have hnd : S.Nodup := (List.nodup_finRange N).filter _
    have hto : S.toFinset = A := by
      ext u; rw [List.mem_toFinset, hmem]
    have hlen : S.length = r := by
      have hc := List.toFinset_card_of_nodup hnd
      rw [hto, hcard] at hc
      exact hc.symm
    exact ⟨S, hlen, hnd, fun u hu v hv hne => hhom u ((hmem u).mp hu) v ((hmem v).mp hv) hne⟩

/-- Exact semantic evaluation of `(cliqueClauses s N).eval σ = true`: no `s`-element subset of
`Fin N` is an all-`true` clique (`s ≥ 2` or general `s`). -/
theorem eval_cliqueClauses_eq_true_iff {s N : Nat} (σ : Assignment (ramseyNumVars N)) :
    (cliqueClauses s N).eval σ = true ↔
      ¬ ∃ S : List (Fin N), S.length = s ∧ IsMonochromaticList σ true S := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro hall ⟨S, hlen, hnd, hhom⟩
    let S' := (List.finRange N).filter (fun u => decide (u ∈ S))
    have hmemS' : ∀ u : Fin N, u ∈ S' ↔ u ∈ S := fun u => by simp [S', List.mem_finRange]
    have hnd' : S'.Nodup := (List.nodup_finRange N).filter _
    have hperm : S'.Perm S :=
      (List.perm_ext_iff_of_nodup hnd' hnd).mpr hmemS'
    have hlen' : S'.length = s := hperm.length_eq.trans hlen
    have hsub : S' ∈ kSublists s (List.finRange N) := hlen' ▸ filter_mem_kSublists (List.finRange N) _
    have hc_mem : noCliqueClause S' ∈ cliqueClauses s N :=
      List.mem_map.mpr ⟨S', hsub, rfl⟩
    have hc_true := hall (noCliqueClause S') hc_mem
    rw [Clause.eval_eq_true_iff] at hc_true
    obtain ⟨l, hl_mem, hl_eval⟩ := hc_true
    obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hl_mem
    have hpw := pairwise_of_mem_kSublists (pairwise_finRange_lt N) hsub
    obtain ⟨u, v, hlt, hu', hv', rfl⟩ :=
      ((orderedEdgeVars_eq_map_of_pairwise hpw).2.2 e).mp he_mem
    have hev := hhom u ((hmemS' u).mp hu') v ((hmemS' v).mp hv')
      (fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq))
    rw [graphEdge_of_lt σ hlt] at hev
    simp [Lit.eval, hev] at hl_eval
  · intro hno c hc
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hc
    have hpw := pairwise_of_mem_kSublists (pairwise_finRange_lt N) hS
    have hnd : S.Nodup := hpw.imp (fun h he => Nat.ne_of_lt h (congrArg Fin.val he))
    have hlen := length_of_mem_kSublists hS
    cases hev : (noCliqueClause S).eval σ with
    | true => rfl
    | false =>
        exfalso
        apply hno
        refine ⟨S, hlen, hnd, fun u hu v hv hne => ?_⟩
        have hlt_or_gt : u.val < v.val ∨ v.val < u.val :=
          Nat.lt_or_gt_of_ne fun he => hne (Fin.ext he)
        rcases hlt_or_gt with hlt | hgt
        · have he_mem : edgeVar u v hlt ∈ orderedEdgeVars S :=
            ((orderedEdgeVars_eq_map_of_pairwise hpw).2.2 _).mpr ⟨u, v, hlt, hu, hv, rfl⟩
          have hl_mem : (⟨edgeVar u v hlt, false⟩ : Lit (ramseyNumVars N)) ∈ noCliqueClause S :=
            List.mem_map.mpr ⟨_, he_mem, rfl⟩
          have hl_false : (⟨edgeVar u v hlt, false⟩ : Lit (ramseyNumVars N)).eval σ = false := by
            cases hlit : (⟨edgeVar u v hlt, false⟩ : Lit (ramseyNumVars N)).eval σ with
            | false => rfl
            | true =>
                have hct := (Clause.eval_eq_true_iff _ σ).mpr ⟨_, hl_mem, hlit⟩
                rw [hev] at hct; cases hct
          rw [graphEdge_of_lt σ hlt]
          cases hσ : σ (edgeVar u v hlt) with
          | true => rfl
          | false => simp [Lit.eval, hσ] at hl_false
        · rw [graphEdge_symm]
          have he_mem : edgeVar v u hgt ∈ orderedEdgeVars S :=
            ((orderedEdgeVars_eq_map_of_pairwise hpw).2.2 _).mpr ⟨v, u, hgt, hv, hu, rfl⟩
          have hl_mem : (⟨edgeVar v u hgt, false⟩ : Lit (ramseyNumVars N)) ∈ noCliqueClause S :=
            List.mem_map.mpr ⟨_, he_mem, rfl⟩
          have hl_false : (⟨edgeVar v u hgt, false⟩ : Lit (ramseyNumVars N)).eval σ = false := by
            cases hlit : (⟨edgeVar v u hgt, false⟩ : Lit (ramseyNumVars N)).eval σ with
            | false => rfl
            | true =>
                have hct := (Clause.eval_eq_true_iff _ σ).mpr ⟨_, hl_mem, hlit⟩
                rw [hev] at hct; cases hct
          rw [graphEdge_of_lt σ hgt]
          cases hσ : σ (edgeVar v u hgt) with
          | true => rfl
          | false => simp [Lit.eval, hσ] at hl_false

/-- Exact semantic evaluation of `(indepClauses t N).eval σ = true`: no `t`-element subset of
`Fin N` is an all-`false` independent set. -/
theorem eval_indepClauses_eq_true_iff {t N : Nat} (σ : Assignment (ramseyNumVars N)) :
    (indepClauses t N).eval σ = true ↔
      ¬ ∃ T : List (Fin N), T.length = t ∧ IsMonochromaticList σ false T := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro hall ⟨T, hlen, hnd, hhom⟩
    let T' := (List.finRange N).filter (fun u => decide (u ∈ T))
    have hmemT' : ∀ u : Fin N, u ∈ T' ↔ u ∈ T := fun u => by simp [T', List.mem_finRange]
    have hnd' : T'.Nodup := (List.nodup_finRange N).filter _
    have hperm : T'.Perm T :=
      (List.perm_ext_iff_of_nodup hnd' hnd).mpr hmemT'
    have hlen' : T'.length = t := hperm.length_eq.trans hlen
    have hsub : T' ∈ kSublists t (List.finRange N) := hlen' ▸ filter_mem_kSublists (List.finRange N) _
    have hc_mem : noIndepClause T' ∈ indepClauses t N :=
      List.mem_map.mpr ⟨T', hsub, rfl⟩
    have hc_true := hall (noIndepClause T') hc_mem
    rw [Clause.eval_eq_true_iff] at hc_true
    obtain ⟨l, hl_mem, hl_eval⟩ := hc_true
    obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hl_mem
    have hpw := pairwise_of_mem_kSublists (pairwise_finRange_lt N) hsub
    obtain ⟨u, v, hlt, hu', hv', rfl⟩ :=
      ((orderedEdgeVars_eq_map_of_pairwise hpw).2.2 e).mp he_mem
    have hev := hhom u ((hmemT' u).mp hu') v ((hmemT' v).mp hv')
      (fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq))
    rw [graphEdge_of_lt σ hlt] at hev
    simp [Lit.eval, hev] at hl_eval
  · intro hno c hc
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hc
    have hpw := pairwise_of_mem_kSublists (pairwise_finRange_lt N) hT
    have hnd : T.Nodup := hpw.imp (fun h he => Nat.ne_of_lt h (congrArg Fin.val he))
    have hlen := length_of_mem_kSublists hT
    cases hev : (noIndepClause T).eval σ with
    | true => rfl
    | false =>
        exfalso
        apply hno
        refine ⟨T, hlen, hnd, fun u hu v hv hne => ?_⟩
        have hlt_or_gt : u.val < v.val ∨ v.val < u.val :=
          Nat.lt_or_gt_of_ne fun he => hne (Fin.ext he)
        rcases hlt_or_gt with hlt | hgt
        · have he_mem : edgeVar u v hlt ∈ orderedEdgeVars T :=
            ((orderedEdgeVars_eq_map_of_pairwise hpw).2.2 _).mpr ⟨u, v, hlt, hu, hv, rfl⟩
          have hl_mem : (⟨edgeVar u v hlt, true⟩ : Lit (ramseyNumVars N)) ∈ noIndepClause T :=
            List.mem_map.mpr ⟨_, he_mem, rfl⟩
          have hl_false : (⟨edgeVar u v hlt, true⟩ : Lit (ramseyNumVars N)).eval σ = false := by
            cases hlit : (⟨edgeVar u v hlt, true⟩ : Lit (ramseyNumVars N)).eval σ with
            | false => rfl
            | true =>
                have hct := (Clause.eval_eq_true_iff _ σ).mpr ⟨_, hl_mem, hlit⟩
                rw [hev] at hct; cases hct
          rw [graphEdge_of_lt σ hlt]
          cases hσ : σ (edgeVar u v hlt) with
          | false => rfl
          | true => simp [Lit.eval, hσ] at hl_false
        · rw [graphEdge_symm]
          have he_mem : edgeVar v u hgt ∈ orderedEdgeVars T :=
            ((orderedEdgeVars_eq_map_of_pairwise hpw).2.2 _).mpr ⟨v, u, hgt, hv, hu, rfl⟩
          have hl_mem : (⟨edgeVar v u hgt, true⟩ : Lit (ramseyNumVars N)) ∈ noIndepClause T :=
            List.mem_map.mpr ⟨_, he_mem, rfl⟩
          have hl_false : (⟨edgeVar v u hgt, true⟩ : Lit (ramseyNumVars N)).eval σ = false := by
            cases hlit : (⟨edgeVar v u hgt, true⟩ : Lit (ramseyNumVars N)).eval σ with
            | false => rfl
            | true =>
                have hct := (Clause.eval_eq_true_iff _ σ).mpr ⟨_, hl_mem, hlit⟩
                rw [hev] at hct; cases hct
          rw [graphEdge_of_lt σ hgt]
          cases hσ : σ (edgeVar v u hgt) with
          | false => rfl
          | true => simp [Lit.eval, hσ] at hl_false

/-- **Exact Semantic Characterization of `ramseyCNF s t N` (`eval_ramseyCNF_eq_true_iff`):**
`(ramseyCNF s t N).eval σ = true` iff `σ` contains neither an `s`-clique (`true`) nor a
`t`-independent set (`false`). -/
theorem eval_ramseyCNF_eq_true_iff {s t N : Nat} (σ : Assignment (ramseyNumVars N)) :
    (ramseyCNF s t N).eval σ = true ↔
      (¬ ∃ S : List (Fin N), S.length = s ∧ IsMonochromaticList σ true S) ∧
      (¬ ∃ T : List (Fin N), T.length = t ∧ IsMonochromaticList σ false T) := by
  simp only [ramseyCNF, CNF.eval, List.all_append, Bool.and_eq_true]
  exact and_congr (eval_cliqueClauses_eq_true_iff σ) (eval_indepClauses_eq_true_iff σ)

/-- Finset form of `eval_ramseyCNF_eq_true_iff`. -/
theorem eval_ramseyCNF_eq_true_finset_iff {s t N : Nat} (σ : Assignment (ramseyNumVars N)) :
    (ramseyCNF s t N).eval σ = true ↔
      (¬ ∃ A : Finset (Fin N), A.card = s ∧ IsMonochromaticFinset σ true A) ∧
      (¬ ∃ B : Finset (Fin N), B.card = t ∧ IsMonochromaticFinset σ false B) := by
  rw [eval_ramseyCNF_eq_true_iff, exists_monochromaticList_iff_finset,
    exists_monochromaticList_iff_finset]

/-! ## Section 4: Erdős–Szekeres (1935) Combinatorial Unsatisfiability Upper Bound -/

private theorem filter_partition_len {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := filter_partition_len p xs
      cases hp : p x <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem erdos_szekeres_aux {N : Nat} (σ : Assignment (ramseyNumVars N)) :
    ∀ (m s t : Nat), s + t = m → 1 ≤ s → 1 ≤ t →
      ∀ V : List (Fin N), V.Nodup → Nat.choose (s + t - 2) (s - 1) ≤ V.length →
        (∃ S : List (Fin N), S.length = s ∧ (∀ u ∈ S, u ∈ V) ∧ IsMonochromaticList σ true S) ∨
        (∃ T : List (Fin N), T.length = t ∧ (∀ u ∈ T, u ∈ V) ∧ IsMonochromaticList σ false T)
  | m, 0, _, _, hs, _, _, _, _ => by omega
  | m, _, 0, _, _, ht, _, _, _ => by omega
  | m, 1, t, _, _, ht, V, _, hlen => by
      simp only [Nat.sub_self, Nat.choose_zero_right] at hlen
      cases V with
      | nil => simp at hlen
      | cons v₀ _ =>
          refine Or.inl ⟨[v₀], rfl, fun u hu => ?_, List.nodup_singleton v₀, fun u hu v hv hne => ?_⟩
          · simp only [List.mem_singleton] at hu; subst hu; exact List.mem_cons_self
          · simp only [List.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  | m, s' + 2, 1, _, _, _, V, _, hlen => by
      have hch : Nat.choose (s' + 2 + 1 - 2) (s' + 2 - 1) = 1 := by
        show Nat.choose (s' + 1) (s' + 1) = 1
        exact Nat.choose_self (s' + 1)
      rw [hch] at hlen
      cases V with
      | nil => simp at hlen
      | cons v₀ _ =>
          refine Or.inr ⟨[v₀], rfl, fun u hu => ?_, List.nodup_singleton v₀, fun u hu v hv hne => ?_⟩
          · simp only [List.mem_singleton] at hu; subst hu; exact List.mem_cons_self
          · simp only [List.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  | 0, _ + 2, _ + 2, hsum, _, _, _, _, _ => by omega
  | n + 1, s' + 2, t' + 2, hsum, _, _, V, hnd, hlen => by
      have hsub_eq : s' + 2 + (t' + 2) - 2 = (s' + t' + 1) + 1 := by omega
      have hs1_eq : s' + 2 - 1 = s' + 1 := by omega
      rw [hsub_eq, hs1_eq, Nat.choose_succ_succ] at hlen
      change Nat.choose (s' + t' + 1) s' + Nat.choose (s' + t' + 1) (s' + 1) ≤ V.length at hlen
      have hpos1 : 1 ≤ Nat.choose (s' + t' + 1) s' := Nat.choose_pos (by omega)
      have hpos2 : 1 ≤ Nat.choose (s' + t' + 1) (s' + 1) := Nat.choose_pos (by omega)
      cases V with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons v₀ V' =>
          obtain ⟨hv₀_nin, hnd'⟩ := List.nodup_cons.mp hnd
          let V₁ := V'.filter (fun v => graphEdge σ v₀ v)
          let V₀ := V'.filter (fun v => !graphEdge σ v₀ v)
          have hpart : V₁.length + V₀.length = V'.length :=
            filter_partition_len (fun v => graphEdge σ v₀ v) V'
          simp only [List.length_cons] at hlen
          by_cases h1 : Nat.choose (s' + t' + 1) s' ≤ V₁.length
          · have ih := erdos_szekeres_aux σ n (s' + 1) (t' + 2) (by omega) (by omega) (by omega)
              V₁ (hnd'.filter _) (by
                have heq1 : s' + 1 + (t' + 2) - 2 = s' + t' + 1 := by omega
                have heq2 : s' + 1 - 1 = s' := by omega
                rw [heq1, heq2]; exact h1)
            rcases ih with ⟨S, hSlen, hSsub, hSnd, hShom⟩ | ⟨T, hTlen, hTsub, hThom⟩
            · have hv₀_not_S : v₀ ∉ S := fun hm => hv₀_nin (List.mem_filter.mp (hSsub v₀ hm)).1
              refine Or.inl ⟨v₀ :: S, by simp [hSlen], fun u hu => ?_,
                List.nodup_cons.mpr ⟨hv₀_not_S, hSnd⟩, fun u hu v hv hne => ?_⟩
              · rcases List.mem_cons.mp hu with rfl | hu'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem v₀ (List.mem_filter.mp (hSsub u hu')).1
              · rcases List.mem_cons.mp hu with rfl | hu' <;>
                  rcases List.mem_cons.mp hv with rfl | hv'
                · exact absurd rfl hne
                · exact (List.mem_filter.mp (hSsub v hv')).2
                · rw [graphEdge_symm]; exact (List.mem_filter.mp (hSsub u hu')).2
                · exact hShom u hu' v hv' hne
            · exact Or.inr ⟨T, hTlen,
                fun u hu => List.mem_cons_of_mem v₀ (List.mem_filter.mp (hTsub u hu)).1, hThom⟩
          · have h0 : Nat.choose (s' + t' + 1) (s' + 1) ≤ V₀.length := by omega
            have ih := erdos_szekeres_aux σ n (s' + 2) (t' + 1) (by omega) (by omega) (by omega)
              V₀ (hnd'.filter _) (by
                have heq1 : s' + 2 + (t' + 1) - 2 = s' + t' + 1 := by omega
                have heq2 : s' + 2 - 1 = s' + 1 := by omega
                rw [heq1, heq2]; exact h0)
            rcases ih with ⟨S, hSlen, hSsub, hShom⟩ | ⟨T, hTlen, hTsub, hTnd, hThom⟩
            · exact Or.inl ⟨S, hSlen,
                fun u hu => List.mem_cons_of_mem v₀ (List.mem_filter.mp (hSsub u hu)).1, hShom⟩
            · have hv₀_not_T : v₀ ∉ T := fun hm => hv₀_nin (List.mem_filter.mp (hTsub v₀ hm)).1
              refine Or.inr ⟨v₀ :: T, by simp [hTlen], fun u hu => ?_,
                List.nodup_cons.mpr ⟨hv₀_not_T, hTnd⟩, fun u hu v hv hne => ?_⟩
              · rcases List.mem_cons.mp hu with rfl | hu'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem v₀ (List.mem_filter.mp (hTsub u hu')).1
              · rcases List.mem_cons.mp hu with rfl | hu' <;>
                  rcases List.mem_cons.mp hv with rfl | hv'
                · exact absurd rfl hne
                · simpa only [Bool.not_eq_true'] using (List.mem_filter.mp (hTsub v hv')).2
                · rw [graphEdge_symm]
                  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp (hTsub u hu')).2
                · exact hThom u hu' v hv' hne

/-- **Choice-Free Erdős–Szekeres Existence (`erdos_szekeres_monochromatic_exists`):**
For all `s, t ≥ 1` and `N ≥ Nat.choose (s + t - 2) (s - 1)`, every undirected graph coloring
`σ : Assignment (ramseyNumVars N)` contains either an `s`-clique or a `t`-independent set. -/
theorem erdos_szekeres_monochromatic_exists {s t N : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : Nat.choose (s + t - 2) (s - 1) ≤ N) (σ : Assignment (ramseyNumVars N)) :
    (∃ S : List (Fin N), S.length = s ∧ IsMonochromaticList σ true S) ∨
    (∃ T : List (Fin N), T.length = t ∧ IsMonochromaticList σ false T) := by
  have hlen : Nat.choose (s + t - 2) (s - 1) ≤ (List.finRange N).length := by simp [hN]
  rcases erdos_szekeres_aux σ (s + t) s t rfl hs ht (List.finRange N)
    (List.nodup_finRange N) hlen with ⟨S, hSl, _, hSh⟩ | ⟨T, hTl, _, hTh⟩
  · exact Or.inl ⟨S, hSl, hSh⟩
  · exact Or.inr ⟨T, hTl, hTh⟩

/-- **Erdős–Szekeres (1935) Combinatorial Unsatisfiability Bound (`erdos_szekeres_ramsey_unsat`):**
For all `s, t ≥ 2` and `N ≥ Nat.choose (s + t - 2) (s - 1)`, `ramseyCNF s t N` is unsatisfiable. -/
theorem erdos_szekeres_ramsey_unsat {s t N : Nat} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hN : Nat.choose (s + t - 2) (s - 1) ≤ N) :
    (ramseyCNF s t N).Unsatisfiable := by
  intro σ
  cases hev : (ramseyCNF s t N).eval σ with
  | false => rfl
  | true =>
      obtain ⟨hnoC, hnoI⟩ := (eval_ramseyCNF_eq_true_iff σ).mp hev
      rcases erdos_szekeres_monochromatic_exists (by omega) (by omega) hN σ with hC | hI
      · exact False.elim (hnoC hC)
      · exact False.elim (hnoI hI)

/-- Elementary binomial upper bound `Nat.choose n r ≤ 2 ^ n`. -/
theorem choose_le_two_pow : ∀ (n r : Nat), Nat.choose n r ≤ 2 ^ n
  | 0, 0 => by decide
  | 0, _ + 1 => by simp
  | n + 1, 0 => by simp [Nat.one_le_two_pow]
  | n + 1, r + 1 => by
      rw [Nat.choose_succ_succ, Nat.pow_succ]
      change Nat.choose n r + Nat.choose n (r + 1) ≤ 2 ^ n * 2
      have h1 := choose_le_two_pow n r
      have h2 := choose_le_two_pow n (r + 1)
      omega

/-- **Diagonal Erdős–Szekeres Power-of-4 Unsatisfiability (`diagRamseyCNF_four_pow_unsat`):**
For every `k ≥ 1` and `N ≥ 4 ^ (k - 1)` (in particular `N = 4 ^ k`), `diagRamseyCNF k N` is
unsatisfiable. -/
theorem diagRamseyCNF_four_pow_unsat {k N : Nat} (hk : 1 ≤ k) (hN : 4 ^ (k - 1) ≤ N) :
    (diagRamseyCNF k N).Unsatisfiable := by
  by_cases hk1 : k = 1
  · subst hk1
    intro σ
    have hN1 : 1 ≤ N := by simpa using hN
    have hsub : [⟨0, hN1⟩] ∈ kSublists 1 (List.finRange N) := by
      cases N with
      | zero => omega
      | succ m =>
          simp only [List.finRange_succ, kSublists, List.mem_append, List.mem_map]
          exact Or.inl ⟨[], by simp [kSublists], rfl⟩
    have hc_mem : noCliqueClause [⟨0, hN1⟩] ∈ diagRamseyCNF 1 N :=
      List.mem_append_left _ (List.mem_map.mpr ⟨_, hsub, rfl⟩)
    have hnil : noCliqueClause ([⟨0, hN1⟩] : List (Fin N)) = [] := rfl
    rw [hnil] at hc_mem
    cases hev : (diagRamseyCNF 1 N).eval σ with
    | false => rfl
    | true =>
        have hfalse := (CNF.eval_eq_true_iff _ σ).mp hev [] hc_mem
        cases hfalse
  · have hk2 : 2 ≤ k := by omega
    have hbin : Nat.choose (k + k - 2) (k - 1) ≤ 4 ^ (k - 1) := by
      have heq : k + k - 2 = 2 * (k - 1) := by omega
      rw [heq, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
      exact choose_le_two_pow (2 * (k - 1)) (k - 1)
    exact erdos_szekeres_ramsey_unsat hk2 hk2 (Nat.le_trans hbin hN)

/-- Corollary at `N = 4 ^ k`: `diagRamseyCNF k (4 ^ k)` is unsatisfiable for every `k : Nat`. -/
theorem diagRamseyCNF_unsat_four_pow (k : Nat) :
    (diagRamseyCNF k (4 ^ k)).Unsatisfiable := by
  cases k with
  | zero =>
      intro σ
      have hc : ([] : Clause (ramseyNumVars 1)) ∈ diagRamseyCNF 0 1 :=
        List.mem_append_left _ (List.mem_singleton.mpr rfl)
      cases hev : (diagRamseyCNF 0 1).eval σ with
      | false => rfl
      | true => cases (CNF.eval_eq_true_iff _ σ).mp hev [] hc
  | succ m =>
      exact diagRamseyCNF_four_pow_unsat (Nat.succ_pos m)
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))

/-! ## Section 5: Erdős (1947) Pure Finite-Counting Lower Bound, Turán Witness, & `ramseyNumber` -/

private def flipOneVar {M : Nat} (v : Fin M) (b : Bool) (σ : Assignment M) : Assignment M :=
  fun u => if u = v ∧ b = true then !(σ u) else σ u

private theorem flipOneVar_invol {M : Nat} (v : Fin M) (b : Bool) (σ : Assignment M) :
    flipOneVar v b (flipOneVar v b σ) = σ := by
  funext u
  dsimp only [flipOneVar]
  split_ifs <;> simp

private theorem flipOneVar_comm {M : Nat} (v₁ : Fin M) (b₁ : Bool) (v₂ : Fin M) (b₂ : Bool)
    (σ : Assignment M) :
    flipOneVar v₁ b₁ (flipOneVar v₂ b₂ σ) = flipOneVar v₂ b₂ (flipOneVar v₁ b₁ σ) := by
  funext u
  dsimp only [flipOneVar]
  by_cases h1 : u = v₁ <;> by_cases h2 : u = v₂ <;> cases b₁ <;> cases b₂ <;> simp_all

private def applyFlips {M : Nat} : List (Fin M × Bool) → Assignment M → Assignment M
  | [], σ => σ
  | (v, b) :: rest, σ => flipOneVar v b (applyFlips rest σ)

private theorem applyFlips_invol {M : Nat} :
    ∀ (flips : List (Fin M × Bool)) (σ : Assignment M),
      applyFlips flips (applyFlips flips σ) = σ
  | [], _ => rfl
  | (v, b) :: rest, σ => by
      have hpush : ∀ (fs : List (Fin M × Bool)) (τ : Assignment M),
          applyFlips fs (flipOneVar v b τ) = flipOneVar v b (applyFlips fs τ) := by
        intro fs τ
        induction fs with
        | nil => rfl
        | cons p fs' ih =>
            dsimp only [applyFlips]
            rw [ih, flipOneVar_comm]
      dsimp only [applyFlips]
      rw [hpush, flipOneVar_invol, applyFlips_invol rest σ]

private theorem applyFlips_unchanged_of_not_mem {M : Nat} :
    ∀ {flips : List (Fin M × Bool)} {u : Fin M} (σ : Assignment M),
      u ∉ flips.map Prod.fst → applyFlips flips σ u = σ u
  | [], _, _, _ => rfl
  | (v, b) :: rest, u, σ, hnin => by
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      dsimp only [applyFlips, flipOneVar]
      have hne : ¬ (u = v ∧ b = true) := fun h => hnin.1 h.1
      rw [ite_eq_right hne]
      exact applyFlips_unchanged_of_not_mem σ hnin.2

private theorem applyFlips_at_mem_of_nodup {M : Nat} :
    ∀ {flips : List (Fin M × Bool)} {u : Fin M} {b : Bool} (σ : Assignment M),
      (flips.map Prod.fst).Nodup → (u, b) ∈ flips →
      applyFlips flips σ u = (if b then !(σ u) else σ u)
  | [], _, _, _, _, hmem => by cases hmem
  | (v, b₀) :: rest, u, b, σ, hnd, hmem => by
      obtain ⟨hv_nin, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with heq | hmem'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        dsimp only [applyFlips, flipOneVar]
        rw [applyFlips_unchanged_of_not_mem σ hv_nin]
        cases b <;> simp
      · have huv : u ≠ v := fun he => hv_nin (he ▸ List.mem_map.mpr ⟨(u, b), hmem', rfl⟩)
        dsimp only [applyFlips, flipOneVar]
        have hne : ¬ (u = v ∧ b₀ = true) := fun h => huv h.1
        rw [ite_eq_right hne]
        exact applyFlips_at_mem_of_nodup σ hnd' hmem'

private def clauseFlips {M : Nat} (c : Clause M) (t : Fin c.length → Bool) :
    List (Fin M × Bool) :=
  (List.finRange c.length).map fun i => (c[i.val].var, t i)

private theorem clauseFlips_map_fst {M : Nat} (c : Clause M) (t : Fin c.length → Bool) :
    (clauseFlips c t).map Prod.fst = c.map Lit.var := by
  refine List.ext_getElem (by simp [clauseFlips]) fun i hi1 hi2 => ?_
  simp [clauseFlips]

/-- **Exact Falsifying-Assignment Fiber Bound (`falsifying_clause_card_bound`):**
For any clause `c : Clause M` whose literals reference `r = c.length` pairwise distinct variables,
`2 ^ r * |{σ : Assignment M | c.eval σ = false}| ≤ 2 ^ M`. -/
theorem falsifying_clause_card_bound {M : Nat} (c : Clause M)
    (hnd : (c.map Lit.var).Nodup) :
    2 ^ c.length * (Finset.univ.filter fun σ : Assignment M => c.eval σ = false).card ≤ 2 ^ M := by
  let r := c.length
  let Bad : Finset (Assignment M) := Finset.univ.filter fun σ => c.eval σ = false
  let act : (Fin r → Bool) → Assignment M → Assignment M :=
    fun t σ => applyFlips (clauseFlips c t) σ
  let readOut : Assignment M → (Fin r → Bool) :=
    fun τ i => c[i.val].eval τ
  have hread : ∀ (t : Fin r → Bool) (σ : Assignment M), σ ∈ Bad → readOut (act t σ) = t := by
    intro t σ hσ
    have hfalse : c.eval σ = false := (Finset.mem_filter.mp hσ).2
    funext i
    have hl_mem : c[i.val] ∈ c := List.getElem_mem i.isLt
    have hl_false : c[i.val].eval σ = false := by
      cases hlit : c[i.val].eval σ with
      | false => rfl
      | true =>
          have hct := (Clause.eval_eq_true_iff c σ).mpr ⟨_, hl_mem, hlit⟩
          rw [hfalse] at hct; cases hct
    have hp_mem : (c[i.val].var, t i) ∈ clauseFlips c t := by
      dsimp only [clauseFlips]
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hnd_flips : ((clauseFlips c t).map Prod.fst).Nodup := by
      rw [clauseFlips_map_fst]; exact hnd
    have hval := applyFlips_at_mem_of_nodup σ hnd_flips hp_mem
    dsimp only [readOut, act, Lit.eval] at hl_false ⊢
    rw [hval]
    cases h1 : σ c[i.val].var <;> cases h2 : c[i.val].sign <;> cases h3 : t i <;>
      simp [h1, h2] at hl_false ⊢
  have hinj : ∀ t : Fin r → Bool, Function.Injective (act t) := by
    intro t σ₁ σ₂ heq
    have hinv1 := applyFlips_invol (clauseFlips c t) σ₁
    have hinv2 := applyFlips_invol (clauseFlips c t) σ₂
    dsimp only [act] at heq
    rw [← hinv1, heq, hinv2]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r → Bool)))
      (fun t => Bad.image (act t)) := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp hτ₁
    obtain ⟨σ₂, hσ₂, heq⟩ := Finset.mem_image.mp hτ₂
    have hr1 := hread t₁ σ₁ hσ₁
    have hr2 := hread t₂ σ₂ hσ₂
    rw [heq] at hr2
    exact hne (hr1.symm.trans hr2)
  have hcardU : (Finset.univ : Finset (Assignment M)).card = 2 ^ M := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcardT : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc 2 ^ r * Bad.card
      = ∑ t ∈ (Finset.univ : Finset (Fin r → Bool)), (Bad.image (act t)).card := by
          have hconst : ∀ t ∈ (Finset.univ : Finset (Fin r → Bool)),
              (Bad.image (act t)).card = Bad.card := fun t _ =>
            Finset.card_image_of_injective Bad (hinj t)
          simp [Finset.sum_congr rfl hconst, hcardT]
    _ = ((Finset.univ : Finset (Fin r → Bool)).biUnion fun t => Bad.image (act t)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Assignment M)).card := Finset.card_le_univ _
    _ = 2 ^ M := hcardU

private theorem falsifying_cnf_card_bound {M : Nat} (r : Nat) :
    ∀ (cnf : CNF M),
      (∀ c ∈ cnf, (c.map Lit.var).Nodup ∧ c.length = r) →
      2 ^ r * (Finset.univ.filter fun σ : Assignment M => cnf.eval σ = false).card ≤
        cnf.length * 2 ^ M
  | [], _ => by simp [CNF.eval]
  | c :: cs, hclauses => by
      obtain ⟨hnd_c, hlen_c⟩ := hclauses c List.mem_cons_self
      have ih := falsifying_cnf_card_bound r cs
        (fun c' hc' => hclauses c' (List.mem_cons_of_mem c hc'))
      let BadAll := Finset.univ.filter fun σ : Assignment M => (CNF.eval (c :: cs) σ) = false
      let BadC := Finset.univ.filter fun σ : Assignment M => c.eval σ = false
      let BadCS := Finset.univ.filter fun σ : Assignment M => CNF.eval cs σ = false
      have hsub : BadAll ⊆ BadC ∪ BadCS := by
        intro σ hσ
        have hf : (c.eval σ && CNF.eval cs σ) = false := (Finset.mem_filter.mp hσ).2
        rw [Finset.mem_union]
        cases hc : c.eval σ with
        | false => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hc⟩)
        | true =>
            rw [hc, Bool.true_and] at hf
            exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hf⟩)
      have hcard_le : BadAll.card ≤ BadC.card + BadCS.card :=
        Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le BadC BadCS)
      have hbc := hlen_c ▸ falsifying_clause_card_bound c hnd_c
      calc 2 ^ r * BadAll.card
          ≤ 2 ^ r * (BadC.card + BadCS.card) := Nat.mul_le_mul_left _ hcard_le
        _ = 2 ^ r * BadC.card + 2 ^ r * BadCS.card := Nat.mul_add _ _ _
        _ ≤ 2 ^ M + cs.length * 2 ^ M := Nat.add_le_add hbc ih
        _ = (c :: cs).length * 2 ^ M := by simp only [List.length_cons]; ring

/-- **Choice-Free Uniform-Width Counting Satisfiability Theorem (`cnf_sat_of_uniform_width`):**
If every clause of `cnf : CNF M` contains `r` pairwise distinct variables and `cnf.length < 2 ^ r`,
then `cnf` admits a satisfying assignment (`[propext, Quot.sound]`, zero `Classical.choice` and
zero `MeasureTheory`). -/
theorem cnf_sat_of_uniform_width {M : Nat} (cnf : CNF M) (r : Nat)
    (hclauses : ∀ c ∈ cnf, (c.map Lit.var).Nodup ∧ c.length = r)
    (hlt : cnf.length < 2 ^ r) :
    ∃ σ : Assignment M, cnf.eval σ = true := by
  cases hsat : FiniteSearch.sat (CNF.toFormula cnf) with
  | true =>
      obtain ⟨σ, hσ⟩ := (FiniteSearch.sat_iff_satisfiable (CNF.toFormula cnf)).mp hsat
      rw [CNF.eval_toFormula] at hσ
      exact ⟨σ, hσ⟩
  | false =>
      exfalso
      have hunsat : cnf.Unsatisfiable := (CNF.unsat_iff_sat_false cnf).mpr hsat
      have hall : (Finset.univ.filter fun σ : Assignment M => cnf.eval σ = false) = Finset.univ := by
        ext σ; simp [hunsat σ]
      have hbd := falsifying_cnf_card_bound r cnf hclauses
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
      have hstrict : cnf.length * 2 ^ M < 2 ^ r * 2 ^ M :=
        Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos M)
      omega

/-- **Erdős (1947) Counting Condition Satisfiability (`erdos_ramsey_sat_of_count_lt`):**
Whenever `2 * Nat.choose N k < 2 ^ (Nat.choose k 2)`, `diagRamseyCNF k N` is satisfiable
(proved via pure finite `Finset` counting, `0` `Classical.choice`). -/
theorem erdos_ramsey_sat_of_count_lt {k N : Nat}
    (hlt : 2 * Nat.choose N k < 2 ^ (Nat.choose k 2)) :
    ∃ σ : Assignment (ramseyNumVars N), (diagRamseyCNF k N).eval σ = true := by
  refine cnf_sat_of_uniform_width (diagRamseyCNF k N) (Nat.choose k 2)
    (fun c hc => ⟨(diagRamseyCNF_vars_and_width hc).1, (diagRamseyCNF_vars_and_width hc).2.1⟩) ?_
  rwa [length_diagRamseyCNF]

private theorem two_mul_two_pow_half_lt_factorial :
    ∀ k : Nat, 4 ≤ k → 2 * 2 ^ (k / 2) < Nat.factorial k := by
  intro k hk
  have hrec : ∀ d : Nat,
      2 * 2 ^ ((d + 4) / 2) < Nat.factorial (d + 4) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        match d with
        | 0 => decide
        | 1 => decide
        | d' + 2 =>
            have ih' := ih d' (by omega)
            have hdiv : (d' + 2 + 4) / 2 = (d' + 4) / 2 + 1 := by omega
            rw [hdiv, Nat.pow_succ]
            have hstep : Nat.factorial (d' + 2 + 4) =
                (d' + 6) * (d' + 5) * Nat.factorial (d' + 4) := by
              show Nat.factorial ((d' + 4) + 2) = _
              rw [Nat.factorial_succ, Nat.factorial_succ]
              ring
            rw [hstep]
            have h30 : 30 ≤ (d' + 6) * (d' + 5) := by nlinarith
            have hmul : 2 * Nat.factorial (d' + 4) < (d' + 6) * (d' + 5) * Nat.factorial (d' + 4) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
            omega
  have heq : (k - 4) + 4 = k := by omega
  simpa only [heq] using hrec (k - 4)

private theorem half_mul_le_choose_two_add_half {k : Nat} (hk : 2 ≤ k) :
    (k / 2) * k ≤ Nat.choose k 2 + k / 2 := by
  rw [← ramseyNumVars_eq_choose]
  dsimp only [ramseyNumVars]
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hdiv1 : (2 * m) / 2 = m := by omega
    have hprod : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    rw [hdiv1, hprod, Nat.mul_div_right _ (by decide)]
    have hexp : m * (2 * m - 1) + m = m * (2 * m) := by
      zify [show 1 ≤ 2 * m by omega]
      ring
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hdiv1 : (2 * m + 1) / 2 = m := by omega
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    have hprod : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
    rw [hdiv1, hsub, hprod, Nat.mul_div_right _ (by decide)]
    nlinarith

/-- **Erdős (1947) Half-Exponent Bound (`erdos_count_lt_of_le_two_pow_half`):**
For every `k ≥ 4` and `N ≤ 2 ^ (k / 2)`, `2 * Nat.choose N k < 2 ^ (Nat.choose k 2)`. -/
theorem erdos_count_lt_of_le_two_pow_half {k N : Nat} (hk : 4 ≤ k) (hN : N ≤ 2 ^ (k / 2)) :
    2 * Nat.choose N k < 2 ^ (Nat.choose k 2) := by
  by_cases hlt : N < k
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.mul_zero]
    exact Nat.two_pow_pos _
  · have hkN : k ≤ N := Nat.le_of_not_lt hlt
    have hposC : 0 < Nat.choose N k := Nat.choose_pos hkN
    have hfact := two_mul_two_pow_half_lt_factorial k hk
    have h1 : (2 * 2 ^ (k / 2)) * Nat.choose N k < Nat.factorial k * Nat.choose N k :=
      Nat.mul_lt_mul_of_pos_right hfact hposC
    have h2 : Nat.factorial k * Nat.choose N k ≤ (2 ^ (k / 2)) ^ k :=
      Nat.le_trans (factorial_mul_choose_le_pow N k) (Nat.pow_le_pow_left hN k)
    have h3 : (2 ^ (k / 2)) ^ k ≤ 2 ^ (Nat.choose k 2) * 2 ^ (k / 2) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (half_mul_le_choose_two_add_half (by omega))
    have hmul : (2 * Nat.choose N k) * 2 ^ (k / 2) < 2 ^ (Nat.choose k 2) * 2 ^ (k / 2) := by
      calc (2 * Nat.choose N k) * 2 ^ (k / 2)
          = (2 * 2 ^ (k / 2)) * Nat.choose N k := by ring
        _ < Nat.factorial k * Nat.choose N k := h1
        _ ≤ 2 ^ (Nat.choose k 2) * 2 ^ (k / 2) := Nat.le_trans h2 h3
    exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Erdős (1947) Exponential Diagonal Satisfiability (`erdos_ramsey_sat_two_pow_half`):**
For every `k ≥ 4` and `N ≤ 2 ^ (k / 2)`, `diagRamseyCNF k N` is satisfiable. -/
theorem erdos_ramsey_sat_two_pow_half {k N : Nat} (hk : 4 ≤ k) (hN : N ≤ 2 ^ (k / 2)) :
    ∃ σ : Assignment (ramseyNumVars N), (diagRamseyCNF k N).eval σ = true :=
  erdos_ramsey_sat_of_count_lt (erdos_count_lt_of_le_two_pow_half hk hN)

/-- **Erdős (1947) Counting Lower Bound (`erdos_ramsey_sat_below_exp`):**
For every `k ≥ 3` and `N ≤ 2 ^ ((k - 1) / 2)`, `2 * Nat.choose N k < 2 ^ (Nat.choose k 2)` and
`diagRamseyCNF k N` is satisfiable (`0` `Classical.choice`, `0` `MeasureTheory`). -/
theorem erdos_ramsey_sat_below_exp {k N : Nat} (hk : 3 ≤ k) (hN : N ≤ 2 ^ ((k - 1) / 2)) :
    2 * Nat.choose N k < 2 ^ (Nat.choose k 2) ∧
    ∃ σ : Assignment (ramseyNumVars N), (diagRamseyCNF k N).eval σ = true := by
  have hlt : 2 * Nat.choose N k < 2 ^ (Nat.choose k 2) := by
    by_cases hk3 : k = 3
    · subst hk3
      have hN2 : N ≤ 2 := by simpa using hN
      rw [Nat.choose_eq_zero_of_lt (by omega : N < 3), Nat.mul_zero]
      exact Nat.two_pow_pos _
    · have hk4 : 4 ≤ k := by omega
      have hle : 2 ^ ((k - 1) / 2) ≤ 2 ^ (k / 2) :=
        Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (by omega))
      exact erdos_count_lt_of_le_two_pow_half hk4 (Nat.le_trans hN hle)
  exact ⟨hlt, erdos_ramsey_sat_of_count_lt hlt⟩

/-- Constructive `(s - 1)`-partite Turán edge assignment on `(s - 1) * (t - 1)` vertices: places
`true` edges between distinct blocks `u / (t - 1) ≠ v / (t - 1)` and `false` edges within each
block of size `t - 1`. -/
def turanAssign (s t : Nat) : Assignment (ramseyNumVars ((s - 1) * (t - 1))) :=
  fun e =>
    let p := (decodeEdgeVar e).1
    decide (p.1.val / (t - 1) ≠ p.2.val / (t - 1))

private theorem graphEdge_turanAssign {s t : Nat}
    (u v : Fin ((s - 1) * (t - 1))) (hne : u ≠ v) :
    graphEdge (turanAssign s t) u v = decide (u.val / (t - 1) ≠ v.val / (t - 1)) := by
  rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
  · rw [graphEdge_of_lt _ hlt]
    dsimp only [turanAssign]
    rw [decodeEdgeVar_edgeVar]
  · rw [graphEdge_symm, graphEdge_of_lt _ hgt]
    dsimp only [turanAssign]
    rw [decodeEdgeVar_edgeVar]
    by_cases hb : v.val / (t - 1) = u.val / (t - 1)
    · simp [hb]
    · have hb' : u.val / (t - 1) ≠ v.val / (t - 1) := Ne.symm hb
      simp [hb, hb']

/-- **Constructive Off-Diagonal Turán Satisfiability (`turan_off_diagonal_ramsey_sat`):**
For all `s, t ≥ 2`, `ramseyCNF s t ((s - 1) * (t - 1))` is satisfied by `turanAssign s t`,
witnessing `R(s, t) > (s - 1) * (t - 1)` constructively (and matching `R(2, t) = t` at `s = 2`). -/
theorem turan_off_diagonal_ramsey_sat {s t : Nat} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (ramseyCNF s t ((s - 1) * (t - 1))).eval (turanAssign s t) = true := by
  rw [eval_ramseyCNF_eq_true_finset_iff]
  have hs1 : 0 < s - 1 := by omega
  have ht1 : 0 < t - 1 := by omega
  constructor
  · rintro ⟨A, hAcard, hAhom⟩
    let blk : Fin ((s - 1) * (t - 1)) → Fin (s - 1) := fun u =>
      ⟨u.val / (t - 1), by
        have hu : u.val < (t - 1) * (s - 1) := Nat.mul_comm (s - 1) (t - 1) ▸ u.isLt
        exact Nat.div_lt_of_lt_mul hu⟩
    have hinj : Set.InjOn blk (A : Set (Fin ((s - 1) * (t - 1)))) := by
      intro u hu v hv heq
      by_contra hne
      have hedge := hAhom u hu v hv hne
      rw [graphEdge_turanAssign u v hne] at hedge
      have hdiv : u.val / (t - 1) = v.val / (t - 1) := congrArg Fin.val heq
      simp [hdiv] at hedge
    have hle : A.card ≤ s - 1 := by
      calc A.card = (A.image blk).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (s - 1))).card := Finset.card_le_univ _
        _ = s - 1 := Fintype.card_fin _
    omega
  · rintro ⟨B, hBcard, hBhom⟩
    have hneB : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₀, hu₀⟩ := hneB
    let rem : Fin ((s - 1) * (t - 1)) → Fin (t - 1) := fun v =>
      ⟨v.val % (t - 1), Nat.mod_lt _ ht1⟩
    have hinj : Set.InjOn rem (B : Set (Fin ((s - 1) * (t - 1)))) := by
      intro u hu v hv heq
      have hsame_u : u.val / (t - 1) = u₀.val / (t - 1) := by
        by_cases hu0 : u = u₀
        · subst hu0; rfl
        · have hf := hBhom u hu u₀ hu₀ hu0
          rw [graphEdge_turanAssign u u₀ hu0, decide_eq_false_iff_not, Classical.not_not] at hf
          exact hf
      have hsame_v : v.val / (t - 1) = u₀.val / (t - 1) := by
        by_cases hv0 : v = u₀
        · subst hv0; rfl
        · have hf := hBhom v hv u₀ hu₀ hv0
          rw [graphEdge_turanAssign v u₀ hv0, decide_eq_false_iff_not, Classical.not_not] at hf
          exact hf
      have hmod : u.val % (t - 1) = v.val % (t - 1) := congrArg Fin.val heq
      apply Fin.ext
      have hdu := Nat.div_add_mod u.val (t - 1)
      have hdv := Nat.div_add_mod v.val (t - 1)
      rw [hsame_u, ← hsame_v, hmod] at hdu
      omega
    have hle : B.card ≤ t - 1 := by
      calc B.card = (B.image rem).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (t - 1))).card := Finset.card_le_univ _
        _ = t - 1 := Fintype.card_fin _
    omega

/-- Explicit pentagon (`C_5`) coloring on `5` vertices: edges `(0,1), (1,2), (2,3), (3,4), (0,4)`
are `true`, and chords are `false` (another `C_5`). -/
def pentagonAssign : Assignment (ramseyNumVars 5) :=
  fun e =>
    let p := (decodeEdgeVar e).1
    decide (p.2.val - p.1.val = 1 ∨ (p.1.val = 0 ∧ p.2.val = 4))

/-- **Exact `R(3, 3) = 6` Dichotomy (`ramsey_three_three_exact`):**
`diagRamseyCNF 3 5` is satisfied by the self-complementary 5-cycle `pentagonAssign`, whereas
`diagRamseyCNF 3 6` is unsatisfiable (`Nat.choose 4 2 = 6`). -/
theorem ramsey_three_three_exact :
    (diagRamseyCNF 3 5).eval pentagonAssign = true ∧
    (diagRamseyCNF 3 6).Unsatisfiable :=
  ⟨by decide, erdos_szekeres_ramsey_unsat (by decide) (by decide) (by decide)⟩

private def findUnsatFrom (s t bound : Nat) : Nat → Nat
  | 0 => bound
  | rem + 1 =>
      let n := bound - (rem + 1)
      if FiniteSearch.sat (CNF.toFormula (ramseyCNF s t n)) == false then
        n
      else
        findUnsatFrom s t bound rem

private theorem findUnsatFrom_spec {s t bound : Nat}
    (hbound : FiniteSearch.sat (CNF.toFormula (ramseyCNF s t bound)) = false) :
    ∀ rem : Nat, rem ≤ bound →
      let r := findUnsatFrom s t bound rem
      bound - rem ≤ r ∧ r ≤ bound ∧
      FiniteSearch.sat (CNF.toFormula (ramseyCNF s t r)) = false ∧
      ∀ m : Nat, bound - rem ≤ m → m < r →
        FiniteSearch.sat (CNF.toFormula (ramseyCNF s t m)) = true
  | 0, _ => by
      dsimp only [findUnsatFrom]
      exact ⟨by omega, Nat.le_refl _, hbound, fun _ h1 h2 => by omega⟩
  | rem + 1, hle => by
      dsimp only [findUnsatFrom]
      cases hsat : FiniteSearch.sat (CNF.toFormula (ramseyCNF s t (bound - (rem + 1)))) with
      | false =>
          simp only [hsat, beq_self_eq_true, ↓reduceIte]
          exact ⟨Nat.le_refl _, Nat.sub_le _ _, hsat, fun _ h1 h2 => by omega⟩
      | true =>
          simp only [hsat, Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hge, hleB, hunsat, hall⟩ := findUnsatFrom_spec hbound rem (by omega)
          refine ⟨by omega, hleB, hunsat, fun m hm1 hm2 => ?_⟩
          by_cases heq : m = bound - (rem + 1)
          · subst heq; exact hsat
          · exact hall m (by omega) hm2

/-- Computable exact off-diagonal Ramsey number `R(s, t)` for `s, t ≥ 2` (least `N` such that
`ramseyCNF s t N` is unsatisfiable; `0` outside `s, t ≥ 2`). -/
def ramseyNumber (s t : Nat) : Nat :=
  if _ : 2 ≤ s ∧ 2 ≤ t then
    let B := Nat.choose (s + t - 2) (s - 1)
    findUnsatFrom s t B B
  else
    0

/-- Computable exact diagonal Ramsey number `R(k, k) := ramseyNumber k k`. -/
abbrev diagRamseyNumber (k : Nat) : Nat :=
  ramseyNumber k k

/-- Monotonicity of `ramseyCNF` satisfiability under vertex restriction `N₁ ≤ N₂`. -/
theorem ramseyCNF_sat_of_le {s t N₁ N₂ : Nat} (hle : N₁ ≤ N₂)
    {σ : Assignment (ramseyNumVars N₂)} (hsat : (ramseyCNF s t N₂).eval σ = true) :
    ∃ σ₁ : Assignment (ramseyNumVars N₁), (ramseyCNF s t N₁).eval σ₁ = true := by
  let emb : Fin N₁ → Fin N₂ := fun u => ⟨u.val, Nat.lt_of_lt_of_le u.isLt hle⟩
  have hinj_emb : Function.Injective emb := fun a b (h : emb a = emb b) =>
    Fin.ext (congrArg (@Fin.val N₂) h)
  let σ₁ : Assignment (ramseyNumVars N₁) := fun e =>
    σ (edgeVar (emb (decodeEdgeVar e).1.1) (emb (decodeEdgeVar e).1.2) (decodeEdgeVar e).2)
  have hedge : ∀ (u v : Fin N₁) (hne : u ≠ v),
      graphEdge σ₁ u v = graphEdge σ (emb u) (emb v) := by
    intro u v hne
    rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
    · rw [graphEdge_of_lt σ₁ hlt, graphEdge_of_lt σ hlt]
      dsimp only [σ₁]
      congr 1
      have hd := decodeEdgeVar_edgeVar u v hlt
      apply Fin.ext
      change ramseyNumVars (emb (decodeEdgeVar (edgeVar u v hlt)).1.2).val +
        (emb (decodeEdgeVar (edgeVar u v hlt)).1.1).val = ramseyNumVars v.val + u.val
      rw [hd]
    · rw [graphEdge_symm σ₁, graphEdge_symm σ, graphEdge_of_lt σ₁ hgt, graphEdge_of_lt σ hgt]
      dsimp only [σ₁]
      congr 1
      have hd := decodeEdgeVar_edgeVar v u hgt
      apply Fin.ext
      change ramseyNumVars (emb (decodeEdgeVar (edgeVar v u hgt)).1.2).val +
        (emb (decodeEdgeVar (edgeVar v u hgt)).1.1).val = ramseyNumVars u.val + v.val
      rw [hd]
  obtain ⟨hnoC, hnoI⟩ := (eval_ramseyCNF_eq_true_iff σ).mp hsat
  refine ⟨σ₁, (eval_ramseyCNF_eq_true_iff σ₁).mpr ⟨?_, ?_⟩⟩
  · rintro ⟨S, hSl, hSnd, hSh⟩
    refine hnoC ⟨S.map emb, by simp [hSl], List.Nodup.map hinj_emb hSnd, fun u' hu' v' hv' hne => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    have hne' : u ≠ v := fun he => hne (by subst he; rfl)
    rw [← hedge u v hne']
    exact hSh u hu v hv hne'
  · rintro ⟨T, hTl, hTnd, hTh⟩
    refine hnoI ⟨T.map emb, by simp [hTl], List.Nodup.map hinj_emb hTnd, fun u' hu' v' hv' hne => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    have hne' : u ≠ v := fun he => hne (by subst he; rfl)
    rw [← hedge u v hne']
    exact hTh u hu v hv hne'

/-- **Exact Specification of `ramseyNumber s t` (`ramseyNumber_spec`):**
For all `s, t ≥ 2`, setting `R := ramseyNumber s t`:
1. `(s - 1) * (t - 1) < R` and `R ≤ Nat.choose (s + t - 2) (s - 1)`,
2. `(ramseyCNF s t R).Unsatisfiable`, and
3. for every `m < R` (in particular `m = R - 1`), `ramseyCNF s t m` is satisfiable (`0` choice). -/
theorem ramseyNumber_spec {s t : Nat} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (s - 1) * (t - 1) < ramseyNumber s t ∧
    ramseyNumber s t ≤ Nat.choose (s + t - 2) (s - 1) ∧
    (ramseyCNF s t (ramseyNumber s t)).Unsatisfiable ∧
    ∀ m < ramseyNumber s t, ∃ σ : Assignment (ramseyNumVars m), (ramseyCNF s t m).eval σ = true := by
  let B := Nat.choose (s + t - 2) (s - 1)
  have hB_unsat : FiniteSearch.sat (CNF.toFormula (ramseyCNF s t B)) = false :=
    (CNF.unsat_iff_sat_false _).mp (erdos_szekeres_ramsey_unsat hs ht (Nat.le_refl B))
  have hR_eq : ramseyNumber s t = findUnsatFrom s t B B := by
    simp [ramseyNumber, hs, ht, B]
  obtain ⟨_, hleB, hunsatR, hallR⟩ := findUnsatFrom_spec hB_unsat B (Nat.le_refl B)
  rw [Nat.sub_self] at hallR
  rw [← hR_eq] at hleB hunsatR hallR
  have hunsat : (ramseyCNF s t (ramseyNumber s t)).Unsatisfiable :=
    (CNF.unsat_iff_sat_false _).mpr hunsatR
  have hsat_below : ∀ m < ramseyNumber s t,
      ∃ σ : Assignment (ramseyNumVars m), (ramseyCNF s t m).eval σ = true := by
    intro m hm
    obtain ⟨σ, hσ⟩ := (FiniteSearch.sat_iff_satisfiable _).mp (hallR m (Nat.zero_le m) hm)
    rw [CNF.eval_toFormula] at hσ
    exact ⟨σ, hσ⟩
  have hgt : (s - 1) * (t - 1) < ramseyNumber s t := by
    by_contra hle
    obtain ⟨σ₀, hσ₀⟩ := ramseyCNF_sat_of_le (by omega : ramseyNumber s t ≤ (s - 1) * (t - 1))
      (turan_off_diagonal_ramsey_sat hs ht)
    exact Bool.false_ne_true ((hunsat σ₀).symm.trans hσ₀)
  exact ⟨hgt, hleB, hunsat, hsat_below⟩

/-- **Exact Diagonal Exponential Sandwich on `diagRamseyNumber k` (`diagRamseyNumber_bounds`):**
For every `k ≥ 4`:
`2 ^ (k / 2) < diagRamseyNumber k ≤ Nat.choose (2 * k - 2) (k - 1) ≤ 4 ^ (k - 1) ≤ 4 ^ k`,
`(diagRamseyCNF k (diagRamseyNumber k)).Unsatisfiable`, and
`∃ σ, (diagRamseyCNF k (diagRamseyNumber k - 1)).eval σ = true`. -/
theorem diagRamseyNumber_bounds {k : Nat} (hk : 4 ≤ k) :
    2 ^ (k / 2) < diagRamseyNumber k ∧
    diagRamseyNumber k ≤ Nat.choose (2 * k - 2) (k - 1) ∧
    Nat.choose (2 * k - 2) (k - 1) ≤ 4 ^ (k - 1) ∧
    4 ^ (k - 1) ≤ 4 ^ k ∧
    (diagRamseyCNF k (diagRamseyNumber k)).Unsatisfiable ∧
    ∃ σ : Assignment (ramseyNumVars (diagRamseyNumber k - 1)),
      (diagRamseyCNF k (diagRamseyNumber k - 1)).eval σ = true := by
  obtain ⟨_, hleB, hunsat, hbelow⟩ := ramseyNumber_spec (s := k) (t := k) (by omega) (by omega)
  dsimp only [diagRamseyNumber] at *
  have hgt_exp : 2 ^ (k / 2) < ramseyNumber k k := by
    by_contra hle
    obtain ⟨σ, hσ⟩ := erdos_ramsey_sat_two_pow_half hk (Nat.le_refl _)
    obtain ⟨σ', hσ'⟩ := ramseyCNF_sat_of_le (by omega : ramseyNumber k k ≤ 2 ^ (k / 2)) hσ
    exact Bool.false_ne_true ((hunsat σ').symm.trans hσ')
  have h2k : k + k - 2 = 2 * k - 2 := by omega
  rw [h2k] at hleB
  have hbin4 : Nat.choose (2 * k - 2) (k - 1) ≤ 4 ^ (k - 1) := by
    have heq : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [heq, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    exact choose_le_two_pow (2 * (k - 1)) (k - 1)
  have h4le : 4 ^ (k - 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < ramseyNumber k k := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_exp
  exact ⟨hgt_exp, hleB, hbin4, h4le, hunsat, hbelow (ramseyNumber k k - 1) (by omega)⟩

end PNP.PropositionalRamseyCore
