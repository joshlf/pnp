/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MakinoOno12ModelAlgsCore

/-!
# Complexity Reductions, Linear-Time Envelope Deduction, and Synthesis Atlas

This final module completes the zero-Mathlib (`ml = 0`) formalization of Kazuhisa Makino and
Hirotaka Ono, *"Deductive Inference for the Interiors and Exteriors of Horn Theories"*, *ACM
Transactions on Computational Logic* **13**(3), Article 23, pp. 1–16 (Aug 2012,
`doi:10.1145/2287718.2287723`; `arXiv:0903.0422v1`), building directly over
`PNP.MakinoOno12ModelAlgsCore`.

## Main Components

1. **Linear-Time Model-Based Envelope Deduction (`Theorem 20`, Section 1):**
   - `algEnvelopeCharset` decides `σ_α(clAndList C)_e ⊨ c` in `≤ (|C| + 1) * (|c| + 2)` steps.
2. **Graph Primitives and Formula-Based Hardness (`Theorem 8`, `Theorem 21`, Section 2):**
   - `SimpleGraph`, `IsIndepSet`, `IsVertexCover`; co-NP membership (`verifyThm8`) and
     Independent Set reduction (`reduceThm8CNF`, `reduceThm8Clause`) for **Theorem 8**.
   - Repaired Carathéodory `≤ max 1 n`-pair co-NP witness verifier (`verifyThm21`, handling
     `v = 1^n` and `mod(Γ) = ∅`) and negative-theory reduction for **Theorem 21**.
3. **Model-Based Hardness (`Theorem 13`, `Corollary 14`, `Theorem 15`, Section 3):**
   - Exact irredundant `char*(Σ_G)` characterization (`v^{(i,j,l)}` is extreme iff
     `{i, l} ∉ E ∧ {j, l} ∉ E`), polynomial trace verifier via `alg2Verify`, and Independent Set
     reduction for **Theorem 13** and **Corollary 14**.
   - Subclause verifier (`verifyThm15` via `Lemma 3`, `Lemma 9`, and `Eq. (11)`) and Vertex Cover
     reduction with exact `1 ≤ k < n` guard and extreme generators `{m^{(v)}}` for **Theorem 15**.
4. **Figure 1 Dichotomy Synthesis, Examples 1–2, and Adversarial Witnesses (`Section 4`):**
   - Unified six-cell Figure 1 dichotomy theorem (`theorem_figure1_dichotomy`), Examples 1–2,
     Equation `(5)` strict inclusions, and kernel-checked (`decide`) counterexamples certifying
     every guarded boundary condition.
-/

namespace PNP.MakinoOno12

open PNP.BussK14

/-! ## Section 1: Linear-Time Model-Based Envelope Deduction (`Theorem 20`) -/

/-- Clocked linear-time **Theorem 20** loop scanning `C` once for **Lemma 19**. -/
def algEnvelopeCharsetLoop {n : Nat} (c : HClause n) (α : Nat) :
    List (BoolVec n) → Bool → BoolVec n → Bool × Nat
  | [], foundEq, cov => (!(foundEq && c.pos.all (fun j => cov j)), c.pos.length + 1)
  | v :: vs, foundEq, cov =>
    let d := c.neg.countP (fun i => !v i)
    let step := c.size + 2
    if d < α then (false, step)
    else if d = α then
      let (ok, st) := algEnvelopeCharsetLoop c α vs true (fun j => cov j || !v j); (ok, step + st)
    else
      let (ok, st) := algEnvelopeCharsetLoop c α vs foundEq cov; (ok, step + st)

/-- Clocked linear-time **Theorem 20** algorithm deciding `σ_α(clAndList C)_e ⊨ c`. -/
def algEnvelopeCharset {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) : Bool × Nat :=
  algEnvelopeCharsetLoop c α C false (allZeros n)

/-- **Theorem 20**: `algEnvelopeCharset C c α` decides `σ_α(clAndList C)_e ⊨ c` in linear time
`≤ (|C| + 1) * (|c| + 2)`. -/
theorem theorem20_algEnvelopeCharset {n : Nat} (C : List (BoolVec n)) {c : HClause n}
    (hcwf : c.WF) (α : Nat) :
    ((algEnvelopeCharset C c α).1 = true ↔
      entailsClause (hornEnvelope (exterior α (clAndList C))) c) ∧
    (algEnvelopeCharset C c α).2 ≤ (C.length + 1) * (c.size + 2) := by
  suffices hloop : ∀ (L : List (BoolVec n)) (foundEq : Bool) (cov : BoolVec n),
      ((algEnvelopeCharsetLoop c α L foundEq cov).1 = true ↔
        (∀ v ∈ L, α ≤ c.neg.countP (fun i => !v i)) ∧
        ((foundEq = true ∨ ∃ v ∈ L, c.neg.countP (fun i => !v i) = α) →
          ∃ j ∈ c.pos, cov j = false ∧ ∀ v ∈ L, c.neg.countP (fun i => !v i) = α → v j = true)) ∧
      (algEnvelopeCharsetLoop c α L foundEq cov).2 ≤ L.length * (c.size + 2) + c.pos.length + 1 by
    have h := hloop C false (allZeros n); rw [lemma19_charset C hcwf α]
    refine ⟨h.1.trans (by simp [allZeros]), ?_⟩
    have := h.2; dsimp only [algEnvelopeCharset, HClause.size] at this ⊢; rw [Nat.succ_mul]; omega
  intro L; induction L with
  | nil =>
    intro foundEq cov; dsimp only [algEnvelopeCharsetLoop]
    refine ⟨(not_found_all_iff c.pos foundEq cov).trans ?_, by simp⟩
    exact ⟨fun h => ⟨fun _ hm => absurd hm List.not_mem_nil, fun hor => by
        obtain ⟨j, hj, hcj⟩ := h (hor.resolve_right (by rintro ⟨_, hm, _⟩; exact List.not_mem_nil hm))
        exact ⟨j, hj, hcj, fun _ hm => absurd hm List.not_mem_nil⟩⟩,
      fun ⟨_, h2⟩ hf => by obtain ⟨j, hj, hcj, _⟩ := h2 (Or.inl hf); exact ⟨j, hj, hcj⟩⟩
  | cons v vs ih =>
    intro foundEq cov; dsimp only [algEnvelopeCharsetLoop]
    by_cases hlt : c.neg.countP (fun i => !v i) < α
    · rw [ite_true_of hlt]
      exact ⟨⟨fun h => by contradiction, fun ⟨h1, _⟩ => by have := h1 v (List.mem_cons_self ..); omega⟩,
        by dsimp only; rw [List.length_cons, Nat.add_mul vs.length 1, Nat.one_mul]; omega⟩
    · rw [ite_false_of hlt]
      by_cases heq : c.neg.countP (fun i => !v i) = α
      · rw [ite_true_of heq]; have hrec := ih true (fun j => cov j || !v j); dsimp only
        rcases hr : algEnvelopeCharsetLoop c α vs true (fun j => cov j || !v j) with ⟨ok, st⟩
        rw [hr] at hrec; dsimp only at hrec ⊢
        refine ⟨hrec.1.trans ?_,
          by have := hrec.2; rw [List.length_cons, Nat.add_mul vs.length 1, Nat.one_mul]; omega⟩
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun u hu => (List.mem_cons.mp hu).elim (fun h => by subst h; omega) (h1 u), fun _ => ?_⟩
          obtain ⟨j, hj, hcov', hjvs⟩ := h2 (Or.inl rfl)
          have ⟨hcj, hvj⟩ : cov j = false ∧ v j = true := by
            cases hc : cov j <;> cases hv : v j <;> simp [hc, hv] at hcov' ⊢
          exact ⟨j, hj, hcj, fun u hu hueq => (List.mem_cons.mp hu).elim (· ▸ hvj) (fun h => hjvs u h hueq)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun u hu => h1 u (List.mem_cons_of_mem _ hu), fun _ => ?_⟩
          obtain ⟨j, hj, hcj, hjall⟩ := h2 (Or.inr ⟨v, List.mem_cons_self .., heq⟩)
          exact ⟨j, hj, by simp [hcj, hjall v (List.mem_cons_self ..) heq],
            fun u hu => hjall u (List.mem_cons_of_mem _ hu)⟩
      · rw [ite_false_of heq]; have hrec := ih foundEq cov; dsimp only
        rcases hr : algEnvelopeCharsetLoop c α vs foundEq cov with ⟨ok, st⟩
        rw [hr] at hrec; dsimp only at hrec ⊢
        refine ⟨hrec.1.trans ?_,
          by have := hrec.2; rw [List.length_cons, Nat.add_mul vs.length 1, Nat.one_mul]; omega⟩
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun u hu => (List.mem_cons.mp hu).elim (fun h => by subst h; omega) (h1 u), fun hor => ?_⟩
          obtain ⟨j, hj, hcj, hjvs⟩ := h2 (hor.elim Or.inl fun ⟨u, hu, hueq⟩ =>
            (List.mem_cons.mp hu).elim (fun h => absurd (h ▸ hueq) heq) (fun h => Or.inr ⟨u, h, hueq⟩))
          exact ⟨j, hj, hcj, fun u hu hueq =>
            (List.mem_cons.mp hu).elim (fun h => absurd (h ▸ hueq) heq) (fun h => hjvs u h hueq)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun u hu => h1 u (List.mem_cons_of_mem _ hu), fun hor => ?_⟩
          obtain ⟨j, hj, hcj, hjall⟩ := h2 (hor.elim Or.inl fun ⟨u, hu, hueq⟩ =>
            Or.inr ⟨u, List.mem_cons_of_mem _ hu, hueq⟩)
          exact ⟨j, hj, hcj, fun u hu => hjall u (List.mem_cons_of_mem _ hu)⟩

/-! ## Section 2: Graph Primitives and Formula-Based Hardness (`Theorem 8`, `Theorem 21`) -/

/-- Simple undirected graph on `Fin n` given by a list `edges` of non-loop pairs `(u, v)` (`wf : u ≠ v`). -/
structure SimpleGraph (n : Nat) where
  edges : List (Fin n × Fin n)
  wf : ∀ e ∈ edges, e.1 ≠ e.2

/-- Undirected adjacency test on `SimpleGraph n`. -/
def SimpleGraph.hasEdge {n : Nat} (G : SimpleGraph n) (i j : Fin n) : Bool :=
  G.edges.any (fun e => (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i))

/-- Specification of `SimpleGraph.hasEdge`. -/
theorem SimpleGraph.hasEdge_eq_true_iff {n : Nat} (G : SimpleGraph n) (i j : Fin n) :
    G.hasEdge i j = true ↔ ∃ e ∈ G.edges, (e.1 = i ∧ e.2 = j) ∨ (e.1 = j ∧ e.2 = i) := by
  dsimp only [SimpleGraph.hasEdge]; rw [List.any_eq_true]
  refine ⟨fun ⟨e, he, hb⟩ => ⟨e, he, ?_⟩, fun ⟨e, he, h⟩ => ⟨e, he, ?_⟩⟩
  · rcases Bool.or_eq_true _ _ |>.mp hb with h1 | h2
    · obtain ⟨a, b⟩ := Bool.and_eq_true _ _ |>.mp h1; exact Or.inl ⟨beq_iff_eq.mp a, beq_iff_eq.mp b⟩
    · obtain ⟨a, b⟩ := Bool.and_eq_true _ _ |>.mp h2; exact Or.inr ⟨beq_iff_eq.mp a, beq_iff_eq.mp b⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Independent set predicate on `SimpleGraph n`. -/
def SimpleGraph.IsIndepSet {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ ∀ e ∈ G.edges, ¬(e.1 ∈ S ∧ e.2 ∈ S)

/-- Independent Set decision problem (`IS(G, k)`): existence of an independent set of size `≥ k`. -/
def SimpleGraph.HasIndepSet {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ S : List (Fin n), G.IsIndepSet S ∧ k ≤ S.length

/-- Vertex cover predicate on `SimpleGraph n`. -/
def SimpleGraph.IsVertexCover {n : Nat} (G : SimpleGraph n) (U : List (Fin n)) : Prop :=
  U.Nodup ∧ ∀ e ∈ G.edges, e.1 ∈ U ∨ e.2 ∈ U

/-- Vertex Cover decision problem (`VC(G, k)`): existence of a vertex cover of size `≤ k`. -/
def SimpleGraph.HasVertexCover {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ U : List (Fin n), G.IsVertexCover U ∧ U.length ≤ k

/-- Polynomial-time co-NP witness verifier for **Theorem 8** (`σ_α(Γ) ⊭ c`): checks `Γ(v) = 1`
and `countTrueLits c v ≤ α`. -/
def verifyThm8 {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat) (v : BoolVec n) : Bool × Nat :=
  (Γ.eval v && decide (countTrueLits c v ≤ α), Γ.normSize + Γ.length + c.size + 2)

/-- **Theorem 8 (co-NP membership)**: `σ_α(Γ) ⊭ c` iff some `v : BoolVec n` is accepted by
`verifyThm8 Γ c α` in linear time `‖Γ‖ + |Γ| + |c| + 2`. -/
theorem theorem8_coNP_membership {n : Nat} (Γ : CNF n) {c : HClause n} (hcwf : c.WF) (α : Nat) :
    ((∃ v : BoolVec n, (verifyThm8 Γ c α v).1 = true) ↔
      ¬ entailsClause (exterior α (modOf Γ)) c) ∧
    ∀ v, (verifyThm8 Γ c α v).2 ≤ Γ.normSize + Γ.length + c.size + 2 := by
  refine ⟨?_, fun _ => Nat.le_refl _⟩
  rw [exterior_entailsClause_iff hcwf]
  constructor
  · rintro ⟨v, hv⟩ hall
    obtain ⟨hΓ, hle⟩ := Bool.and_eq_true _ _ |>.mp hv
    have := hall v hΓ; have := of_decide_eq_true hle; omega
  · intro hnot
    have hex : ∃ v : BoolVec n, modOf Γ v ∧ countTrueLits c v ≤ α := by
      by_cases h : ∃ v : BoolVec n, modOf Γ v ∧ countTrueLits c v ≤ α
      · exact h
      · exfalso; apply hnot; intro v hv
        by_cases hlt : α < countTrueLits c v; · exact hlt
        · exact absurd ⟨v, hv, by omega⟩ h
    obtain ⟨v, hv, hle⟩ := hex
    exact ⟨v, Bool.and_eq_true _ _ |>.mpr ⟨hv, decide_eq_true hle⟩⟩

/-- Polynomial-time Karp reduction CNF `Γ_G` for **Theorem 8** and **Theorem 21** (purely negative
2-clauses `¬x_u ∨ ¬x_v` for each edge `(u, v) ∈ E`). -/
def reduceThm8CNF {n : Nat} (G : SimpleGraph n) : CNF n :=
  G.edges.map (fun e => ⟨[], [e.1, e.2]⟩)

/-- Query clause `c_G = ⋁_{i=0}^{n-1} ¬x_i` (`P(c_G) = ∅`) for **Theorem 8** and **Theorem 21**. -/
def reduceThm8Clause (n : Nat) : HClause n :=
  ⟨[], List.finRange n⟩

/-- Structural properties of `reduceThm8CNF G` and `reduceThm8Clause n` (well-formed, purely
negative, Horn, linear size). -/
theorem reduceThm8_wf {n : Nat} (G : SimpleGraph n) :
    (reduceThm8CNF G).WF ∧ (reduceThm8CNF G).IsNegative ∧ (reduceThm8CNF G).IsHorn ∧
    (reduceThm8CNF G).length = G.edges.length ∧
    (reduceThm8Clause n).WF ∧ (reduceThm8Clause n).pos = [] := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, List.length_map ..,
    ⟨List.nodup_nil, List.nodup_finRange n, fun _ h => absurd h List.not_mem_nil⟩, rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact ⟨List.nodup_nil, List.nodup_cons.mpr ⟨by simp [G.wf e he],
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩, fun _ h => absurd h List.not_mem_nil⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; simp [HClause.IsHorn]

/-- **Theorem 8 (co-NP hardness)**: for any graph `G` on `n` vertices and `k ≤ n`,
`IS(G, k)` reduces to `σ_{n - k}(Γ_G) ⊭ c_G` with purely negative Horn `Γ_G` and `P(c_G) = ∅`. -/
theorem theorem8_coNP_hardness {n : Nat} (G : SimpleGraph n) {k : Nat} (hk : k ≤ n) :
    G.HasIndepSet k ↔
      ¬ entailsClause (exterior (n - k) (modOf (reduceThm8CNF G))) (reduceThm8Clause n) := by
  rw [← (theorem8_coNP_membership (reduceThm8CNF G) (reduceThm8_wf G).2.2.2.2.1 (n - k)).1]
  constructor
  · rintro ⟨S, ⟨hSnd, hSind⟩, hSk⟩
    let v : BoolVec n := fun i => S.contains i
    refine ⟨v, Bool.and_eq_true _ _ |>.mpr ⟨?_, decide_eq_true ?_⟩⟩
    · dsimp only [CNF.eval]; refine List.all_eq_true.mpr fun d hd => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      have hne := hSind e he
      by_cases h1 : e.1 ∈ S
      · have h2 : e.2 ∉ S := fun h => hne ⟨h1, h⟩
        exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨e.2, by simp, by
          dsimp only [v]; cases hc : S.contains e.2; rfl; exact absurd (contains_true_iff_mem.mp hc) h2⟩)
      · exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨e.1, by simp, by
          dsimp only [v]; cases hc : S.contains e.1; rfl; exact absurd (contains_true_iff_mem.mp hc) h1⟩)
    · dsimp only [countTrueLits, reduceThm8Clause]
      have hcomp := countP_add_compl v (List.finRange n)
      have hon : (List.finRange n).countP v = S.length := countFin_contains_nodup hSnd
      simp only [List.countP_nil, Nat.zero_add, List.length_finRange] at hcomp ⊢; omega
  · rintro ⟨v, hv⟩
    obtain ⟨hΓ, hle⟩ := Bool.and_eq_true _ _ |>.mp hv
    have hcnt := of_decide_eq_true hle
    let S := (List.finRange n).filter (fun i => v i)
    have hcomp := countP_add_compl v (List.finRange n)
    dsimp only [countTrueLits, reduceThm8Clause] at hcnt
    simp only [List.countP_nil, Nat.zero_add, List.length_finRange] at hcomp hcnt
    have hSlen : S.length = (List.finRange n).countP v := by
      dsimp only [S]; rw [← List.countP_eq_length_filter]
    refine ⟨S, ⟨(List.nodup_finRange n).filter _, fun e he ⟨h1, h2⟩ => ?_⟩, by omega⟩
    have hv1 : v e.1 = true := (List.mem_filter.mp h1).2
    have hv2 : v e.2 = true := (List.mem_filter.mp h2).2
    have hsat := List.all_eq_true.mp hΓ ⟨[], [e.1, e.2]⟩ (List.mem_map.mpr ⟨e, he, rfl⟩)
    rcases HClause.eval_eq_true_iff.mp hsat with ⟨_, h, _⟩ | ⟨i, hi, hvi⟩
    · exact List.not_mem_nil h
    · rcases List.mem_cons.mp hi with rfl | hi'
      · rw [hv1] at hvi; contradiction
      · rcases List.mem_cons.mp hi' with rfl | hi''
        · rw [hv2] at hvi; contradiction
        · exact absurd hi'' List.not_mem_nil

/-- Repaired polynomial-time co-NP witness verifier for **Theorem 21** (`σ_α(Γ)_e ⊭ c`): verifies
a nonempty list of `≤ max 1 n` pairs `(u_i, w_i)` with `w_i ⊨ Γ`, `d_H(u_i, w_i) ≤ α`, and
`c(⋀_i u_i) = 0` (covering both `v = 1^n` and `mod(Γ) = ∅`). -/
def verifyThm21 {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat)
    (pairs : List (BoolVec n × BoolVec n)) : Bool × Nat :=
  let ok := !pairs.isEmpty && decide (pairs.length ≤ max 1 n) &&
    pairs.all (fun p => Γ.eval p.2 && decide (hammingDist p.1 p.2 ≤ α)) &&
    !c.eval (vecAndList (pairs.map Prod.fst))
  (ok, pairs.length * (Γ.normSize + Γ.length + n + 2) + c.size + 2)

/-- **Theorem 21 (repaired co-NP membership)**: `σ_α(Γ)_e ⊭ c` iff some list of `1 ≤ |L| ≤ max 1 n`
pairs is accepted by `verifyThm21 Γ c α` in polynomial time. -/
theorem theorem21_coNP_membership {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat) :
    ((∃ pairs : List (BoolVec n × BoolVec n), (verifyThm21 Γ c α pairs).1 = true) ↔
      ¬ entailsClause (hornEnvelope (exterior α (modOf Γ))) c) ∧
    ∀ pairs, (verifyThm21 Γ c α pairs).2 ≤ pairs.length * (Γ.normSize + Γ.length + n + 2) + c.size + 2 := by
  refine ⟨?_, fun _ => Nat.le_refl _⟩
  constructor
  · rintro ⟨pairs, hok⟩ hent
    dsimp only [verifyThm21] at hok
    obtain ⟨h123, hcf⟩ := Bool.and_eq_true _ _ |>.mp hok
    obtain ⟨h12, hall⟩ := Bool.and_eq_true _ _ |>.mp h123
    obtain ⟨hne_b, _⟩ := Bool.and_eq_true _ _ |>.mp h12
    have hne : pairs ≠ [] := List.isEmpty_eq_false_iff.mp (by cases h : pairs.isEmpty; rfl; simp [h] at hne_b)
    have hcf' : c.eval (vecAndList (pairs.map Prod.fst)) = false := by
      cases h : c.eval (vecAndList (pairs.map Prod.fst)); rfl; simp [h] at hcf
    have hmem : hornEnvelope (exterior α (modOf Γ)) (vecAndList (pairs.map Prod.fst)) :=
      ⟨pairs.map Prod.fst, by cases pairs with | nil => exact absurd rfl hne | cons _ _ => simp,
       fun u hu => by
         obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
         obtain ⟨hΓ, hd⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall p hp)
         exact ⟨p.2, of_decide_eq_true hd, hΓ⟩, rfl⟩
    have ht : c.eval (vecAndList (pairs.map Prod.fst)) = true := hent _ hmem
    rw [hcf'] at ht; contradiction
  · intro hnot
    have hex : ∃ v : BoolVec n, hornEnvelope (exterior α (modOf Γ)) v ∧ c.eval v = false := by
      by_cases h : ∃ v : BoolVec n, hornEnvelope (exterior α (modOf Γ)) v ∧ c.eval v = false
      · exact h
      · exfalso; apply hnot; intro v hv; dsimp only [modOfClause]
        cases hc : c.eval v; exact absurd ⟨v, hv, hc⟩ h; rfl
    obtain ⟨v, hv, hcf⟩ := hex
    obtain ⟨L, hL1, hLmax, hLext, hLmeet⟩ := clAnd_caratheodory hv
    have hbuild : ∀ (M : List (BoolVec n)), (∀ u ∈ M, exterior α (modOf Γ) u) →
        ∃ P : List (BoolVec n × BoolVec n), P.map Prod.fst = M ∧
          ∀ p ∈ P, Γ.eval p.2 = true ∧ hammingDist p.1 p.2 ≤ α := by
      intro M; induction M with
      | nil => intro _; exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
      | cons u us ih =>
        intro hM
        obtain ⟨w, hduw, hwΓ⟩ := hM u (List.mem_cons_self ..)
        obtain ⟨P, hPmap, hPok⟩ := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
        exact ⟨(u, w) :: P, by simp [hPmap], fun p hp =>
          (List.mem_cons.mp hp).elim (· ▸ ⟨hwΓ, hduw⟩) (hPok p)⟩
    obtain ⟨pairs, hpmap, hpok⟩ := hbuild L hLext
    have hplen : pairs.length = L.length := by rw [← hpmap, List.length_map]
    refine ⟨pairs, ?_⟩; dsimp only [verifyThm21]
    have hne : pairs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
      cases pairs with | nil => simp at hplen; omega | cons _ _ => simp)
    rw [hne, Bool.not_false, Bool.true_and, decide_eq_true (by omega), Bool.true_and,
      List.all_eq_true.mpr (fun p hp => Bool.and_eq_true _ _ |>.mpr ⟨(hpok p hp).1, decide_eq_true (hpok p hp).2⟩),
      Bool.true_and, hpmap, hLmeet, hcf]; rfl

/-- **Theorem 21 (co-NP hardness)**: for any graph `G` on `n` vertices and `k ≤ n`, `IS(G, k)`
reduces to `σ_{n - k}(Γ_G)_e ⊭ c_G` via the same negative Horn theory as **Theorem 8**. -/
theorem theorem21_coNP_hardness {n : Nat} (G : SimpleGraph n) {k : Nat} (hk : k ≤ n) :
    G.HasIndepSet k ↔
      ¬ entailsClause (hornEnvelope (exterior (n - k) (modOf (reduceThm8CNF G))))
          (reduceThm8Clause n) := by
  have heq : entailsClause (hornEnvelope (exterior (n - k) (modOf (reduceThm8CNF G)))) (reduceThm8Clause n) ↔
      entailsClause (exterior (n - k) (modOf (reduceThm8CNF G))) (reduceThm8Clause n) :=
    ⟨fun h v hv => h v ((hornEnvelope_exterior_of_negative (n - k) (reduceThm8_wf G).2.1 v).mpr hv),
     fun h v hv => h v ((hornEnvelope_exterior_of_negative (n - k) (reduceThm8_wf G).2.1 v).mp hv)⟩
  rw [heq]; exact theorem8_coNP_hardness G hk

/-! ## Section 3: Model-Based Hardness (`Theorem 13`, `Corollary 14`, `Theorem 15`) -/

/-- Two-zero vector `v^{(i, j)}` (`OFF(v^{(i, j)}) = {i, j}`) used in **Theorem 13**. -/
def thm13Vec2 {n : Nat} (i j : Fin n) : BoolVec n :=
  fun t => !(decide (t = i) || decide (t = j))

/-- Three-zero vector `v^{(i, j, l)}` (`OFF(v^{(i, j, l)}) = {i, j, l}`) used in **Theorem 13**. -/
def thm13Vec3 {n : Nat} (i j l : Fin n) : BoolVec n :=
  fun t => !(decide (t = i) || decide (t = j) || decide (t = l))

/-- Irredundant characteristic set `char*(Σ_G)` for **Theorem 13**: retains `v^{(i,j)}` for every
edge `{i, j} ∈ E` and `v^{(i,j,l)}` iff `{i, l} ∉ E ∧ {j, l} ∉ E`. -/
def thm13GenC {n : Nat} (G : SimpleGraph n) : List (BoolVec n) :=
  G.edges.map (fun e => thm13Vec2 e.1 e.2) ++
  G.edges.flatMap (fun e =>
    ((List.finRange n).filter (fun l =>
      l != e.1 && l != e.2 && !G.hasEdge e.1 l && !G.hasEdge e.2 l)).map
      (fun l => thm13Vec3 e.1 e.2 l))

/-- Exact model characterization of `Σ_G`: `w ∈ clAndList (thm13GenC G)` iff `OFF(w)` contains
at least one edge of `G`. -/
theorem clAndList_thm13GenC_iff {n : Nat} (G : SimpleGraph n) (w : BoolVec n) :
    clAndList (thm13GenC G) w ↔ ∃ e ∈ G.edges, w e.1 = false ∧ w e.2 = false := by
  constructor
  · rintro ⟨L, hLne, hLC, rfl⟩
    cases L with
    | nil => exact absurd rfl hLne
    | cons u us =>
      have hu : u ∈ thm13GenC G := hLC u (List.mem_cons_self ..)
      have hedge : ∃ e ∈ G.edges, u e.1 = false ∧ u e.2 = false := by
        rcases List.mem_append.mp hu with h2 | h3
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
          exact ⟨e, he, by simp [thm13Vec2], by simp [thm13Vec2]⟩
        · obtain ⟨e, he, hl⟩ := List.mem_flatMap.mp h3
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
          exact ⟨e, he, by simp [thm13Vec3], by simp [thm13Vec3]⟩
      obtain ⟨e, he, hu1, hu2⟩ := hedge
      exact ⟨e, he, vecAndList_eval_false_iff.mpr ⟨u, List.mem_cons_self .., hu1⟩,
        vecAndList_eval_false_iff.mpr ⟨u, List.mem_cons_self .., hu2⟩⟩
  · rintro ⟨e, he, hw1, hw2⟩
    have hmem2 : ∀ a b, G.hasEdge a b = true → thm13Vec2 a b ∈ thm13GenC G := fun a b hab => by
      obtain ⟨e', he', hor⟩ := (G.hasEdge_eq_true_iff a b).mp hab
      have heq : thm13Vec2 a b = thm13Vec2 e'.1 e'.2 := funext fun t => by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · rfl
        · dsimp only [thm13Vec2]; rw [Bool.or_comm]
      rw [heq]; exact List.mem_append_left _ (List.mem_map.mpr ⟨e', he', rfl⟩)
    let extra := (List.finRange n).filter (fun l => !w l && l != e.1 && l != e.2)
    let pick : Fin n → BoolVec n := fun l =>
      if G.hasEdge e.1 l then thm13Vec2 e.1 l
      else if G.hasEdge e.2 l then thm13Vec2 e.2 l
      else thm13Vec3 e.1 e.2 l
    let L := thm13Vec2 e.1 e.2 :: extra.map pick
    refine ⟨L, by simp [L], fun u hu => ?_, funext fun t => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hum
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hum
        obtain ⟨h12, hne2⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hl).2
        obtain ⟨_, hne1⟩ := Bool.and_eq_true _ _ |>.mp h12
        dsimp only [pick]
        cases h1 : G.hasEdge e.1 l
        · rw [ite_false_of Bool.false_ne_true]
          cases h2 : G.hasEdge e.2 l
          · rw [ite_false_of Bool.false_ne_true]
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨l, ?_, rfl⟩⟩)
            exact List.mem_filter.mpr ⟨List.mem_finRange l, by rw [hne1, hne2, h1, h2]; rfl⟩
          · rw [ite_true_of rfl]; exact hmem2 e.2 l h2
        · rw [ite_true_of rfl]; exact hmem2 e.1 l h1
    · cases hwt : w t
      · by_cases ht1 : t = e.1
        · subst ht1; exact vecAndList_eval_false_iff.mpr ⟨thm13Vec2 e.1 e.2, List.mem_cons_self .., by simp [thm13Vec2]⟩
        · by_cases ht2 : t = e.2
          · subst ht2
            exact vecAndList_eval_false_iff.mpr ⟨thm13Vec2 e.1 e.2, List.mem_cons_self .., by simp [thm13Vec2]⟩
          · have hte : t ∈ extra := List.mem_filter.mpr ⟨List.mem_finRange t, by
              rw [hwt, Bool.not_false, Bool.true_and, bne_iff_ne.mpr ht1, bne_iff_ne.mpr ht2]; rfl⟩
            refine vecAndList_eval_false_iff.mpr ⟨pick t, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, hte, rfl⟩), ?_⟩
            dsimp only [pick]
            cases G.hasEdge e.1 t
            · cases G.hasEdge e.2 t <;> simp [thm13Vec2, thm13Vec3]
            · simp [thm13Vec2]
      · refine vecAndList_eval_true_iff.mpr fun u hu => ?_
        have hne1 : t ≠ e.1 := fun h => by rw [h, hw1] at hwt; contradiction
        have hne2 : t ≠ e.2 := fun h => by rw [h, hw2] at hwt; contradiction
        rcases List.mem_cons.mp hu with rfl | hum
        · simp [thm13Vec2, hne1, hne2]
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hum
          have hwl : w l = false := by
            have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hl).2).1).1
            cases h : w l; rfl; simp [h] at h1
          have htl : t ≠ l := fun h => by rw [h, hwl] at hwt; contradiction
          dsimp only [pick]
          cases G.hasEdge e.1 l
          · cases G.hasEdge e.2 l <;> simp [thm13Vec2, thm13Vec3, hne1, hne2, htl]
          · simp [thm13Vec2, hne1, htl]

/-- Every two-zero generator `v^{(e.1, e.2)}` (`e ∈ E`) is strictly extreme in `clAndList (thm13GenC G)`. -/
theorem thm13Vec2_isExtreme {n : Nat} (G : SimpleGraph n) {e : Fin n × Fin n} (he : e ∈ G.edges) :
    isExtreme (clAndList (thm13GenC G)) (thm13Vec2 e.1 e.2) := by
  refine ⟨(clAndList_thm13GenC_iff G _).mpr ⟨e, he, by simp [thm13Vec2], by simp [thm13Vec2]⟩, ?_⟩
  rintro ⟨L, hLne, hL, hmeet⟩
  cases L with
  | nil => exact absurd rfl hLne
  | cons u _ =>
    obtain ⟨huM, hune⟩ := hL u (List.mem_cons_self ..)
    obtain ⟨e', he', hu1, hu2⟩ := (clAndList_thm13GenC_iff G u).mp huM
    have hle : vecLe (thm13Vec2 e.1 e.2) u := by rw [← hmeet]; exact vecAndList_le_of_mem (List.mem_cons_self ..)
    have h1 : e'.1 = e.1 ∨ e'.1 = e.2 := by
      by_cases h : e'.1 = e.1 ∨ e'.1 = e.2; · exact h
      · exfalso; have hnot1 : e'.1 ≠ e.1 := fun ha => h (Or.inl ha)
        have hnot2 : e'.1 ≠ e.2 := fun hb => h (Or.inr hb)
        have ht := hle e'.1 (by simp [thm13Vec2, hnot1, hnot2]); rw [hu1] at ht; contradiction
    have h2 : e'.2 = e.1 ∨ e'.2 = e.2 := by
      by_cases h : e'.2 = e.1 ∨ e'.2 = e.2; · exact h
      · exfalso; have hnot1 : e'.2 ≠ e.1 := fun ha => h (Or.inl ha)
        have hnot2 : e'.2 ≠ e.2 := fun hb => h (Or.inr hb)
        have ht := hle e'.2 (by simp [thm13Vec2, hnot1, hnot2]); rw [hu2] at ht; contradiction
    have heq : u = thm13Vec2 e.1 e.2 := funext fun t => by
      by_cases ht1 : t = e.1
      · subst ht1; have : e'.1 = e.1 ∨ e'.2 = e.1 := by
          rcases h1 with ha | ha <;> rcases h2 with hb | hb
          · exact Or.inl ha
          · exact Or.inl ha
          · exact Or.inr hb
          · exact absurd (ha.trans hb.symm) (G.wf e' he')
        rcases this with ha | hb
        · rw [← ha, hu1]; simp [thm13Vec2]
        · rw [← hb, hu2]; simp [thm13Vec2]
      · by_cases ht2 : t = e.2
        · subst ht2; have : e'.1 = e.2 ∨ e'.2 = e.2 := by
            rcases h1 with ha | ha <;> rcases h2 with hb | hb
            · exact absurd (ha.trans hb.symm) (G.wf e' he')
            · exact Or.inr hb
            · exact Or.inl ha
            · exact Or.inl ha
          rcases this with ha | hb
          · rw [← ha, hu1]; simp [thm13Vec2]
          · rw [← hb, hu2]; simp [thm13Vec2]
        · have ht := hle t (by simp [thm13Vec2, ht1, ht2]); rw [ht]; simp [thm13Vec2, ht1, ht2]
    exact hune heq

/-- **Exact irredundancy theorem for Theorem 13 (`char*(Σ_G)`)**: for any edge `e ∈ E` and
`l ∉ {e.1, e.2}`, `v^{(e.1, e.2, l)}` is extreme in `mod(Σ_G)` **if and only if** neither
`{e.1, l}` nor `{e.2, l}` is an edge of `G`. -/
theorem thm13Vec3_isExtreme_iff {n : Nat} (G : SimpleGraph n) {e : Fin n × Fin n} (he : e ∈ G.edges)
    {l : Fin n} (hl1 : l ≠ e.1) (hl2 : l ≠ e.2) :
    isExtreme (clAndList (thm13GenC G)) (thm13Vec3 e.1 e.2 l) ↔
      G.hasEdge e.1 l = false ∧ G.hasEdge e.2 l = false := by
  constructor
  · intro ⟨_, hnot⟩
    have hkill : ∀ a : Fin n, a = e.1 ∨ a = e.2 → G.hasEdge a l = false := fun a ha => by
      cases h : G.hasEdge a l; · rfl
      · exfalso; apply hnot
        have hm1 : clAndList (thm13GenC G) (thm13Vec2 e.1 e.2) :=
          (clAndList_thm13GenC_iff G _).mpr ⟨e, he, by simp [thm13Vec2], by simp [thm13Vec2]⟩
        obtain ⟨e', he', hor⟩ := (G.hasEdge_eq_true_iff a l).mp h
        have hm2 : clAndList (thm13GenC G) (thm13Vec2 a l) := (clAndList_thm13GenC_iff G _).mpr
          ⟨e', he', by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [thm13Vec2],
                    by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [thm13Vec2]⟩
        have hne1 : thm13Vec2 e.1 e.2 ≠ thm13Vec3 e.1 e.2 l := fun heq => by
          have := congrFun heq l; simp [thm13Vec2, thm13Vec3, hl1, hl2] at this
        have hne2 : thm13Vec2 a l ≠ thm13Vec3 e.1 e.2 l := fun heq => by
          rcases ha with ha | ha
          · have := congrFun heq e.2; rw [ha] at this; simp [thm13Vec2, thm13Vec3, (G.wf e he).symm, hl2.symm] at this
          · have := congrFun heq e.1; rw [ha] at this; simp [thm13Vec2, thm13Vec3, G.wf e he, hl1.symm] at this
        refine ⟨[thm13Vec2 e.1 e.2, thm13Vec2 a l], by simp, fun u hu => ?_, funext fun t => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨hm1, hne1⟩
          · rcases List.mem_cons.mp hu' with rfl | hu''
            · exact ⟨hm2, hne2⟩
            · exact absurd hu'' List.not_mem_nil
        · rcases ha with ha | ha <;> rw [ha] <;>
            by_cases h1 : t = e.1 <;> by_cases h2 : t = e.2 <;> by_cases h3 : t = l <;>
            simp [vecAndList, vecAnd, allOnes, thm13Vec2, thm13Vec3, h1, h2, h3]
    exact ⟨hkill e.1 (Or.inl rfl), hkill e.2 (Or.inr rfl)⟩
  · rintro ⟨hno1, hno2⟩
    refine ⟨(clAndList_thm13GenC_iff G _).mpr ⟨e, he, by simp [thm13Vec3], by simp [thm13Vec3]⟩, ?_⟩
    rintro ⟨L, hLne, hL, hmeet⟩
    have hul : ∀ u ∈ L, u l = true := fun u hu => by
      obtain ⟨huM, hune⟩ := hL u hu
      have hle : vecLe (thm13Vec3 e.1 e.2 l) u := by rw [← hmeet]; exact vecAndList_le_of_mem hu
      obtain ⟨e', he', hu1, hu2⟩ := (clAndList_thm13GenC_iff G u).mp huM
      have hmem3 : ∀ x : Fin n, u x = false → x = e.1 ∨ x = e.2 ∨ x = l := fun x hxf => by
        by_cases h : x = e.1 ∨ x = e.2 ∨ x = l; · exact h
        · exfalso; have ht := hle x (by simp [thm13Vec3, show x ≠ e.1 from fun a => h (Or.inl a),
            show x ≠ e.2 from fun a => h (Or.inr (Or.inl a)), show x ≠ l from fun a => h (Or.inr (Or.inr a))])
          rw [hxf] at ht; contradiction
      have hnotl : e'.1 ≠ l ∧ e'.2 ≠ l := by
        have hbad : ∀ x y, (x = e.1 ∨ x = e.2) → y = l → ¬(e'.1 = x ∧ e'.2 = y ∨ e'.1 = y ∧ e'.2 = x) := by
          intro x y hx hy hpair
          have hedge : G.hasEdge x l = true := (G.hasEdge_eq_true_iff x l).mpr ⟨e', he', hy ▸ hpair⟩
          rcases hx with rfl | rfl; rw [hno1] at hedge; contradiction; rw [hno2] at hedge; contradiction
        constructor
        · intro he1; rcases hmem3 e'.2 hu2 with h2 | h2 | h2
          · exact hbad e.1 l (Or.inl rfl) rfl (Or.inr ⟨he1, h2⟩)
          · exact hbad e.2 l (Or.inr rfl) rfl (Or.inr ⟨he1, h2⟩)
          · exact G.wf e' he' (he1.trans h2.symm)
        · intro he2; rcases hmem3 e'.1 hu1 with h1 | h1 | h1
          · exact hbad e.1 l (Or.inl rfl) rfl (Or.inl ⟨h1, he2⟩)
          · exact hbad e.2 l (Or.inr rfl) rfl (Or.inl ⟨h1, he2⟩)
          · exact G.wf e' he' (h1.trans he2.symm)
      have he12 : (e'.1 = e.1 ∧ e'.2 = e.2) ∨ (e'.1 = e.2 ∧ e'.2 = e.1) := by
        rcases hmem3 e'.1 hu1 with h1 | h1 | h1
        · rcases hmem3 e'.2 hu2 with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) (G.wf e' he')
          · exact Or.inl ⟨h1, h2⟩
          · exact absurd h2 hnotl.2
        · rcases hmem3 e'.2 hu2 with h2 | h2 | h2
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) (G.wf e' he')
          · exact absurd h2 hnotl.2
        · exact absurd h1 hnotl.1
      cases hul' : u l
      · exfalso; apply hune; funext t
        by_cases ht1 : t = e.1
        · subst ht1; rcases he12 with ⟨ha, _⟩ | ⟨_, hb⟩
          · rw [← ha, hu1]; simp [thm13Vec3]
          · rw [← hb, hu2]; simp [thm13Vec3]
        · by_cases ht2 : t = e.2
          · subst ht2; rcases he12 with ⟨_, hb⟩ | ⟨ha, _⟩
            · rw [← hb, hu2]; simp [thm13Vec3]
            · rw [← ha, hu1]; simp [thm13Vec3]
          · by_cases htl : t = l
            · subst htl; rw [hul']; simp [thm13Vec3]
            · rw [hle t (by simp [thm13Vec3, ht1, ht2, htl])]; simp [thm13Vec3, ht1, ht2, htl]
      · rfl
    have hlt : vecAndList L l = true := vecAndList_eval_true_iff.mpr hul
    rw [hmeet] at hlt; simp [thm13Vec3] at hlt

/-- Every vector in `thm13GenC G` is strictly extreme in `clAndList (thm13GenC G)`. -/
theorem thm13GenC_all_extreme {n : Nat} (G : SimpleGraph n) :
    ∀ v ∈ thm13GenC G, isExtreme (clAndList (thm13GenC G)) v := fun v hv => by
  rcases List.mem_append.mp hv with h2 | h3
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2; exact thm13Vec2_isExtreme G he
  · obtain ⟨e, he, hl⟩ := List.mem_flatMap.mp h3
    obtain ⟨l, hlf, rfl⟩ := List.mem_map.mp hl
    obtain ⟨h123, hno2⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hlf).2
    obtain ⟨h12, hno1⟩ := Bool.and_eq_true _ _ |>.mp h123
    obtain ⟨hne1, hne2⟩ := Bool.and_eq_true _ _ |>.mp h12
    exact (thm13Vec3_isExtreme_iff G he (bne_iff_ne.mp hne1) (bne_iff_ne.mp hne2)).mpr
      ⟨by cases h : G.hasEdge e.1 l; rfl; simp [h] at hno1,
       by cases h : G.hasEdge e.2 l; rfl; simp [h] at hno2⟩

/-- **Theorem 13** (model-based interior consistency is co-NP-complete): (1) polynomial-time
inconsistency verification via `alg2Verify` on `c = ∅` with `≤ n + 1` vectors; (2) Independent
Set Karp reduction onto irredundant `char*(Σ_G)` (`k < n`, so `α = n - k ≥ 1`). -/
theorem theorem13_coNP_complete {n : Nat} :
    (∀ (C : List (BoolVec n)) (α : Nat),
      ((∃ tr : List (BoolVec n), tr.length ≤ n + 1 ∧ (alg2Verify C ⟨[], []⟩ α tr).1 = true) ↔
        ¬ ∃ v : BoolVec n, interior α (clAndList C) v) ∧
      ∀ tr, (alg2Verify C ⟨[], []⟩ α tr).2 ≤ tr.length * (n * C.length + 3 * n + 2) + 1) ∧
    (∀ (G : SimpleGraph n) {k : Nat}, k < n →
      (G.HasIndepSet k ↔ ¬ ∃ v : BoolVec n, interior (n - k) (clAndList (thm13GenC G)) v)) := by
  have hempty : ∀ (M : ModelSet n), entailsClause M ⟨[], []⟩ ↔ ¬ ∃ v, M v := fun M =>
    ⟨fun h ⟨v, hv⟩ => by have := h v hv; simp [modOfClause, HClause.eval] at this,
     fun h v hv => absurd ⟨v, hv⟩ h⟩
  constructor
  · intro C α
    have hwf : (⟨[], []⟩ : HClause n).WF := ⟨List.nodup_nil, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
    have hv := alg2Verify_spec C hwf α
    exact ⟨hv.1.trans (hempty _), hv.2⟩
  · intro G k hk
    have hdown : IsDownwardClosed (clAndList (thm13GenC G)) := fun v w hw hle => by
      obtain ⟨e, he, hw1, hw2⟩ := (clAndList_thm13GenC_iff G w).mp hw
      refine (clAndList_thm13GenC_iff G v).mpr ⟨e, he, ?_, ?_⟩
      · cases hv1 : v e.1; rfl; rw [hle e.1 hv1] at hw1; contradiction
      · cases hv2 : v e.2; rfl; rw [hle e.2 hv2] at hw2; contradiction
    rw [interior_consistent_iff_allZeros (n - k) hdown]
    constructor
    · rintro ⟨S, ⟨hSnd, hSind⟩, hSk⟩ h0
      let w : BoolVec n := fun i => !S.contains i
      have hdist : hammingDist (allZeros n) w ≤ n - k := by
        have hcomp := countP_add_compl (fun i => S.contains i) (List.finRange n)
        have hcon : hammingDist (allZeros n) w = (List.finRange n).countP (fun i => !S.contains i) :=
          countP_congr fun i _ => by simp [allZeros, w]
        have hon : (List.finRange n).countP (fun i => S.contains i) = S.length := countFin_contains_nodup hSnd
        rw [hcon]; simp only [List.length_finRange] at hcomp; omega
      obtain ⟨e, he, hw1, hw2⟩ := (clAndList_thm13GenC_iff G w).mp (h0 w hdist)
      have h1 : e.1 ∈ S := contains_true_iff_mem.mp (by
        cases h : S.contains e.1
        · dsimp only [w] at hw1; rw [h] at hw1; contradiction
        · rfl)
      have h2 : e.2 ∈ S := contains_true_iff_mem.mp (by
        cases h : S.contains e.2
        · dsimp only [w] at hw2; rw [h] at hw2; contradiction
        · rfl)
      exact hSind e he ⟨h1, h2⟩
    · intro hnot
      have hex : ∃ w : BoolVec n, hammingDist (allZeros n) w ≤ n - k ∧ ¬ clAndList (thm13GenC G) w := by
        by_cases h : ∃ w, hammingDist (allZeros n) w ≤ n - k ∧ ¬ clAndList (thm13GenC G) w; · exact h
        · exfalso; apply hnot; intro w hdw
          by_cases hw : clAndList (thm13GenC G) w; exact hw; exact absurd ⟨w, hdw, hw⟩ h
      obtain ⟨w, hdw, hnotM⟩ := hex
      let S := (List.finRange n).filter (fun i => !w i)
      have hcomp := countP_add_compl w (List.finRange n)
      have hcon : hammingDist (allZeros n) w = (List.finRange n).countP w :=
        countP_congr fun i _ => by simp [allZeros]
      have hSlen : S.length = (List.finRange n).countP (fun i => !w i) := by
        dsimp only [S]; rw [← List.countP_eq_length_filter]
      rw [hcon] at hdw; simp only [List.length_finRange] at hcomp
      refine ⟨S, ⟨(List.nodup_finRange n).filter _, fun e he ⟨h1, h2⟩ => ?_⟩, by omega⟩
      have hw1 : w e.1 = false := by cases h : w e.1; rfl; have := (List.mem_filter.mp h1).2; simp [h] at this
      have hw2 : w e.2 = false := by cases h : w e.2; rfl; have := (List.mem_filter.mp h2).2; simp [h] at this
      exact hnotM ((clAndList_thm13GenC_iff G w).mpr ⟨e, he, hw1, hw2⟩)

/-- **Corollary 14** (model-based interior deduction is NP-complete, even for `c = ∅` and `α ≥ 1`). -/
theorem corollary14_NP_complete {n : Nat} :
    (∀ (C : List (BoolVec n)) {c : HClause n} (_ : c.WF) (α : Nat),
      (∃ tr : List (BoolVec n), tr.length ≤ n + 1 ∧ (alg2Verify C c α tr).1 = true) ↔
        entailsClause (interior α (clAndList C)) c) ∧
    (∀ (G : SimpleGraph n) {k : Nat}, k < n →
      (G.HasIndepSet k ↔ entailsClause (interior (n - k) (clAndList (thm13GenC G))) ⟨[], []⟩)) := by
  constructor
  · intro C c hwf α; exact (alg2Verify_spec C hwf α).1
  · intro G k hk
    rw [(theorem13_coNP_complete (n := n)).2 G hk]
    exact ⟨fun h v hv => absurd ⟨v, hv⟩ h,
      fun h ⟨v, hv⟩ => by have := h v hv; simp [modOfClause, HClause.eval] at this⟩

/-- Computable decidable sublist test for **Theorem 15** co-NP witness verification. -/
def isSublistb {α : Type _} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then isSublistb as bs else isSublistb (a :: as) bs

/-- Equivalence between `isSublistb` and `List.Sublist`. -/
theorem isSublistb_eq_true_iff {α : Type _} [DecidableEq α] (l₁ l₂ : List α) :
    isSublistb l₁ l₂ = true ↔ l₁.Sublist l₂ := by
  induction l₂ generalizing l₁ with
  | nil => cases l₁ with | nil => simp [isSublistb] | cons _ _ => simp [isSublistb]
  | cons b bs ih =>
    cases l₁ with
    | nil => simp [isSublistb]
    | cons a as =>
      dsimp only [isSublistb]
      by_cases hab : a = b
      · subst hab; rw [beq_self_eq_true, ite_true_of rfl, ih]
        exact ⟨List.Sublist.cons_cons a, fun h => by
          cases h with
          | cons_cons _ h' => exact h'
          | cons _ h' => exact (List.Sublist.cons a (List.Sublist.refl as)).trans h'⟩
      · rw [beq_eq_false_iff_ne.mpr hab, ite_false_of Bool.false_ne_true, ih]
        exact ⟨List.Sublist.cons b, fun h => by
          cases h with
          | cons_cons _ _ => exact absurd rfl hab
          | cons _ h' => exact h'⟩

/-- Polynomial-time co-NP witness verifier for **Theorem 15** (`σ_α(clAndList C) ⊭ c`): given a
subclause `d ⊆ c` with `|c| ≤ |d| + α`, checks `clAndList C ⊭ d` via **Equation `(11)`**. -/
def verifyThm15 {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) (d : HClause n) :
    Bool × Nat :=
  let S := C.filter (fun w => vecLeb d.minFalsifying w)
  let ok := isSublistb d.pos c.pos && isSublistb d.neg c.neg &&
    decide (c.size ≤ d.size + α) && !S.isEmpty && !d.eval (vecAndList S)
  (ok, (n + 1) * (C.length + 1) + c.size + d.size + 3)

/-- **Theorem 15 (co-NP membership)**: via **Lemma 3**, **Lemma 9**, and **Equation `(11)`**,
`σ_α(clAndList C) ⊭ c` iff some subclause `d` is accepted by `verifyThm15 C c α` in polynomial
time (handling all `α : Nat` subtraction-free). -/
theorem theorem15_coNP_membership {n : Nat} (C : List (BoolVec n)) {c : HClause n} (hcwf : c.WF)
    (α : Nat) :
    ((∃ d : HClause n, (verifyThm15 C c α d).1 = true) ↔
      ¬ entailsClause (exterior α (clAndList C)) c) ∧
    ∀ d, (verifyThm15 C c α d).2 ≤ (n + 1) * (C.length + 1) + c.size + d.size + 3 := by
  refine ⟨?_, fun _ => Nat.le_refl _⟩
  rw [show entailsClause (exterior α (clAndList C)) c ↔ entails (clAndList C) (interior α (modOfClause c))
    from lemma9_galois α (clAndList C) (modOfClause c)]
  constructor
  · rintro ⟨d, hok⟩ hent
    dsimp only [verifyThm15] at hok
    obtain ⟨h1234, hdf⟩ := Bool.and_eq_true _ _ |>.mp hok
    obtain ⟨h123, hSne_b⟩ := Bool.and_eq_true _ _ |>.mp h1234
    obtain ⟨h12, hsz⟩ := Bool.and_eq_true _ _ |>.mp h123
    obtain ⟨hp, hn⟩ := Bool.and_eq_true _ _ |>.mp h12
    let S := C.filter (fun w => vecLeb d.minFalsifying w)
    have hSne : S ≠ [] := List.isEmpty_eq_false_iff.mp (by
      cases h : S.isEmpty; · rfl
      · rw [h] at hSne_b; contradiction)
    have hdf' : d.eval (vecAndList S) = false := by
      cases h : d.eval (vecAndList S); · rfl
      · rw [h] at hdf; contradiction
    have hnotd : ¬ entailsClause (clAndList C) d := fun hd => by
      rcases eq11_charset_entails_iff.mp hd with h0 | h1
      · exact hSne h0
      · rw [hdf'] at h1; contradiction
    apply hnotd; intro v hv
    have hint := (interior_clause_iff_countTrueLits hcwf α v).mp (hent v hv)
    dsimp only [modOfClause]; cases hd : d.eval v
    · exfalso
      obtain ⟨hdp, hdn⟩ := HClause.eval_eq_false_iff.mp hd
      have hpSub := (isSublistb_eq_true_iff ..).mp hp
      have hnSub := (isSublistb_eq_true_iff ..).mp hn
      have hsz' := of_decide_eq_true hsz
      have hpc : d.pos.length ≤ c.pos.countP (fun i => !v i) := by
        rw [List.countP_eq_length_filter]
        exact nodup_length_le_of_subset (hcwf.1.sublist hpSub) fun i hi =>
          List.mem_filter.mpr ⟨hpSub.subset hi, by rw [hdp i hi]; rfl⟩
      have hnc : d.neg.length ≤ c.neg.countP (fun i => v i) := by
        rw [List.countP_eq_length_filter]
        exact nodup_length_le_of_subset (hcwf.2.1.sublist hnSub) fun i hi =>
          List.mem_filter.mpr ⟨hnSub.subset hi, hdn i hi⟩
      have hcp := countP_add_compl (fun i => v i) c.pos
      have hcn := countP_add_compl (fun i => v i) c.neg
      dsimp only [countTrueLits, HClause.size] at hint hsz'; omega
    · rfl
  · intro hnot
    have hex : ∃ v, clAndList C v ∧ ¬ interior α (modOfClause c) v := by
      by_cases h : ∃ v, clAndList C v ∧ ¬ interior α (modOfClause c) v; · exact h
      · exfalso; apply hnot; intro v hv
        by_cases hi : interior α (modOfClause c) v; exact hi; exact absurd ⟨v, hv, hi⟩ h
    obtain ⟨v, hv, hni⟩ := hex
    have hcnt : countTrueLits c v ≤ α := by
      by_cases h : countTrueLits c v ≤ α; exact h
      exact absurd ((interior_clause_iff_countTrueLits hcwf α v).mpr (by omega)) hni
    let d : HClause n := ⟨c.pos.filter (fun i => !v i), c.neg.filter (fun i => v i)⟩
    have hp : d.pos.Sublist c.pos := List.filter_sublist
    have hn : d.neg.Sublist c.neg := List.filter_sublist
    have hsz : c.size ≤ d.size + α := by
      have hcp := countP_add_compl (fun i => v i) c.pos
      have hcn := countP_add_compl (fun i => v i) c.neg
      dsimp only [d, HClause.size, countTrueLits] at hcnt ⊢
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]; omega
    have hdf : d.eval v = false := HClause.eval_eq_false_iff.mpr
      ⟨fun i hi => by have h := (List.mem_filter.mp hi).2; cases hvi : v i; rfl; simp [hvi] at h,
       fun i hi => (List.mem_filter.mp hi).2⟩
    have hnotd : ¬ entailsClause (clAndList C) d := fun hd => by
      have ht : d.eval v = true := hd v hv; rw [hdf] at ht; contradiction
    let S := C.filter (fun w => vecLeb d.minFalsifying w)
    have hSne : S ≠ [] := fun h0 => hnotd (eq11_charset_entails_iff.mpr (Or.inl h0))
    have hSf : d.eval (vecAndList S) = false := by
      cases h : d.eval (vecAndList S); rfl; exact absurd (eq11_charset_entails_iff.mpr (Or.inr h)) hnotd
    refine ⟨d, ?_⟩; dsimp only [verifyThm15]
    rw [(isSublistb_eq_true_iff ..).mpr hp, (isSublistb_eq_true_iff ..).mpr hn,
      decide_eq_true hsz, List.isEmpty_eq_false_iff.mpr hSne, hSf]; rfl

/-- Total variable count `n * (1 + |E|)` for the **Theorem 15** Vertex Cover reduction. -/
def thm15VarCount (n m : Nat) : Nat := n * (1 + m)

/-- Vertex variable index `v ∈ V` inside `Fin (thm15VarCount n |E|)`. -/
def thm15VertIdx {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    Fin (thm15VarCount n G.edges.length) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (by dsimp only [thm15VarCount]; rw [Nat.mul_add, Nat.mul_one]; omega)⟩

/-- Edge-copy variable index `e_r ∈ W_e` (`e` at index `idx`, copy `r : Fin n`). -/
def thm15EdgeIdx {n : Nat} (G : SimpleGraph n) (idx : Fin G.edges.length) (r : Fin n) :
    Fin (thm15VarCount n G.edges.length) :=
  ⟨n + idx.val * n + r.val, by
    dsimp only [thm15VarCount]
    have h1 : (idx.val + 1) * n ≤ G.edges.length * n := Nat.mul_le_mul_right n idx.isLt
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n G.edges.length]
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

/-- Characteristic generator `m^{(v)}` for **Theorem 15**: `OFF ∩ V = {v}`, and `W_e` is all `0`
if `v ∈ e` and all `1` otherwise. -/
def thm15GenVec {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    BoolVec (thm15VarCount n G.edges.length) := fun x =>
  if x.val < n then decide (x.val ≠ v.val)
  else
    let idx := (x.val - n) / n
    match G.edges[idx]? with
    | some e => !(decide (e.1 = v) || decide (e.2 = v))
    | none => true

/-- Characteristic set `C_G = {m^{(v)} | v ∈ V}` for **Theorem 15**. -/
def thm15GenC {n : Nat} (G : SimpleGraph n) : List (BoolVec (thm15VarCount n G.edges.length)) :=
  (List.finRange n).map (thm15GenVec G)

/-- Query clause `c_G = (⋁_{i ∈ V} ¬x_i) ∨ (⋁_{j ∈ W} x_j)` for **Theorem 15**. -/
def thm15Clause {n : Nat} (G : SimpleGraph n) : HClause (thm15VarCount n G.edges.length) :=
  ⟨(List.finRange (thm15VarCount n G.edges.length)).filter (fun x => decide (n ≤ x.val)),
   (List.finRange (thm15VarCount n G.edges.length)).filter (fun x => decide (x.val < n))⟩

/-- Well-formedness of `thm15Clause G`. -/
theorem thm15Clause_wf {n : Nat} (G : SimpleGraph n) : (thm15Clause G).WF :=
  ⟨(List.nodup_finRange _).filter _, (List.nodup_finRange _).filter _, fun i hp hn => by
    have h1 := of_decide_eq_true (List.mem_filter.mp hp).2
    have h2 := of_decide_eq_true (List.mem_filter.mp hn).2; omega⟩

/-- Every generator `m^{(v)} ∈ thm15GenC G` is strictly extreme in `clAndList (thm15GenC G)`. -/
theorem thm15GenC_all_extreme {n : Nat} (G : SimpleGraph n) :
    ∀ u ∈ thm15GenC G, isExtreme (clAndList (thm15GenC G)) u := by
  intro u hu; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
  refine ⟨subset_clAnd hu, ?_⟩
  rintro ⟨L, hLne, hL, hmeet⟩
  cases L with
  | nil => exact absurd rfl hLne
  | cons a _ =>
    obtain ⟨⟨M, hMne, hMC, rfl⟩, hane⟩ := hL a (List.mem_cons_self ..)
    have hle : vecLe (thm15GenVec G v) (vecAndList M) := by
      rw [← hmeet]; exact vecAndList_le_of_mem (List.mem_cons_self ..)
    have hall_v : ∀ b ∈ M, b = thm15GenVec G v := fun b hb => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp (hMC b hb)
      have heq : w = v := by
        by_cases hwv : w = v; · exact hwv
        · exfalso
          have h1 : thm15GenVec G v (thm15VertIdx G w) = true := by
            dsimp only [thm15GenVec, thm15VertIdx]; rw [ite_true_of w.isLt]
            exact decide_eq_true (fun h => hwv (Fin.ext h))
          have h2 : thm15GenVec G w (thm15VertIdx G w) = false := by
            dsimp only [thm15GenVec, thm15VertIdx]; rw [ite_true_of w.isLt]; simp
          have h3 := vecAndList_eval_true_iff.mp (hle _ h1) (thm15GenVec G w) hb
          rw [h2] at h3; contradiction
      rw [heq]
    apply hane; funext x
    cases hvx : thm15GenVec G v x
    · cases M with
      | nil => exact absurd rfl hMne
      | cons b _ =>
        exact vecAndList_eval_false_iff.mpr
          ⟨b, List.mem_cons_self .., by rw [hall_v b (List.mem_cons_self ..), hvx]⟩
    · exact vecAndList_eval_true_iff.mpr fun b hb => by rw [hall_v b hb, hvx]

private theorem nodup_map_of_inj {α β : Type _} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hL : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    obtain ⟨hna, hnd⟩ := List.nodup_cons.mp hL
    exact List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm; exact hna (hinj b a hfb ▸ hb), ih hnd⟩

/-- **Theorem 15 (co-NP hardness with exact `1 ≤ k < n` guard)**: for any graph `G` on `n`
vertices and `1 ≤ k < n`, `VC(G, k)` reduces to `σ_k(clAndList (thm15GenC G)) ⊭ thm15Clause G`. -/
theorem theorem15_coNP_hardness {n : Nat} (G : SimpleGraph n) {k : Nat} (hk1 : 1 ≤ k) (hkn : k < n) :
    G.HasVertexCover k ↔
      ¬ entailsClause (exterior k (clAndList (thm15GenC G))) (thm15Clause G) := by
  have hvert : ∀ (v w : Fin n), thm15GenVec G v (thm15VertIdx G w) = decide (w ≠ v) := fun v w => by
    dsimp only [thm15GenVec, thm15VertIdx]; rw [ite_true_of w.isLt]
    by_cases h : w = v; subst h; simp; simp [h, Fin.val_ne_of_ne h]
  have hedge : ∀ (v : Fin n) (idx : Fin G.edges.length) (r : Fin n),
      thm15GenVec G v (thm15EdgeIdx G idx r) =
        !(decide ((G.edges[idx]).1 = v) || decide ((G.edges[idx]).2 = v)) := fun v idx r => by
    dsimp only [thm15GenVec, thm15EdgeIdx]
    have hge : ¬ (n + idx.val * n + r.val < n) := by omega
    rw [ite_false_of hge]
    have hdiv : (n + idx.val * n + r.val - n) / n = idx.val := by
      have hsub : n + idx.val * n + r.val - n = r.val + n * idx.val := by rw [Nat.mul_comm]; omega
      rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    rw [hdiv, List.getElem?_eq_getElem idx.isLt]; rfl
  rw [exterior_entailsClause_iff (thm15Clause_wf G)]
  constructor
  · rintro ⟨U, ⟨hUnd, hUcov⟩, hUk⟩ hall
    have hexU : ∃ U' : List (Fin n), U' ≠ [] ∧ U'.Nodup ∧ U'.length ≤ k ∧
        ∀ e ∈ G.edges, e.1 ∈ U' ∨ e.2 ∈ U' := by
      cases U with
      | nil =>
        refine ⟨[⟨0, by omega⟩], by simp, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
          by simp; omega, fun e he => (hUcov e he).elim (fun h => absurd h List.not_mem_nil)
            (fun h => absurd h List.not_mem_nil)⟩
      | cons u us => exact ⟨u :: us, by simp, hUnd, hUk, hUcov⟩
    obtain ⟨U', hU'ne, hU'nd, hU'k, hU'cov⟩ := hexU
    let L := U'.map (thm15GenVec G)
    have hLM : clAndList (thm15GenC G) (vecAndList L) :=
      ⟨L, by cases U' with | nil => exact absurd rfl hU'ne | cons _ _ => simp [L],
       fun u hu => by
         obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu; exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, rfl⟩
    have hpos0 : (thm15Clause G).pos.countP (fun x => vecAndList L x) = 0 := by
      refine List.countP_eq_zero.mpr fun x hx => ?_
      have hge : n ≤ x.val := of_decide_eq_true (List.mem_filter.mp hx).2
      have hidx_lt : (x.val - n) / n < G.edges.length := by
        have hxl : x.val < n * (1 + G.edges.length) := x.isLt
        have hsub : x.val - n < G.edges.length * n := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n G.edges.length] at hxl; omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsub)
      let idx : Fin G.edges.length := ⟨(x.val - n) / n, hidx_lt⟩
      let r : Fin n := ⟨(x.val - n) % n, Nat.mod_lt _ (by omega)⟩
      have hxeq : x = thm15EdgeIdx G idx r := Fin.ext (by
        dsimp only [thm15EdgeIdx, idx, r]
        have := Nat.div_add_mod (x.val - n) n; rw [Nat.mul_comm] at this; omega)
      have he_mem : G.edges[idx] ∈ G.edges := List.getElem_mem ..
      obtain ⟨v, hvU', hve⟩ : ∃ v ∈ U', (G.edges[idx]).1 = v ∨ (G.edges[idx]).2 = v :=
        (hU'cov _ he_mem).elim (fun h => ⟨_, h, Or.inl rfl⟩) (fun h => ⟨_, h, Or.inr rfl⟩)
      have hf : vecAndList L x = false := vecAndList_eval_false_iff.mpr
        ⟨thm15GenVec G v, List.mem_map.mpr ⟨v, hvU', rfl⟩, by
          rw [hxeq, hedge]; rcases hve with h1 | h2
          · rw [decide_eq_true h1]; rfl
          · rw [decide_eq_true h2, Bool.or_true]; rfl⟩
      simp [hf]
    have hneg_le : (thm15Clause G).neg.countP (fun x => !vecAndList L x) ≤ U'.length := by
      rw [List.countP_eq_length_filter]
      have hmap_len : (U'.map (thm15VertIdx G)).length = U'.length := List.length_map ..
      rw [← hmap_len]
      exact nodup_length_le_of_subset ((thm15Clause_wf G).2.1.filter _) fun x hx => by
        obtain ⟨hxN, hxf⟩ := List.mem_filter.mp hx
        have hlt : x.val < n := of_decide_eq_true (List.mem_filter.mp hxN).2
        have hxvf : vecAndList L x = false := by cases h : vecAndList L x; rfl; simp [h] at hxf
        obtain ⟨u, huL, huxf⟩ := vecAndList_eval_false_iff.mp hxvf
        obtain ⟨v, hvU', rfl⟩ := List.mem_map.mp huL
        have hxeqv : x = thm15VertIdx G v := by
          dsimp only [thm15GenVec] at huxf; rw [ite_true_of hlt] at huxf
          have hval : x.val = v.val := by by_cases h : x.val = v.val; exact h; simp [h] at huxf
          exact Fin.ext hval
        exact List.mem_map.mpr ⟨v, hvU', hxeqv.symm⟩
    have hlt := hall (vecAndList L) hLM; dsimp only [countTrueLits] at hlt; omega
  · intro hnot
    have hex : ∃ m, clAndList (thm15GenC G) m ∧ countTrueLits (thm15Clause G) m ≤ k := by
      by_cases h : ∃ m, clAndList (thm15GenC G) m ∧ countTrueLits (thm15Clause G) m ≤ k; · exact h
      · exfalso; apply hnot; intro m hm
        by_cases hlt : k < countTrueLits (thm15Clause G) m; exact hlt; exact absurd ⟨m, hm, by omega⟩ h
    obtain ⟨_, ⟨L, hLne, hLC, rfl⟩, hcnt⟩ := hex
    dsimp only [countTrueLits] at hcnt
    let U := (List.finRange n).filter (fun v => !vecAndList L (thm15VertIdx G v))
    have hUlen : U.length ≤ (thm15Clause G).neg.countP (fun x => !vecAndList L x) := by
      rw [List.countP_eq_length_filter]
      have hmap_nd : (U.map (thm15VertIdx G)).Nodup :=
        nodup_map_of_inj (f := thm15VertIdx G) (fun _ _ hab => Fin.ext (congrArg (·.val) hab))
          ((List.nodup_finRange n).filter _)
      rw [← List.length_map (f := thm15VertIdx G)]
      exact nodup_length_le_of_subset hmap_nd fun x hx => by
        obtain ⟨v, hvU, rfl⟩ := List.mem_map.mp hx
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true v.isLt⟩,
          (List.mem_filter.mp hvU).2⟩
    refine ⟨U, ⟨(List.nodup_finRange n).filter _, fun e he => ?_⟩, by omega⟩
    obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem he
    let idxF : Fin G.edges.length := ⟨idx, hidx_lt⟩
    have hall_f : vecAndList L (thm15EdgeIdx G idxF ⟨0, by omega⟩) = false := by
      cases ht : vecAndList L (thm15EdgeIdx G idxF ⟨0, by omega⟩)
      · rfl
      · exfalso
        have hall_r : ∀ r : Fin n, vecAndList L (thm15EdgeIdx G idxF r) = true := fun r =>
          vecAndList_eval_true_iff.mpr fun u hu => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp (hLC u hu)
            have h0 := vecAndList_eval_true_iff.mp ht (thm15GenVec G v) hu
            rw [hedge] at h0 ⊢; exact h0
        have hge : n ≤ (thm15Clause G).pos.countP (fun x => vecAndList L x) := by
          rw [List.countP_eq_length_filter]
          have hnd : ((List.finRange n).map (thm15EdgeIdx G idxF)).Nodup :=
            nodup_map_of_inj (fun a b hab => Fin.ext (by
              have := congrArg Fin.val hab; dsimp only [thm15EdgeIdx] at this; omega)) (List.nodup_finRange n)
          have hle := nodup_length_le_of_subset hnd (l₂ := (thm15Clause G).pos.filter (fun x => vecAndList L x))
            fun x hx => by
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
              exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,
                decide_eq_true (by dsimp only [thm15EdgeIdx]; omega)⟩, hall_r r⟩
          simp only [List.length_map, List.length_finRange] at hle; exact hle
        omega
    obtain ⟨u, huL, huf⟩ := vecAndList_eval_false_iff.mp hall_f
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp (hLC u huL)
    rw [hedge] at huf
    have hvU : v ∈ U := List.mem_filter.mpr ⟨List.mem_finRange v, by
      rw [vecAndList_eval_false_iff.mpr ⟨thm15GenVec G v, huL, by rw [hvert]; simp⟩]; rfl⟩
    have hve : (G.edges[idxF]).1 = v ∨ (G.edges[idxF]).2 = v := by
      by_cases h1 : (G.edges[idxF]).1 = v
      · exact Or.inl h1
      · by_cases h2 : (G.edges[idxF]).2 = v
        · exact Or.inr h2
        · exfalso; rw [decide_eq_false h1, decide_eq_false h2] at huf; contradiction
    have hget' : G.edges[idxF] = e := hget
    rw [hget'] at hve; rcases hve with rfl | rfl
    · exact Or.inl hvU
    · exact Or.inr hvU

/-! ## Section 4: Figure 1 Dichotomy Synthesis, Examples 1–2, and Adversarial Witnesses -/

/-- **Figure 1 Unified Dichotomy Theorem** (Makino & Ono, *ACM TOCL* 13(3), Art. 23, Fig. 1):
packages all six complexity cells (Formula/Model × Interior/Exterior/Envelope) together with the
`BussK14` resolution-step bridge. -/
theorem theorem_figure1_dichotomy {n : Nat} :
    -- Cell (1): Formula-based interior — linear time (Theorem 7)
    (∀ {Γ : CNF n} (_ : Γ.WF) (_ : Γ.IsHorn) {c : HClause n} (_ : c.WF) (α : Nat),
      ((alg1 Γ c α).entailed = true ↔ entailsClause (interior α (modOf Γ)) c) ∧
      (alg1 Γ c α).steps ≤ 2 * Γ.normSize + 3 * Γ.length + 2 * c.size + 1) ∧
    -- Cell (2): Formula-based exterior — co-NP-complete (Theorem 8), FPT in α or |N(c)| (Theorem 11)
    (∀ {Γ : CNF n} (_ : Γ.WF) (_ : Γ.IsHorn) {c : HClause n} (_ : c.WF) (α : Nat),
      ((algExtFormula Γ c α).1 = true ↔ entailsClause (exterior α (modOf Γ)) c) ∧
      (algExtFormula Γ c α).2 ≤
        c.pos.length +
        chooseSum c.neg.length α * (2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2)) ∧
    -- Cell (3): Model-based interior — NP-complete (Thm 13/Cor 14), XP in α (Theorem 12)
    (∀ (C : List (BoolVec n)) {c : HClause n} (_ : c.WF) (α : Nat),
      ((alg2 C c α).1 = true ↔ entailsClause (interior α (clAndList C)) c) ∧
      (alg2 C c α).2.2 ≤ (n + 1) * (chooseSum n α * (n * C.length + 2 * n + 2) + 1)) ∧
    -- Cell (4): Model-based exterior — co-NP-complete (Thm 15), dual-branch FPT/XP (Theorem 17)
    (∀ (C : List (BoolVec n)) {c : HClause n} (_ : c.WF) (α : Nat),
      ((algExtCharset C c α).1 = true ↔ entailsClause (exterior α (clAndList C)) c) ∧
      (algExtCharset C c α).2 ≤
        min (boundExtCharsetA n C.length c.neg.length α)
            (boundExtCharsetB n C.length c.pos.length α)) ∧
    -- Cell (5): Model-based Horn envelope of exterior — linear time (Theorem 20)
    (∀ (C : List (BoolVec n)) {c : HClause n} (_ : c.WF) (α : Nat),
      ((algEnvelopeCharset C c α).1 = true ↔
        entailsClause (hornEnvelope (exterior α (clAndList C))) c) ∧
      (algEnvelopeCharset C c α).2 ≤ (C.length + 1) * (c.size + 2)) ∧
    -- Cell (6): Formula-based Horn envelope of exterior — co-NP-complete (Thm 21), FPT (Theorem 22)
    (∀ {Γ : CNF n} (_ : Γ.WF) (_ : Γ.IsHorn) {c : HClause n} (_ : c.WF) (α : Nat),
      ((alg3 Γ c α).1 = true ↔ entailsClause (hornEnvelope (exterior α (modOf Γ))) c) ∧
      (alg3 Γ c α).2 ≤
        (natChoose c.neg.length (α - 1) + natChoose c.neg.length α + 1) *
          (2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 3) + c.pos.length + Γ.length + 2) :=
  ⟨fun {_} hΓwf hΓH {_} hcwf α => theorem7_alg1 hΓwf hΓH hcwf α,
   fun {_} hΓwf hΓH {_} hcwf α => theorem11_algExtFormula hΓwf hΓH hcwf α,
   fun C {_} hcwf α => ⟨(theorem12_alg2 C hcwf α).1, (theorem12_alg2 C hcwf α).2.2⟩,
   fun C {_} hcwf α => theorem17_algExtCharset C hcwf α,
   fun C {_} hcwf α => theorem20_algEnvelopeCharset C hcwf α,
   fun {_} hΓwf hΓH {_} hcwf α => theorem22_alg3 hΓwf hΓH hcwf α⟩

/-- Constructive decidability of `modOfClause c` (`c.eval v = true`). -/
instance instDecidablePredModOfClause {n : Nat} (c : HClause n) : DecidablePred (modOfClause c) :=
  fun v => inferInstanceAs (Decidable (c.eval v = true))

/-- Constructive decidability of `IsHornClosed M` over finite `BoolVec n`. -/
instance instDecidableIsHornClosed {n : Nat} (M : ModelSet n) [DecidablePred M] :
    Decidable (IsHornClosed M) := by
  dsimp only [IsHornClosed]; infer_instance

/-- Constructive decidability of `hornEnvelope M` (`Cl_∧(M)`) over finite `BoolVec n`. -/
instance instDecidablePredHornEnvelope {n : Nat} (M : ModelSet n) [DecidablePred M] :
    DecidablePred (hornEnvelope M) := fun v =>
  let C := (allBoolVecs n).filter (fun w => decide (M w))
  if h : clAndList C v then
    isTrue (clAnd_mono (M₁ := fun w => w ∈ C) (fun _ hw => of_decide_eq_true (List.mem_filter.mp hw).2) v h)
  else
    isFalse (fun hc => h (clAnd_mono (M₂ := fun w => w ∈ C)
      (fun w hw => List.mem_filter.mpr ⟨mem_allBoolVecs w, decide_eq_true hw⟩) v hc))

/-- Constructive decidability of clause well-formedness `c.WF`. -/
instance instDecidableHClauseWF {n : Nat} (c : HClause n) : Decidable c.WF := by
  dsimp only [HClause.WF, HClause.NonTaut]; infer_instance

/-- Helper to build a 2-bit `BoolVec 2`. -/
def bv2 (b0 b1 : Bool) : BoolVec 2
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1

/-- Helper to build a 3-bit `BoolVec 3`. -/
def bv3 (b0 b1 b2 : Bool) : BoolVec 3
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2

/-- Helper to build a 4-bit `BoolVec 4`. -/
def bv4 (b0 b1 b2 b3 : Bool) : BoolVec 4
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3

/-- **Example 1** (Makino & Ono, Sec. 2): `M₁ = {(0101), (1001), (1000)}` is NOT Horn-closed
(`(0101) ∧ (1000) = (0000) ∉ M₁`), whereas `M₂ = Cl_∧(M₁)` IS Horn-closed with `char*(M₂) = M₁`. -/
theorem example1_horn_and_charset :
    let M1 : List (BoolVec 4) := [bv4 false true false true, bv4 true false false true, bv4 true false false false]
    let M2 : List (BoolVec 4) := M1 ++ [bv4 false false false true, bv4 false false false false]
    (¬ IsHornClosed (fun v => v ∈ M1)) ∧
    IsHornClosed (fun v => v ∈ M2) ∧
    (∀ v : BoolVec 4, clAndList M1 v ↔ v ∈ M2) ∧
    (∀ v : BoolVec 4, isExtremeInListb M2 v = true ↔ v ∈ M1) := by
  decide

/-- **Example 2** and **Equation `(5)` strictness** (Makino & Ono, Sec. 2): for
`Σ = {¬x₀ ∨ x₂, ¬x₁ ∨ x₂, ¬x₁ ∨ x₃}`, `σ_{-1}(Σ) = {(0011)}` is Horn-closed, `σ_1(Σ) = {0,1}^4 \ {(1100)}`
is NOT Horn-closed, and `σ_{-1}(Σ) ⊊ Σ ⊊ σ_1(Σ) ⊊ σ_1(Σ)_e = {0,1}^4`. -/
theorem example2_and_eq5_strictness :
    let Γ : CNF 4 := [⟨[2], [0]⟩, ⟨[2], [1]⟩, ⟨[3], [1]⟩]
    let v0011 := bv4 false false true true
    let v1100 := bv4 true true false false
    (∀ v : BoolVec 4, interior 1 (modOf Γ) v ↔ v = v0011) ∧
    IsHornClosed (interior 1 (modOf Γ)) ∧
    (∀ v : BoolVec 4, exterior 1 (modOf Γ) v ↔ v ≠ v1100) ∧
    ¬ IsHornClosed (exterior 1 (modOf Γ)) ∧
    (¬ interior 1 (modOf Γ) (allZeros 4) ∧ modOf Γ (allZeros 4)) ∧
    (¬ modOf Γ (bv4 false true false true) ∧ exterior 1 (modOf Γ) (bv4 false true false true)) ∧
    (¬ exterior 1 (modOf Γ) v1100 ∧ hornEnvelope (exterior 1 (modOf Γ)) v1100) := by
  decide

/-- **Adversarial Counterexample `NC-M1`** (Horn envelope monotonicity uses `mod(Σ_e) ⊇ mod(Σ)`,
NOT `char*(Σ_e) ⊇ char*(Σ)`): for `M₁ = {(0,0)} ⊆ M₂ = {(1,0), (0,1), (0,0)}`, `mod(M₁) ⊆ mod(M₂)`
yet `(0,0) ∈ char*(M₁) \ char*(M₂)`; likewise for `σ_1({¬x₀, ¬x₁})_e`. -/
theorem nc_m1_horn_envelope_char_counterexample :
    let M1 : List (BoolVec 2) := [bv2 false false]
    let M2 : List (BoolVec 2) := [bv2 true false, bv2 false true, bv2 false false]
    (∀ v : BoolVec 2, clAndList M1 v → clAndList M2 v) ∧
    isExtremeInListb M1 (bv2 false false) = true ∧
    isExtremeInListb M2 (bv2 false false) = false ∧
    (let Γ : CNF 2 := [⟨[], [0]⟩, ⟨[], [1]⟩]
     ∀ v : BoolVec 2, hornEnvelope (exterior 1 (modOf Γ)) v ↔ clAndList M2 v) := by
  decide

/-- **Adversarial Witness `NC-M2`** (repaired **Lemma 10** purely-negative prime implicate guard
is strictly necessary even when `P(c) ≠ ∅`): for `Γ = {¬x₀, ¬x₁}`, `c = ¬x₀ ∨ ¬x₁ ∨ x₂`, `α = 1`,
`S = [0, 1]`, we have `σ_1(Γ) ⊨ c` and `Γ ⊨ ¬x₀ ∨ ¬x₁`, while `|{j ∈ P(c) | Γ ⊨ ¬x₀ ∨ ¬x₁ ∨ x_j}| = 1`
strictly violates the unguarded threshold `α + |S| + 1 - |N(c)| = 2`. -/
theorem nc_m2_lemma10_negative_implicate_witness :
    let Γ : CNF 3 := [⟨[], [0]⟩, ⟨[], [1]⟩]
    let c : HClause 3 := ⟨[2], [0, 1]⟩
    let S : List (Fin 3) := [0, 1]
    entailsClause (exterior 1 (modOf Γ)) c ∧
    entailsClause (modOf Γ) ⟨[], S⟩ ∧
    c.pos.countP (fun j => decide (entailsClause (modOf Γ) ⟨[j], S⟩)) + c.neg.length < 1 + S.length + 1 ∧
    (algExtFormula Γ c 1).1 = true := by
  decide

/-- **Adversarial Witness `NC-E1`** (non-tautology guard `c.WF` on **Lemma 3**): tautological
`c = x₀ ∨ ¬x₀` (`¬c.WF`) satisfies `σ_{-1}(c) = {0,1}^1` while its `|d| = 1` subclauses `x₀`, `¬x₀`
are jointly unsatisfiable. -/
theorem nc_e1_tautology_lemma3_witness :
    let c : HClause 1 := ⟨[0], [0]⟩
    (¬ c.WF) ∧
    (∀ v : BoolVec 1, interior 1 (modOfClause c) v) ∧
    ¬ ∃ v : BoolVec 1, (⟨[0], []⟩ : HClause 1).eval v = true ∧ (⟨[], [0]⟩ : HClause 1).eval v = true := by
  decide

/-- **Adversarial Witness `NC-E2`** (strict `< α` guard in **Lemma 4** & **Algorithm 1**): at `α = 0`,
`Γ = {¬x₀ ∨ x₁}`, `c = ¬x₀`, truncated `ℕ` `0 ≤ 0 - 1` would wrongly succeed while `σ_0(Γ) ⊭ c`
and `alg1 Γ c 0` returns `false`. -/
theorem nc_e2_lemma4_strict_lt_witness :
    let Γ : CNF 2 := [⟨[1], [0]⟩]
    let c : HClause 2 := ⟨[], [0]⟩
    (¬ entailsClause (interior 0 (modOf Γ)) c) ∧ (alg1 Γ c 0).1 = false := by
  decide

/-- **Adversarial Witness `NC-E4`** (empty-superset early-`Yes` repair in **Algorithm 2**): for
`C = [(0,1,0), (0,1,1)]`, `c = ¬x₀`, `α = 0`, `S_{v^*} = ∅` yet `σ_0(clAndList C) ⊨ c` and
repaired `alg2 C c 0` returns `true`. -/
theorem nc_e4_alg2_empty_superset_witness :
    let C : List (BoolVec 3) := [bv3 false true false, bv3 false true true]
    let c : HClause 3 := ⟨[], [0]⟩
    (C.filter (fun w => vecLeb c.minFalsifying w) = []) ∧
    entailsClause (interior 0 (clAndList C)) c ∧ (alg2 C c 0).1 = true := by
  decide

/-- **Adversarial Witnesses `NC-E5a` & `NC-E5b`** (repaired **Algorithm 3** guards): (a) `α = 2 > |N(c)| = 0`
on satisfiable `Γ = {¬x₀}`, `c = x₁` yields `false`; (b) empty `S` (`P(c) = ∅`, `α = 0`) on `Γ = {¬x₀}`,
`c = ¬x₀` yields `true` via the `foundAny` flag. -/
theorem nc_e5_alg3_guards_witness :
    let Γ : CNF 2 := [⟨[], [0]⟩]
    let ca : HClause 2 := ⟨[1], []⟩
    let cb : HClause 2 := ⟨[], [0]⟩
    (¬ entailsClause (hornEnvelope (exterior 2 (modOf Γ))) ca) ∧ (alg3 Γ ca 2).1 = false ∧
    entailsClause (hornEnvelope (exterior 0 (modOf Γ))) cb ∧ (alg3 Γ cb 0).1 = true := by
  decide

/-- **Adversarial Witness `NC-E6a`** (`P_3` non-extremality witness for **Theorem 13**): on path
`P_3` (`E = [(0,1), (1,2)]`), `v^{(0,1,2)} = (0,0,0)` is NOT extreme because `(1,2) ∈ E`, whereas
every vector retained in `thm13GenC P_3` IS extreme. -/
theorem nc_e6a_thm13_p3_non_extreme_witness :
    let P3 : SimpleGraph 3 := ⟨[(0, 1), (1, 2)], by decide⟩
    (¬ isExtreme (clAndList (thm13GenC P3)) (thm13Vec3 0 1 2)) ∧
    (∀ v ∈ thm13GenC P3, isExtreme (clAndList (thm13GenC P3)) v) := by
  refine ⟨fun h => ?_, thm13GenC_all_extreme _⟩
  have hiff := thm13Vec3_isExtreme_iff (⟨[(0, 1), (1, 2)], by decide⟩ : SimpleGraph 3)
    (e := (0, 1)) (by simp) (l := 2) (by decide) (by decide)
  have hno := (hiff.mp h).2
  have hyes : (⟨[(0, 1), (1, 2)], by decide⟩ : SimpleGraph 3).hasEdge 1 2 = true := by decide
  rw [hyes] at hno; contradiction

/-- **Adversarial Witness `NC-Thm15-k0`** (necessity of `1 ≤ k` guard in **Theorem 15**): for
`n = 2, E = []`, `k = 0`, `G.HasVertexCover 0` holds (`U = []`), yet `σ_0(clAndList (thm15GenC G)) ⊨ c_G`
also holds! -/
theorem nc_thm15_k0_boundary_witness :
    let G0 : SimpleGraph 2 := ⟨[], fun _ h => absurd h List.not_mem_nil⟩
    G0.HasVertexCover 0 ∧
    entailsClause (exterior 0 (clAndList (thm15GenC G0))) (thm15Clause G0) :=
  ⟨⟨[], ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, Nat.le_refl 0⟩, by decide⟩

/-- **Adversarial Witness `NC-Thm21`** (Carathéodory boundary witnesses for **Theorem 21**):
(a) `v = 1^2` on `Γ = {x₀, x₁}`, `c = ¬x₀ ∨ ¬x₁`, `α = 0` is certified by a 1-pair witness
(`1 ≤ max 1 2`); (b) unsatisfiable `Γ = {∅}` rejects every pair list and vacuously entails `c`. -/
theorem nc_thm21_caratheodory_boundary_witness :
    let Γ1 : CNF 2 := [⟨[0], []⟩, ⟨[1], []⟩]
    let Γ0 : CNF 2 := [⟨[], []⟩]
    let c : HClause 2 := ⟨[], [0, 1]⟩
    (verifyThm21 Γ1 c 0 [(allOnes 2, allOnes 2)]).1 = true ∧
    (¬ entailsClause (hornEnvelope (exterior 0 (modOf Γ1))) c) ∧
    entailsClause (hornEnvelope (exterior 0 (modOf Γ0))) c := by
  decide

end PNP.MakinoOno12
