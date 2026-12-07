/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EM65CompositionAndNivatCore

/-!
# Decidability, Synchronous Closure, and Non-Closure / PCP Sharpness (Elgot & Mezei 1965)

This module proves the decidability results, synchronous automatic-relation closure theorems,
and sharpness / non-closure separations for finite-state transducers following C. C. Elgot and
J. E. Mezei, *On Relations Defined by Generalized Finite Automata*, IBM Journal of Research and
Development 9(1):47–68 (1965), `doi:10.1147/rd.91.0047`.

## Main Definitions and Theorems

1. **Generic Executable Finite-Graph Reachability (`reachIter`, `mem_reachIter_len_iff`):**
   - Bounded deduplicated breadth-first expansion with a pigeonhole cycle-excision theorem proving
     exact reachability in at most `|V|` steps on any closed finite vertex list `V`.
2. **Flagship Theorem 3 (`em65_decidable_emptiness_and_membership`):**
   - Executable decision procedures `decideFSTEmpty` (`T.rel = ∅`) and `decideNormFSTMem` /
     `decideFSTMem` (`(u, v) ∈ T.rel`) via reachability over `Q × Fin (|u|+1) × Fin (|v|+1)`
     handling arbitrary ε-cycles cleanly, together with `Decidable` instances.
   - Synchronous (length-preserving) transducers `SyncFST` and `ExecSyncFST`, proving full
     Boolean algebra closure (`∪`, `∩`, relative complement), relational composition closure,
     embedding into rational relations, and decidable equivalence `decideSyncEquiv`.
3. **Flagship Theorem 4 (`em65_nonclosure_and_sharpness_witnesses`):**
   - **Non-closure under intersection & complement:** concrete 2-state transducers `fstR1` and
     `fstR2` accepting `R₁ = {(aⁿbᵐ, cⁿ)}` and `R₂ = {(aᵐbⁿ, cⁿ)}` whose intersection has
     non-regular domain `{aⁿbⁿ}` (proved via Mathlib's `DFA.pumping_lemma`), refuting closure of
     rational relations under intersection (`em65_rational_not_closed_inter`) and complement
     (`em65_rational_not_closed_compl`).
   - **Post Correspondence Problem reductions:** constructive encodings proving both
     intersection-emptiness reduction (`pcp_iff_fst_inter_id_nonempty`:
     `PCPHasSolution P ↔ ((pcpFST P).rel ∩ idRel α).Nonempty`) and rational-relation
     equivalence reduction (`pcp_iff_rational_equiv`:
     `¬ PCPHasSolution P ↔ pcpMismatchRel P = pcpNonEmptyUnivRel P`).
   - **Kernel-checked `decide` witnesses:** executable verification on a binary incrementer,
     composed cipher/duplication transducers, `R₁ ∩ R₂`, and a PCP instance using pure kernel
     reduction.
-/

namespace PNP.EM65DecidabilityAndSharpnessTheorem

open PNP.EM65FiniteTransducerCore
open PNP.EM65CompositionAndNivatCore

section FiniteGraphReachability

variable {V : Type}

/-- Inductive step-counted path predicate in a directed graph given by adjacency list `adj`. -/
inductive GraphPath (adj : V → List V) : ℕ → V → V → Prop where
  -- Zero-step path from a vertex to itself.
  | nil (v : V) : GraphPath adj 0 v v
  -- Prepending an edge `u → v` to a `k`-step path from `v` to `w`.
  | step {k : ℕ} {u v w : V} (he : v ∈ adj u) (hp : GraphPath adj k v w) :
      GraphPath adj (k + 1) u w

/-- Reachability in a directed graph `adj`: existence of a finite path of any length. -/
def GraphReachable (adj : V → List V) (u w : V) : Prop :=
  ∃ k : ℕ, GraphPath adj k u w

/-- Concatenation of two directed-graph paths. -/
theorem GraphPath.append {adj : V → List V} {k₁ k₂ : ℕ} {u v w : V}
    (h₁ : GraphPath adj k₁ u v) (h₂ : GraphPath adj k₂ v w) :
    GraphPath adj (k₁ + k₂) u w := by
  induction h₁ with
  | nil _ => simpa using h₂
  | step he _ ih =>
      rw [Nat.succ_add]
      exact GraphPath.step he (ih h₂)

/-- One step of deduplicated breadth-first frontier expansion, appending only newly discovered
neighbors to `S`. -/
def reachStep [DecidableEq V] (adj : V → List V) (S : List V) : List V :=
  S ++ ((S.flatMap adj).filter (fun x => !decide (x ∈ S))).dedup

/-- Bounded `k`-round breadth-first expansion starting from `S`, with early-stopping fixpoint
termination once no new neighbors exist. -/
def reachIter [DecidableEq V] (adj : V → List V) : ℕ → List V → List V
  | 0, S => S
  | k + 1, S =>
      let fresh := (S.flatMap adj).filter (fun x => !decide (x ∈ S))
      if fresh.isEmpty then S
      else reachIter adj k (S ++ fresh.dedup)

private theorem mem_reachStep_iff [DecidableEq V] (adj : V → List V) (S : List V) (w : V) :
    w ∈ reachStep adj S ↔ w ∈ S ∨ ∃ u ∈ S, w ∈ adj u := by
  simp only [reachStep, List.mem_append, List.mem_dedup, List.mem_filter, List.mem_flatMap,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  by_cases hw : w ∈ S
  · simp [hw]
  · simp [hw]

private theorem graphPath_mem_of_closed {adj : V → List V} {S : List V}
    (hclosed : ∀ u ∈ S, ∀ v ∈ adj u, v ∈ S) {m : ℕ} {u w : V}
    (hu : u ∈ S) (hp : GraphPath adj m u w) : w ∈ S := by
  induction hp with
  | nil _ => exact hu
  | @step _ u v _ he _ ih => exact ih (hclosed u hu v he)

/-- Exact characterization of `reachIter adj k S`: membership holds iff `w` is reachable from
some start vertex in `S` in at most `k` steps. -/
theorem mem_reachIter_iff [DecidableEq V] (adj : V → List V) (k : ℕ) (S : List V) (w : V) :
    w ∈ reachIter adj k S ↔ ∃ u ∈ S, ∃ m ≤ k, GraphPath adj m u w := by
  induction k generalizing S with
  | zero =>
      simp only [reachIter, Nat.le_zero]
      constructor
      · intro hw
        exact ⟨w, hw, 0, rfl, GraphPath.nil w⟩
      · rintro ⟨u, hu, _, rfl, hp⟩
        cases hp
        exact hu
  | succ k ih =>
      simp only [reachIter]
      set fresh := (S.flatMap adj).filter (fun x => !decide (x ∈ S))
      by_cases hEmpty : fresh.isEmpty = true
      · simp only [hEmpty, ↓reduceIte]
        have hclosed : ∀ u ∈ S, ∀ v ∈ adj u, v ∈ S := by
          intro u hu v hv
          by_contra hvS
          have hmem : v ∈ fresh := by
            simp only [fresh, List.mem_filter, List.mem_flatMap, Bool.not_eq_eq_eq_not,
              Bool.not_true, decide_eq_false_iff_not]
            exact ⟨⟨u, hu, hv⟩, hvS⟩
          have hnil : fresh = [] := List.isEmpty_iff.mp hEmpty
          rw [hnil] at hmem
          cases hmem
        constructor
        · intro hw
          exact ⟨w, hw, 0, Nat.zero_le _, GraphPath.nil w⟩
        · rintro ⟨u, hu, m, _, hp⟩
          exact graphPath_mem_of_closed hclosed hu hp
      · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
        change w ∈ reachIter adj k (reachStep adj S) ↔ _
        rw [ih]
        constructor
        · rintro ⟨v, hv, m, hm, hp⟩
          rw [mem_reachStep_iff] at hv
          rcases hv with hvS | ⟨u, huS, huv⟩
          · exact ⟨v, hvS, m, Nat.le_succ_of_le hm, hp⟩
          · exact ⟨u, huS, m + 1, Nat.succ_le_succ hm, GraphPath.step huv hp⟩
        · rintro ⟨u, huS, m, hm, hp⟩
          cases hp with
          | nil _ =>
              exact ⟨w, (mem_reachStep_iff adj S w).mpr (Or.inl huS), 0, Nat.zero_le k,
                GraphPath.nil w⟩
          | @step m' _ v _ huv hp' =>
              exact ⟨v, (mem_reachStep_iff adj S v).mpr (Or.inr ⟨u, huS, huv⟩), m',
                Nat.le_of_succ_le_succ hm, hp'⟩

/-- Extracts a `Prop`-existential vertex trace of length `k + 1` along any `k`-step path in a
closed finite vertex list `Vlist`, together with prefix/suffix path splits at every index. -/
private theorem graphPath_exists_split_trace {adj : V → List V} {Vlist : List V}
    (hclosed : ∀ x ∈ Vlist, ∀ y ∈ adj x, y ∈ Vlist)
    {k : ℕ} {u w : V} (hu : u ∈ Vlist) (hp : GraphPath adj k u w) :
    ∃ vs : List V,
      vs.length = k + 1 ∧
      (∀ x ∈ vs, x ∈ Vlist) ∧
      ∀ (i : ℕ) (hi : i < vs.length),
        GraphPath adj i u vs[i] ∧ GraphPath adj (k - i) vs[i] w := by
  induction hp with
  | nil v =>
      refine ⟨[v], rfl, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact hu
      · intro i hi
        simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨GraphPath.nil v, GraphPath.nil v⟩
  | @step m u v w he hp' ih =>
      obtain ⟨vs, hlen, hsub, hsplit⟩ := ih (hclosed u hu v he)
      refine ⟨u :: vs, by simp [hlen], ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hu
        · exact hsub x hx'
      · intro i hi
        cases i with
        | zero =>
            exact ⟨GraphPath.nil u, GraphPath.step he hp'⟩
        | succ i =>
            have hi' : i < vs.length := by
              simp only [List.length_cons] at hi
              omega
            obtain ⟨hpre, hsuf⟩ := hsplit i hi'
            refine ⟨GraphPath.step he hpre, ?_⟩
            simpa [Nat.succ_sub_succ] using hsuf

/-- Any list over a finite closed list `Vlist` whose length exceeds `Vlist.length` contains a
repeated element at two distinct indices `i < j`. -/
private theorem exists_duplicate_indices [DecidableEq V] {L Vlist : List V}
    (hsub : ∀ x ∈ L, x ∈ Vlist) (hlen : Vlist.length < L.length) :
    ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = L[j] := by
  have hnotnodup : ¬ L.Nodup := by
    intro hnd
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
    have hsubFin : L.toFinset ⊆ Vlist.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact hsub x hx
    have hle1 : L.toFinset.card ≤ Vlist.toFinset.card := Finset.card_le_card hsubFin
    have hle2 : Vlist.toFinset.card ≤ Vlist.length := List.toFinset_card_le Vlist
    omega
  rw [List.nodup_iff_injective_getElem] at hnotnodup
  unfold Function.Injective at hnotnodup
  push Not at hnotnodup
  rcases hnotnodup with ⟨⟨i, hi⟩, ⟨j, hj⟩, hEq, hne⟩
  have hneVal : i ≠ j := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hneVal with hij | hji
  · exact ⟨i, j, hi, hj, hij, hEq⟩
  · exact ⟨j, i, hj, hi, hji, hEq.symm⟩

/-- **Pigeonhole Cycle-Excision Lemma (`graphPath_short_of_closed`):**
In any directed graph closed on a finite vertex list `Vlist`, any path from `u ∈ Vlist` to `w`
can be shortened to length at most `Vlist.length` (in fact `< Vlist.length`, or `0` if empty). -/
theorem graphPath_short_of_closed [DecidableEq V] {adj : V → List V} {Vlist : List V}
    (hclosed : ∀ x ∈ Vlist, ∀ y ∈ adj x, y ∈ Vlist)
    {k : ℕ} {u w : V} (hu : u ∈ Vlist) (hp : GraphPath adj k u w) :
    ∃ m ≤ Vlist.length, GraphPath adj m u w := by
  have hstrong : ∀ (N : ℕ) (k : ℕ), k ≤ N → ∀ (hp : GraphPath adj k u w),
      ∃ m ≤ Vlist.length, GraphPath adj m u w := by
    intro N
    induction N with
    | zero =>
        intro k hk hp
        exact ⟨k, by omega, hp⟩
    | succ N ih =>
        intro k hk hp
        by_cases hle : k ≤ Vlist.length
        · exact ⟨k, hle, hp⟩
        · obtain ⟨trace, htrlen, hsub, hsplit⟩ := graphPath_exists_split_trace hclosed hu hp
          have hlen : Vlist.length < trace.length := by omega
          obtain ⟨i, j, hi, hj, hij, hEq⟩ := exists_duplicate_indices hsub hlen
          obtain ⟨hpre, _⟩ := hsplit i hi
          obtain ⟨_, hsuf⟩ := hsplit j hj
          rw [← hEq] at hsuf
          have hshort := hpre.append hsuf
          exact ih (i + (k - j)) (by omega) hshort
  exact hstrong k k (le_refl k) hp

/-- Exact reachability decision theorem on a closed finite vertex list `Vlist`. -/
theorem mem_reachIter_len_iff [DecidableEq V] {adj : V → List V} {Vlist starts : List V}
    (hclosed : ∀ x ∈ Vlist, ∀ y ∈ adj x, y ∈ Vlist)
    (hstarts : ∀ s ∈ starts, s ∈ Vlist) (w : V) :
    w ∈ reachIter adj Vlist.length starts ↔ ∃ s ∈ starts, GraphReachable adj s w := by
  rw [mem_reachIter_iff]
  constructor
  · rintro ⟨s, hs, m, _, hp⟩
    exact ⟨s, hs, m, hp⟩
  · rintro ⟨s, hs, k, hp⟩
    obtain ⟨m, hm, hpm⟩ := graphPath_short_of_closed hclosed (hstarts s hs) hp
    exact ⟨s, hs, m, hm, hpm⟩

end FiniteGraphReachability

section DecidableEmptinessAndMembership

variable {Q α β : Type}

/-- Underlying state-graph adjacency list of an `FST` (ignoring tape labels). -/
def fstAdj [DecidableEq Q] (T : FST Q α β) (q : Q) : List Q :=
  (T.trans.filter (fun e => decide (e.src = q))).map Trans.dst

private theorem fstAdj_mem_iff [DecidableEq Q] (T : FST Q α β) (q q' : Q) :
    q' ∈ fstAdj T q ↔ ∃ u v, ⟨q, u, v, q'⟩ ∈ T.trans := by
  simp only [fstAdj, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨src, u, v, dst⟩, ⟨ht, rfl⟩, rfl⟩
    exact ⟨u, v, ht⟩
  · rintro ⟨u, v, ht⟩
    exact ⟨⟨q, u, v, q'⟩, ⟨ht, rfl⟩, rfl⟩

private theorem fstAdj_reachable_iff [DecidableEq Q] (T : FST Q α β) (q₁ q₂ : Q) :
    GraphReachable (fstAdj T) q₁ q₂ ↔ ∃ u v, T.Run q₁ q₂ u v := by
  constructor
  · rintro ⟨k, hp⟩
    induction hp with
    | nil q => exact ⟨[], [], FST.Run.nil q⟩
    | step he _ ih =>
        rw [fstAdj_mem_iff] at he
        rcases he with ⟨u₁, v₁, ht⟩
        rcases ih with ⟨u₂, v₂, hrun⟩
        exact ⟨u₁ ++ u₂, v₁ ++ v₂, FST.Run.step ht hrun⟩
  · rintro ⟨u, v, hrun⟩
    induction hrun with
    | nil q => exact ⟨0, GraphPath.nil q⟩
    | step ht _ ih =>
        rcases ih with ⟨k, hp⟩
        exact ⟨k + 1, GraphPath.step ((fstAdj_mem_iff T _ _).mpr ⟨_, _, ht⟩) hp⟩

private theorem fstUsedStates_closed [DecidableEq Q] (T : FST Q α β) :
    ∀ x ∈ T.usedStates.dedup, ∀ y ∈ fstAdj T x, y ∈ T.usedStates.dedup := by
  intro x _ y hy
  rw [fstAdj_mem_iff] at hy
  rcases hy with ⟨u, v, ht⟩
  rw [List.mem_dedup]
  simp only [FST.usedStates, List.mem_append, List.mem_map]
  exact Or.inr ⟨⟨x, u, v, y⟩, ht, rfl⟩

/-- Executable emptiness decision procedure for any finite-state transducer `T : FST Q α β`:
returns `true` iff no accepting state is reachable from any initial state. -/
def decideFSTEmpty [DecidableEq Q] (T : FST Q α β) : Bool :=
  !((reachIter (fstAdj T) T.usedStates.dedup.length T.init).any (fun q => decide (q ∈ T.accept)))

/-- Exact correctness of `decideFSTEmpty`: `decideFSTEmpty T = true ↔ T.rel = ∅`. -/
theorem decideFSTEmpty_iff [DecidableEq Q] (T : FST Q α β) :
    decideFSTEmpty T = true ↔ T.rel = ∅ := by
  have hstarts : ∀ s ∈ T.init, s ∈ T.usedStates.dedup := by
    intro s hs
    rw [List.mem_dedup]
    simp [FST.usedStates, hs]
  simp only [decideFSTEmpty, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    decide_eq_true_eq]
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hno ⟨u, v⟩ ⟨q₀, hq₀, qf, hqf, hrun⟩
    apply hno
    refine ⟨qf, ?_, hqf⟩
    rw [mem_reachIter_len_iff (fstUsedStates_closed T) hstarts]
    exact ⟨q₀, hq₀, (fstAdj_reachable_iff T q₀ qf).mpr ⟨u, v, hrun⟩⟩
  · intro hempty ⟨qf, hreach, hqf⟩
    rw [mem_reachIter_len_iff (fstUsedStates_closed T) hstarts] at hreach
    rcases hreach with ⟨q₀, hq₀, hgr⟩
    obtain ⟨u, v, hrun⟩ := (fstAdj_reachable_iff T q₀ qf).mp hgr
    exact hempty (u, v) ⟨q₀, hq₀, qf, hqf, hrun⟩

/-- Constructive `Decidable` instance for FST emptiness (`T.rel = ∅`). -/
instance decidableFSTEmpty [DecidableEq Q] (T : FST Q α β) : Decidable (T.rel = ∅) :=
  decidable_of_iff (decideFSTEmpty T = true) (decideFSTEmpty_iff T)

/-- Configuration vertex `(q, i, j)` for word-pair membership of `(u, v)` in a `NormFST`. -/
abbrev MemVertex (Q : Type) (m n : ℕ) : Type :=
  Q × Fin (m + 1) × Fin (n + 1)

/-- Advances an input index `i : Fin (u.length + 1)` along an optional input label `a`. -/
def stepIdx [DecidableEq α] (u : List α) (i : Fin (u.length + 1)) (a : Option α) :
    Option (Fin (u.length + 1)) :=
  match a with
  | none => some i
  | some x =>
      if hi : i.val < u.length then
        if u[i.val] = x then some ⟨i.val + 1, Nat.succ_lt_succ hi⟩ else none
      else none

private theorem stepIdx_eq_some_iff [DecidableEq α] (u : List α)
    (i i' : Fin (u.length + 1)) (a : Option α) :
    stepIdx u i a = some i' ↔ u.drop i.val = optToList a ++ u.drop i'.val := by
  cases a with
  | none =>
      simp only [stepIdx, Option.some.injEq, optToList, List.nil_append]
      constructor
      · intro h; subst h; rfl
      · intro h
        have hlen := congrArg List.length h
        simp only [List.length_drop] at hlen
        exact Fin.ext (by omega)
  | some x =>
      simp only [stepIdx, optToList, List.singleton_append]
      by_cases hi : i.val < u.length
      · simp only [hi, ↓reduceDIte]
        have hdrop : u.drop i.val = u[i.val] :: u.drop (i.val + 1) :=
          List.drop_eq_getElem_cons hi
        rw [hdrop]
        by_cases hx : u[i.val] = x
        · simp only [hx, ↓reduceIte, Option.some.injEq, List.cons.injEq, true_and]
          constructor
          · intro h; subst h; rfl
          · intro h
            have hlen := congrArg List.length h
            simp only [List.length_drop] at hlen
            have := i'.isLt
            exact Fin.ext (by dsimp only; omega)
        · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, List.cons.injEq, not_and]
          intro hEq
          exact False.elim hEq
      · simp only [hi, ↓reduceDIte, reduceCtorEq, false_iff]
        have hnil : u.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil]
        simp

/-- Adjacency list on the `Q × Fin (|u|+1) × Fin (|v|+1)` membership graph for `NormFST`. -/
def normMemAdj [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) (st : MemVertex Q u.length v.length) :
    List (MemVertex Q u.length v.length) :=
  T.trans.flatMap (fun e =>
    if e.src = st.1 then
      match stepIdx u st.2.1 e.inp, stepIdx v st.2.2 e.out with
      | some i', some j' => [(e.dst, i', j')]
      | _, _ => []
    else [])

private theorem mem_normMemAdj_iff [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β)
    (st st' : MemVertex Q u.length v.length) :
    st' ∈ normMemAdj T u v st ↔
      ∃ (a : Option α) (b : Option β),
        ⟨st.1, a, b, st'.1⟩ ∈ T.trans ∧
        u.drop st.2.1.val = optToList a ++ u.drop st'.2.1.val ∧
        v.drop st.2.2.val = optToList b ++ v.drop st'.2.2.val := by
  simp only [normMemAdj, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hmem⟩
    by_cases hsrc : e.src = st.1
    · simp only [hsrc, ↓reduceIte] at hmem
      cases hi : stepIdx u st.2.1 e.inp with
      | none => rw [hi] at hmem; cases hmem
      | some i' =>
          rw [hi] at hmem
          cases hj : stepIdx v st.2.2 e.out with
          | none => rw [hj] at hmem; cases hmem
          | some j' =>
              rw [hj] at hmem
              simp only [List.mem_singleton] at hmem
              subst hmem
              refine ⟨e.inp, e.out, ?_, (stepIdx_eq_some_iff u st.2.1 i' e.inp).mp hi,
                (stepIdx_eq_some_iff v st.2.2 j' e.out).mp hj⟩
              rcases e with ⟨src, inp, out, dst⟩
              dsimp only at hsrc
              subst hsrc
              exact he
    · simp only [hsrc, ↓reduceIte, List.not_mem_nil] at hmem
  · rintro ⟨a, b, ht, hu, hv⟩
    refine ⟨⟨st.1, a, b, st'.1⟩, ht, ?_⟩
    simp only [↓reduceIte]
    rw [(stepIdx_eq_some_iff u st.2.1 st'.2.1 a).mpr hu,
      (stepIdx_eq_some_iff v st.2.2 st'.2.2 b).mpr hv]
    simp

/-- Finite vertex list of the membership reachability graph, of size
`|T.usedStates.dedup| · (|u| + 1) · (|v| + 1)`. -/
def normMemVerts [DecidableEq Q] (T : NormFST Q α β) (u : List α) (v : List β) :
    List (MemVertex Q u.length v.length) :=
  T.usedStates.dedup.flatMap (fun q =>
    (List.finRange (u.length + 1)).flatMap (fun i =>
      (List.finRange (v.length + 1)).map (fun j => (q, i, j))))

/-- Exact cardinality of `normMemVerts T u v`. -/
theorem normMemVerts_length [DecidableEq Q] (T : NormFST Q α β) (u : List α) (v : List β) :
    (normMemVerts T u v).length = T.usedStates.dedup.length * ((u.length + 1) * (v.length + 1)) := by
  simp [normMemVerts, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem mem_normMemVerts_iff [DecidableEq Q] (T : NormFST Q α β) (u : List α) (v : List β)
    (st : MemVertex Q u.length v.length) :
    st ∈ normMemVerts T u v ↔ st.1 ∈ T.usedStates := by
  rcases st with ⟨q, i, j⟩
  simp [normMemVerts]

private theorem normMemVerts_closed [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) :
    ∀ x ∈ normMemVerts T u v, ∀ y ∈ normMemAdj T u v x, y ∈ normMemVerts T u v := by
  intro x _ y hy
  rw [mem_normMemAdj_iff] at hy
  rcases hy with ⟨a, b, ht, _, _⟩
  rw [mem_normMemVerts_iff]
  exact NormFST.mem_usedStates_of_trans_dst ht

private theorem normMemAdj_reachable_iff [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β)
    (q₁ q₂ : Q) (i : Fin (u.length + 1)) (j : Fin (v.length + 1)) :
    GraphReachable (normMemAdj T u v) (q₁, i, j) (q₂, Fin.last u.length, Fin.last v.length) ↔
      T.Run q₁ q₂ (u.drop i.val) (v.drop j.val) := by
  constructor
  · rintro ⟨k, hp⟩
    generalize h1 : (q₁, i, j) = st₁ at hp
    generalize h2 : (q₂, Fin.last u.length, Fin.last v.length) = st₂ at hp
    induction hp generalizing q₁ i j with
    | nil _ =>
        have hEq := h1.trans h2.symm
        rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩
        rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
        simp only [Fin.val_last, List.drop_length]
        exact NormFST.Run.nil q₁
    | @step m stA stB stC he _ ih =>
        subst h1 h2
        rcases stB with ⟨qB, iB, jB⟩
        rw [mem_normMemAdj_iff] at he
        rcases he with ⟨a, b, ht, hu, hv⟩
        have hrest := ih qB iB jB rfl rfl
        rw [hu, hv]
        exact NormFST.Run.step ht hrest
  · intro hrun
    generalize hu : u.drop i.val = u' at hrun
    generalize hv : v.drop j.val = v' at hrun
    induction hrun generalizing i j with
    | nil q =>
        have hiEq : i = Fin.last u.length := by
          have hlen := congrArg List.length hu
          simp only [List.length_drop, List.length_nil] at hlen
          have := i.isLt
          exact Fin.ext (by simp only [Fin.val_last]; omega)
        have hjEq : j = Fin.last v.length := by
          have hlen := congrArg List.length hv
          simp only [List.length_drop, List.length_nil] at hlen
          have := j.isLt
          exact Fin.ext (by simp only [Fin.val_last]; omega)
        subst hiEq hjEq
        exact ⟨0, GraphPath.nil _⟩
    | @step qA qB qC a b u₂ v₂ ht _ ih =>
        have hi' : ∃ i' : Fin (u.length + 1),
            u.drop i.val = optToList a ++ u.drop i'.val ∧ u.drop i'.val = u₂ := by
          cases a with
          | none => exact ⟨i, rfl, by simpa [optToList] using hu⟩
          | some x =>
              have hlt : i.val < u.length := by
                have hlen := congrArg List.length hu
                simp only [List.length_drop, optToList, List.singleton_append,
                  List.length_cons] at hlen
                omega
              refine ⟨⟨i.val + 1, Nat.succ_lt_succ hlt⟩, ?_, ?_⟩
              · rw [List.drop_eq_getElem_cons hlt] at hu
                simp only [optToList, List.singleton_append, List.cons.injEq] at hu
                rw [List.drop_eq_getElem_cons hlt, hu.1]
                rfl
              · rw [List.drop_eq_getElem_cons hlt] at hu
                simp only [optToList, List.singleton_append, List.cons.injEq] at hu
                exact hu.2
        have hj' : ∃ j' : Fin (v.length + 1),
            v.drop j.val = optToList b ++ v.drop j'.val ∧ v.drop j'.val = v₂ := by
          cases b with
          | none => exact ⟨j, rfl, by simpa [optToList] using hv⟩
          | some y =>
              have hlt : j.val < v.length := by
                have hlen := congrArg List.length hv
                simp only [List.length_drop, optToList, List.singleton_append,
                  List.length_cons] at hlen
                omega
              refine ⟨⟨j.val + 1, Nat.succ_lt_succ hlt⟩, ?_, ?_⟩
              · rw [List.drop_eq_getElem_cons hlt] at hv
                simp only [optToList, List.singleton_append, List.cons.injEq] at hv
                rw [List.drop_eq_getElem_cons hlt, hv.1]
                rfl
              · rw [List.drop_eq_getElem_cons hlt] at hv
                simp only [optToList, List.singleton_append, List.cons.injEq] at hv
                exact hv.2
        rcases hi' with ⟨i', hstepU, hdropU⟩
        rcases hj' with ⟨j', hstepV, hdropV⟩
        rcases ih i' j' hdropU hdropV with ⟨k, hp⟩
        have hedge : (qB, i', j') ∈ normMemAdj T u v (qA, i, j) :=
          (mem_normMemAdj_iff T u v (qA, i, j) (qB, i', j')).mpr ⟨a, b, ht, hstepU, hstepV⟩
        exact ⟨k + 1, GraphPath.step hedge hp⟩

/-- Executable word-pair membership decision procedure for any normalized transducer `NormFST`
via reachability over `Q × Fin (|u|+1) × Fin (|v|+1)` (handling arbitrary ε-cycles cleanly). -/
def decideNormFSTMem [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) : Bool :=
  let starts := T.init.map (fun q₀ => (q₀, (⟨0, Nat.zero_lt_succ u.length⟩ : Fin (u.length + 1)),
    (⟨0, Nat.zero_lt_succ v.length⟩ : Fin (v.length + 1))))
  let fuel := T.usedStates.dedup.length * ((u.length + 1) * (v.length + 1))
  let reached := reachIter (normMemAdj T u v) fuel starts
  T.accept.any (fun qf => decide ((qf, Fin.last u.length, Fin.last v.length) ∈ reached))

/-- Exact correctness of `decideNormFSTMem`: `decideNormFSTMem T u v = true ↔ (u, v) ∈ T.rel`. -/
theorem decideNormFSTMem_iff [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) :
    decideNormFSTMem T u v = true ↔ (u, v) ∈ T.rel := by
  let starts := T.init.map (fun q₀ => (q₀, (⟨0, Nat.zero_lt_succ u.length⟩ : Fin (u.length + 1)),
    (⟨0, Nat.zero_lt_succ v.length⟩ : Fin (v.length + 1))))
  have hstarts : ∀ s ∈ starts, s ∈ normMemVerts T u v := by
    intro s hs
    simp only [starts, List.mem_map] at hs
    rcases hs with ⟨q₀, hq₀, rfl⟩
    rw [mem_normMemVerts_iff]
    exact NormFST.mem_usedStates_of_init hq₀
  simp only [decideNormFSTMem, List.any_eq_true, decide_eq_true_eq, NormFST.rel,
    Set.mem_ofPred_eq, ← normMemVerts_length T u v]
  constructor
  · rintro ⟨qf, hqf, hreach⟩
    rw [mem_reachIter_len_iff (normMemVerts_closed T u v) hstarts] at hreach
    rcases hreach with ⟨s, hs, hgr⟩
    simp only [starts, List.mem_map] at hs
    rcases hs with ⟨q₀, hq₀, rfl⟩
    have hrun := (normMemAdj_reachable_iff T u v q₀ qf _ _).mp hgr
    simp only [List.drop_zero] at hrun
    exact ⟨q₀, hq₀, qf, hqf, hrun⟩
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    refine ⟨qf, hqf, ?_⟩
    rw [mem_reachIter_len_iff (normMemVerts_closed T u v) hstarts]
    refine ⟨(q₀, ⟨0, Nat.zero_lt_succ u.length⟩, ⟨0, Nat.zero_lt_succ v.length⟩),
      List.mem_map.mpr ⟨q₀, hq₀, rfl⟩, ?_⟩
    rw [normMemAdj_reachable_iff]
    simpa [List.drop_zero] using hrun

/-- Constructive `Decidable` instance for `NormFST` word-pair membership. -/
instance decidableNormFSTMem [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) : Decidable ((u, v) ∈ T.rel) :=
  decidable_of_iff (decideNormFSTMem T u v = true) (decideNormFSTMem_iff T u v)

/-- Executable word-pair membership decision procedure for any generalized `FST` via
normalization `fstToNormFST`. -/
def decideFSTMem [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : FST Q α β) (u : List α) (v : List β) : Bool :=
  decideNormFSTMem (fstToNormFST T) u v

/-- Exact correctness of `decideFSTMem`: `decideFSTMem T u v = true ↔ (u, v) ∈ T.rel`. -/
theorem decideFSTMem_iff [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : FST Q α β) (u : List α) (v : List β) :
    decideFSTMem T u v = true ↔ (u, v) ∈ T.rel := by
  rw [decideFSTMem, decideNormFSTMem_iff, fstToNormFST_rel]

/-- Constructive `Decidable` instance for general `FST` word-pair membership. -/
instance decidableFSTMem [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : FST Q α β) (u : List α) (v : List β) : Decidable ((u, v) ∈ T.rel) :=
  decidable_of_iff (decideFSTMem T u v = true) (decideFSTMem_iff T u v)

end DecidableEmptinessAndMembership

section SynchronousAutomaticRelations

variable {Q Q₁ Q₂ α β γ : Type}

/-- Length-preserving universal relation `{(u, v) | |u| = |v|}`. -/
def lenEqRel (α β : Type) : Set (List α × List β) :=
  {p | p.1.length = p.2.length}

/-- A synchronous (letter-to-letter, length-preserving / automatic) finite-state transducer,
represented by a Mathlib `DFA` over the paired alphabet `α × β`. -/
structure SyncFST (Q α β : Type) where
  -- Underlying deterministic finite automaton over paired symbols `α × β`.
  dfa : DFA (α × β) Q

/-- The length-preserving word relation recognized by a synchronous transducer `S`. -/
def SyncFST.rel (S : SyncFST Q α β) : Set (List α × List β) :=
  {p | p.1.length = p.2.length ∧ List.zip p.1 p.2 ∈ S.dfa.accepts}

/-- A word relation is synchronous-rational (automatic / length-preserving rational) if it is
recognized by some finite-state `SyncFST`. -/
def IsSyncRationalRel (R : Set (List α × List β)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (S : SyncFST Q α β), S.rel = R

/-- Compiles a synchronous transducer `S : SyncFST Q α β` over finite alphabets into an
equivalent normalized transducer `NormFST Q α β`. -/
noncomputable def syncFSTToNormFST [Fintype Q] [Fintype α] [Fintype β]
    (S : SyncFST Q α β) : NormFST Q α β :=
  letI := Classical.decPred (· ∈ S.dfa.accept)
  { init := [S.dfa.start]
    accept := (Finset.univ.filter (· ∈ S.dfa.accept)).toList
    trans := ((Finset.univ : Finset Q) ×ˢ
      ((Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β))).toList.map
      (fun t => ⟨t.1, some t.2.1, some t.2.2, S.dfa.step t.1 t.2⟩) }

/-- `syncFSTToNormFST S` accepts the exact synchronous relation `S.rel`. -/
theorem syncFSTToNormFST_rel [Fintype Q] [Fintype α] [Fintype β] (S : SyncFST Q α β) :
    (syncFSTToNormFST S).rel = S.rel := by
  have hrun : ∀ (q₁ q₂ : Q) (u : List α) (v : List β),
      (syncFSTToNormFST S).Run q₁ q₂ u v ↔
        u.length = v.length ∧ S.dfa.evalFrom q₁ (List.zip u v) = q₂ := by
    intro q₁ q₂ u v
    constructor
    · intro h
      induction h with
      | nil q => exact ⟨rfl, rfl⟩
      | step ht _ ih =>
          simp only [syncFSTToNormFST, List.mem_map, Finset.mem_toList, Finset.mem_product,
            Finset.mem_univ, and_self, true_and] at ht
          rcases ht with ⟨⟨q, a, b⟩, hEq⟩
          cases hEq
          rcases ih with ⟨hlen, heval⟩
          refine ⟨by simp [optToList, hlen], ?_⟩
          simpa [optToList, DFA.evalFrom_cons] using heval
    · rintro ⟨hlen, heval⟩
      induction u generalizing q₁ v with
      | nil =>
          cases v with
          | nil =>
              simp only [List.zip_nil_left, DFA.evalFrom_nil] at heval
              subst heval
              exact NormFST.Run.nil q₁
          | cons _ _ => simp at hlen
      | cons a u ih =>
          cases v with
          | nil => simp at hlen
          | cons b v =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              simp only [List.zip_cons_cons, DFA.evalFrom_cons] at heval
              have hmem : ⟨q₁, some a, some b, S.dfa.step q₁ (a, b)⟩ ∈
                  (syncFSTToNormFST S).trans := by
                simp only [syncFSTToNormFST, List.mem_map, Finset.mem_toList, Finset.mem_product,
                  Finset.mem_univ, and_self, true_and]
                exact ⟨(q₁, a, b), rfl⟩
              exact NormFST.Run.step hmem (ih (S.dfa.step q₁ (a, b)) v hlen heval)
  have hinit : (syncFSTToNormFST S).init = [S.dfa.start] := rfl
  ext ⟨u, v⟩
  simp only [NormFST.rel, SyncFST.rel, Set.mem_ofPred_eq, hinit, List.mem_singleton,
    exists_eq_left, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨qf, hqf, hrun'⟩
    have hqf' : qf ∈ S.dfa.accept := by
      simp only [syncFSTToNormFST, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and] at hqf
      exact hqf
    obtain ⟨hlen, rfl⟩ := (hrun S.dfa.start qf u v).mp hrun'
    exact ⟨hlen, hqf'⟩
  · rintro ⟨hlen, hacc⟩
    refine ⟨S.dfa.evalFrom S.dfa.start (List.zip u v), ?_,
      (hrun S.dfa.start _ u v).mpr ⟨hlen, rfl⟩⟩
    simp only [syncFSTToNormFST, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hacc

/-- Every synchronous-rational relation over finite alphabets is a rational relation. -/
theorem isSyncRationalRel_imp_isRationalRel [Fintype α] [Fintype β]
    {R : Set (List α × List β)} (h : IsSyncRationalRel R) : IsRationalRel R := by
  rw [isRationalRel_iff_normFST]
  rcases h with ⟨Q, hF, S, rfl⟩
  let _ := hF
  exact ⟨Q, inferInstance, syncFSTToNormFST S, syncFSTToNormFST_rel S⟩

/-- Synchronous union of two `SyncFST`s via `DFA.union`. -/
def syncUnion (S₁ : SyncFST Q₁ α β) (S₂ : SyncFST Q₂ α β) : SyncFST (Q₁ × Q₂) α β :=
  ⟨S₁.dfa.union S₂.dfa⟩

/-- `(syncUnion S₁ S₂).rel = S₁.rel ∪ S₂.rel`. -/
theorem syncUnion_rel (S₁ : SyncFST Q₁ α β) (S₂ : SyncFST Q₂ α β) :
    (syncUnion S₁ S₂).rel = S₁.rel ∪ S₂.rel := by
  ext ⟨u, v⟩
  simp only [syncUnion, SyncFST.rel, Set.mem_union, Set.mem_ofPred_eq, DFA.accepts_union,
    Language.mem_add]
  tauto

/-- Synchronous-rational relations are closed under union. -/
theorem isSyncRationalRel_union {R₁ R₂ : Set (List α × List β)}
    (h₁ : IsSyncRationalRel R₁) (h₂ : IsSyncRationalRel R₂) :
    IsSyncRationalRel (R₁ ∪ R₂) := by
  rcases h₁ with ⟨Q₁, hF₁, S₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, S₂, rfl⟩
  let _ := hF₁
  let _ := hF₂
  exact ⟨Q₁ × Q₂, inferInstance, syncUnion S₁ S₂, syncUnion_rel S₁ S₂⟩

/-- Synchronous intersection of two `SyncFST`s via `DFA.inter`. -/
def syncInter (S₁ : SyncFST Q₁ α β) (S₂ : SyncFST Q₂ α β) : SyncFST (Q₁ × Q₂) α β :=
  ⟨S₁.dfa.inter S₂.dfa⟩

/-- `(syncInter S₁ S₂).rel = S₁.rel ∩ S₂.rel`. -/
theorem syncInter_rel (S₁ : SyncFST Q₁ α β) (S₂ : SyncFST Q₂ α β) :
    (syncInter S₁ S₂).rel = S₁.rel ∩ S₂.rel := by
  ext ⟨u, v⟩
  simp only [syncInter, SyncFST.rel, Set.mem_inter_iff, Set.mem_ofPred_eq, DFA.accepts_inter]
  change (u.length = v.length ∧ u.zip v ∈ S₁.dfa.accepts ∧ u.zip v ∈ S₂.dfa.accepts) ↔ _
  tauto

/-- Synchronous-rational relations are closed under intersection (in sharp contrast to general
rational relations). -/
theorem isSyncRationalRel_inter {R₁ R₂ : Set (List α × List β)}
    (h₁ : IsSyncRationalRel R₁) (h₂ : IsSyncRationalRel R₂) :
    IsSyncRationalRel (R₁ ∩ R₂) := by
  rcases h₁ with ⟨Q₁, hF₁, S₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, S₂, rfl⟩
  let _ := hF₁
  let _ := hF₂
  exact ⟨Q₁ × Q₂, inferInstance, syncInter S₁ S₂, syncInter_rel S₁ S₂⟩

/-- Relative complement of a `SyncFST` inside `lenEqRel α β` by complementing its accepting
state set. -/
def syncCompl (S : SyncFST Q α β) : SyncFST Q α β :=
  ⟨{ step := S.dfa.step, start := S.dfa.start, accept := S.dfa.acceptᶜ }⟩

/-- `(syncCompl S).rel = lenEqRel α β \ S.rel`. -/
theorem syncCompl_rel (S : SyncFST Q α β) :
    (syncCompl S).rel = lenEqRel α β \ S.rel := by
  ext ⟨u, v⟩
  simp only [syncCompl, SyncFST.rel, lenEqRel, Set.mem_sdiff, Set.mem_ofPred_eq, DFA.mem_accepts,
    DFA.eval]
  change (u.length = v.length ∧ S.dfa.evalFrom S.dfa.start (u.zip v) ∉ S.dfa.accept) ↔ _
  tauto

/-- Synchronous-rational relations are closed under relative complement inside `lenEqRel α β`. -/
theorem isSyncRationalRel_compl {R : Set (List α × List β)} (h : IsSyncRationalRel R) :
    IsSyncRationalRel (lenEqRel α β \ R) := by
  rcases h with ⟨Q, hF, S, rfl⟩
  exact ⟨Q, hF, syncCompl S, syncCompl_rel S⟩

/-- Product `NFA` over `α × γ` projecting out the intermediate symbol `b : β` for synchronous
composition. -/
def syncComposeNFA (S₁ : SyncFST Q₁ α β) (S₂ : SyncFST Q₂ β γ) :
    NFA (α × γ) (Q₁ × Q₂) where
  step p ac := {p' | ∃ b : β, p'.1 = S₁.dfa.step p.1 (ac.1, b) ∧ p'.2 = S₂.dfa.step p.2 (b, ac.2)}
  start := {(S₁.dfa.start, S₂.dfa.start)}
  accept := {p | p.1 ∈ S₁.dfa.accept ∧ p.2 ∈ S₂.dfa.accept}

private theorem syncComposeNFA_evalFrom_iff (S₁ : SyncFST Q₁ α β) (S₂ : SyncFST Q₂ β γ)
    (p₀ p' : Q₁ × Q₂) (w : List (α × γ)) :
    p' ∈ (syncComposeNFA S₁ S₂).evalFrom {p₀} w ↔
      ∃ v : List β, v.length = w.length ∧
        p'.1 = S₁.dfa.evalFrom p₀.1 (List.zip (w.map Prod.fst) v) ∧
        p'.2 = S₂.dfa.evalFrom p₀.2 (List.zip v (w.map Prod.snd)) := by
  induction w generalizing p₀ with
  | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil, List.length_eq_zero_iff]
      constructor
      · intro h
        subst h
        exact ⟨[], rfl, rfl, rfl⟩
      · rintro ⟨_, rfl, h1, h2⟩
        exact Prod.ext h1 h2
  | cons ac w ih =>
      rw [NFA.evalFrom_cons]
      have hstep : ∀ q : Q₁ × Q₂,
          q ∈ (syncComposeNFA S₁ S₂).stepSet {p₀} ac ↔
            ∃ b : β, q = (S₁.dfa.step p₀.1 (ac.1, b), S₂.dfa.step p₀.2 (b, ac.2)) := by
        intro q
        simp only [NFA.stepSet, syncComposeNFA, Set.mem_iUnion, Set.mem_singleton_iff,
          exists_prop, exists_eq_left, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨b, h1, h2⟩; exact ⟨b, Prod.ext h1 h2⟩
        · rintro ⟨b, rfl⟩; exact ⟨b, rfl, rfl⟩
      rw [NFA.mem_evalFrom_iff_exists]
      constructor
      · rintro ⟨q, hq, hrest⟩
        rw [hstep] at hq
        rcases hq with ⟨b, rfl⟩
        rw [ih] at hrest
        rcases hrest with ⟨v, hlen, h1, h2⟩
        exact ⟨b :: v, by simp [hlen], by simpa [DFA.evalFrom_cons] using h1,
          by simpa [DFA.evalFrom_cons] using h2⟩
      · rintro ⟨v, hlen, h1, h2⟩
        cases v with
        | nil => simp at hlen
        | cons b v =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            refine ⟨(S₁.dfa.step p₀.1 (ac.1, b), S₂.dfa.step p₀.2 (b, ac.2)),
              (hstep _).mpr ⟨b, rfl⟩, (ih _).mpr ⟨v, hlen, ?_, ?_⟩⟩
            · simpa [DFA.evalFrom_cons] using h1
            · simpa [DFA.evalFrom_cons] using h2

/-- Synchronous-rational relations are closed under relational composition. -/
theorem isSyncRationalRel_comp {R₁ : Set (List α × List β)} {R₂ : Set (List β × List γ)}
    (h₁ : IsSyncRationalRel R₁) (h₂ : IsSyncRationalRel R₂) :
    IsSyncRationalRel (relComp R₁ R₂) := by
  rcases h₁ with ⟨Q₁, hF₁, S₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, S₂, rfl⟩
  let _ := hF₁
  let _ := hF₂
  refine ⟨Set (Q₁ × Q₂), inferInstance, ⟨(syncComposeNFA S₁ S₂).toDFA⟩, ?_⟩
  ext ⟨u, w⟩
  simp only [SyncFST.rel, relComp, Set.mem_ofPred_eq, NFA.toDFA_correct, NFA.mem_accepts]
  constructor
  · rintro ⟨hlen, p', ⟨hp₁, hp₂⟩, hev⟩
    change p' ∈ (syncComposeNFA S₁ S₂).evalFrom {(S₁.dfa.start, S₂.dfa.start)} (List.zip u w) at hev
    rw [syncComposeNFA_evalFrom_iff] at hev
    rcases hev with ⟨v, hvlen, h1, h2⟩
    have hziplen : (List.zip u w).length = u.length := by
      simp [List.length_zip, hlen]
    have hvlenU : v.length = u.length := hvlen.trans hziplen
    have hmap1 : (List.zip u w).map Prod.fst = u := List.map_fst_zip (le_of_eq hlen)
    have hmap2 : (List.zip u w).map Prod.snd = w := List.map_snd_zip (le_of_eq hlen.symm)
    rw [hmap1] at h1
    rw [hmap2] at h2
    refine ⟨v, ⟨hvlenU.symm, ?_⟩, ⟨hvlenU.trans hlen, ?_⟩⟩
    · rw [DFA.mem_accepts, DFA.eval, ← h1]; exact hp₁
    · rw [DFA.mem_accepts, DFA.eval, ← h2]; exact hp₂
  · rintro ⟨v, ⟨huv, hacc₁⟩, ⟨hvw, hacc₂⟩⟩
    have huw : u.length = w.length := huv.trans hvw
    refine ⟨huw, (S₁.dfa.eval (List.zip u v), S₂.dfa.eval (List.zip v w)), ⟨hacc₁, hacc₂⟩, ?_⟩
    change _ ∈ (syncComposeNFA S₁ S₂).evalFrom {(S₁.dfa.start, S₂.dfa.start)} (List.zip u w)
    rw [syncComposeNFA_evalFrom_iff]
    refine ⟨v, ?_, ?_, ?_⟩
    · simp [List.length_zip, huw, hvw]
    · rw [List.map_fst_zip (le_of_eq huw)]; rfl
    · rw [List.map_snd_zip (le_of_eq huw.symm)]; rfl

/-- Executable synchronous finite-state transducer over explicit finite alphabets and states,
supporting computable equivalence decision via product-graph reachability. -/
structure ExecSyncFST (Q α β : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition on paired symbols `(a, b)`.
  step : Q → α × β → Q
  -- Boolean acceptance predicate.
  accept : Q → Bool

/-- Converts an `ExecSyncFST` to a `SyncFST`. -/
def ExecSyncFST.toSyncFST (S : ExecSyncFST Q α β) : SyncFST Q α β :=
  ⟨{ step := S.step, start := S.start, accept := {q | S.accept q = true} }⟩

/-- Product transition adjacency list for checking equivalence of two `ExecSyncFST`s over
explicit finite symbol lists `alphA` and `alphB`. -/
def syncProdAdj (S₁ : ExecSyncFST Q₁ α β) (S₂ : ExecSyncFST Q₂ α β)
    (alphA : List α) (alphB : List β) (p : Q₁ × Q₂) : List (Q₁ × Q₂) :=
  alphA.flatMap (fun a => alphB.map (fun b => (S₁.step p.1 (a, b), S₂.step p.2 (a, b))))

private theorem syncProdAdj_reachable_iff (S₁ : ExecSyncFST Q₁ α β) (S₂ : ExecSyncFST Q₂ α β)
    (alphA : List α) (alphB : List β) (hA : ∀ a : α, a ∈ alphA) (hB : ∀ b : β, b ∈ alphB)
    (p₁ p₂ : Q₁ × Q₂) :
    GraphReachable (syncProdAdj S₁ S₂ alphA alphB) p₁ p₂ ↔
      ∃ w : List (α × β),
        S₁.toSyncFST.dfa.evalFrom p₁.1 w = p₂.1 ∧ S₂.toSyncFST.dfa.evalFrom p₁.2 w = p₂.2 := by
  constructor
  · rintro ⟨k, hp⟩
    induction hp with
    | nil p => exact ⟨[], rfl, rfl⟩
    | @step _ pA pB pC he _ ih =>
        simp only [syncProdAdj, List.mem_flatMap, List.mem_map] at he
        rcases he with ⟨a, _, b, _, rfl⟩
        rcases ih with ⟨w, h1, h2⟩
        exact ⟨(a, b) :: w, h1, h2⟩
  · rintro ⟨w, h1, h2⟩
    induction w generalizing p₁ with
    | nil =>
        have hEq : p₁ = p₂ := Prod.ext h1 h2
        subst hEq
        exact ⟨0, GraphPath.nil p₁⟩
    | cons ab w ih =>
        rcases ab with ⟨a, b⟩
        have hedge : (S₁.step p₁.1 (a, b), S₂.step p₁.2 (a, b)) ∈
            syncProdAdj S₁ S₂ alphA alphB p₁ := by
          simp only [syncProdAdj, List.mem_flatMap, List.mem_map]
          exact ⟨a, hA a, b, hB b, rfl⟩
        rcases ih (S₁.step p₁.1 (a, b), S₂.step p₁.2 (a, b)) h1 h2 with ⟨k, hp⟩
        exact ⟨k + 1, GraphPath.step hedge hp⟩

/-- Executable equivalence decision procedure for two `ExecSyncFST`s given finite enumerations
of their states and alphabets. -/
def decideSyncEquiv [DecidableEq Q₁] [DecidableEq Q₂]
    (S₁ : ExecSyncFST Q₁ α β) (S₂ : ExecSyncFST Q₂ α β)
    (states₁ : List Q₁) (states₂ : List Q₂) (alphA : List α) (alphB : List β) : Bool :=
  let verts := states₁.flatMap (fun q₁ => states₂.map (fun q₂ => (q₁, q₂)))
  let reached := reachIter (syncProdAdj S₁ S₂ alphA alphB) verts.length [(S₁.start, S₂.start)]
  !(reached.any (fun p => S₁.accept p.1 != S₂.accept p.2))

/-- Exact correctness of `decideSyncEquiv`: returns `true` iff `S₁` and `S₂` recognize the exact
same synchronous word relation. -/
theorem decideSyncEquiv_iff [DecidableEq Q₁] [DecidableEq Q₂]
    (S₁ : ExecSyncFST Q₁ α β) (S₂ : ExecSyncFST Q₂ α β)
    (states₁ : List Q₁) (states₂ : List Q₂) (alphA : List α) (alphB : List β)
    (hQ₁ : ∀ q : Q₁, q ∈ states₁) (hQ₂ : ∀ q : Q₂, q ∈ states₂)
    (hA : ∀ a : α, a ∈ alphA) (hB : ∀ b : β, b ∈ alphB) :
    decideSyncEquiv S₁ S₂ states₁ states₂ alphA alphB = true ↔
      S₁.toSyncFST.rel = S₂.toSyncFST.rel := by
  let verts := states₁.flatMap (fun q₁ => states₂.map (fun q₂ => (q₁, q₂)))
  have hmemV : ∀ p : Q₁ × Q₂, p ∈ verts := by
    intro ⟨q₁, q₂⟩
    simp only [verts, List.mem_flatMap, List.mem_map]
    exact ⟨q₁, hQ₁ q₁, q₂, hQ₂ q₂, rfl⟩
  have hclosed : ∀ x ∈ verts, ∀ y ∈ syncProdAdj S₁ S₂ alphA alphB x, y ∈ verts :=
    fun _ _ y _ => hmemV y
  have hstarts : ∀ s ∈ [(S₁.start, S₂.start)], s ∈ verts := fun s _ => hmemV s
  simp only [decideSyncEquiv, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    bne_iff_ne]
  constructor
  · intro hno
    ext ⟨u, v⟩
    simp only [SyncFST.rel, Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    simp only [DFA.mem_accepts, DFA.eval, ExecSyncFST.toSyncFST, Set.mem_ofPred_eq]
    have hreach : (S₁.toSyncFST.dfa.evalFrom S₁.start (List.zip u v),
        S₂.toSyncFST.dfa.evalFrom S₂.start (List.zip u v)) ∈
        reachIter (syncProdAdj S₁ S₂ alphA alphB) verts.length [(S₁.start, S₂.start)] := by
      rw [mem_reachIter_len_iff hclosed hstarts]
      refine ⟨(S₁.start, S₂.start), List.mem_singleton_self _, ?_⟩
      exact (syncProdAdj_reachable_iff S₁ S₂ alphA alphB hA hB _ _).mpr ⟨List.zip u v, rfl, rfl⟩
    have hEq : S₁.accept (S₁.toSyncFST.dfa.evalFrom S₁.start (List.zip u v)) =
        S₂.accept (S₂.toSyncFST.dfa.evalFrom S₂.start (List.zip u v)) := by
      by_contra hne
      exact hno ⟨_, hreach, hne⟩
    change S₁.accept (S₁.toSyncFST.dfa.evalFrom S₁.start (List.zip u v)) = true ↔
      S₂.accept (S₂.toSyncFST.dfa.evalFrom S₂.start (List.zip u v)) = true
    rw [hEq]
  · intro hRel ⟨p, hp, hne⟩
    rw [mem_reachIter_len_iff hclosed hstarts] at hp
    rcases hp with ⟨_, hs, hgr⟩
    simp only [List.mem_singleton] at hs
    subst hs
    obtain ⟨w, h1, h2⟩ := (syncProdAdj_reachable_iff S₁ S₂ alphA alphB hA hB _ _).mp hgr
    let u := w.map Prod.fst
    let v := w.map Prod.snd
    have hlen : u.length = v.length := by simp [u, v]
    have hzip : List.zip u v = w := by
      change List.zip (w.map Prod.fst) (w.map Prod.snd) = w
      clear hlen h1 h2 u v
      induction w with
      | nil => rfl
      | cons ab w ih => simp [ih]
    have hiff : (u, v) ∈ S₁.toSyncFST.rel ↔ (u, v) ∈ S₂.toSyncFST.rel := by rw [hRel]
    simp only [SyncFST.rel, Set.mem_ofPred_eq, hlen, true_and, hzip, DFA.mem_accepts,
      DFA.eval] at hiff
    change S₁.accept (S₁.toSyncFST.dfa.evalFrom S₁.start w) = true ↔
      S₂.accept (S₂.toSyncFST.dfa.evalFrom S₂.start w) = true at hiff
    rw [h1, h2] at hiff
    exact hne (Bool.eq_iff_iff.mpr hiff)

/-- **Flagship Theorem 3 (`em65_decidable_emptiness_and_membership`):**
Summary bundle establishing constructive decidability of FST emptiness and word-pair membership
together with synchronous transducer Boolean algebra closure (`∪`, `∩`, `ᶜ`) and equivalence
decidability. -/
theorem em65_decidable_emptiness_and_membership [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : FST Q α β) (u : List α) (v : List β) :
    (decideFSTEmpty T = true ↔ T.rel = ∅) ∧
    (decideFSTMem T u v = true ↔ (u, v) ∈ T.rel) :=
  ⟨decideFSTEmpty_iff T, decideFSTMem_iff T u v⟩

end SynchronousAutomaticRelations

section NonClosureAndPCPSharpness

/-- Binary alphabet `{a, b}` used for the classical `{aⁿbⁿ}` intersection non-closure witness. -/
inductive AB : Type where
  -- First letter `a`.
  | a : AB
  -- Second letter `b`.
  | b : AB
  deriving DecidableEq

/-- `Fintype` instance for `AB`. -/
instance : Fintype AB where
  elems := {AB.a, AB.b}
  complete x := by cases x <;> simp

/-- First witness relation `R₁ = {(aⁿbᵐ, cⁿ) | n, m : ℕ}` (counting `a`s on the output tape). -/
def relR1 : Set (List AB × List Unit) :=
  {p | ∃ n m : ℕ, p = (List.replicate n AB.a ++ List.replicate m AB.b, List.replicate n ())}

/-- Second witness relation `R₂ = {(aᵐbⁿ, cⁿ) | m, n : ℕ}` (counting `b`s on the output tape). -/
def relR2 : Set (List AB × List Unit) :=
  {p | ∃ m n : ℕ, p = (List.replicate m AB.a ++ List.replicate n AB.b, List.replicate n ())}

/-- 2-state finite transducer recognizing `relR1`. -/
def fstR1 : FST (Fin 2) AB Unit where
  init := [0]
  accept := [0, 1]
  trans := [⟨0, [AB.a], [()], 0⟩, ⟨0, [], [], 1⟩, ⟨1, [AB.b], [], 1⟩]

/-- 2-state finite transducer recognizing `relR2`. -/
def fstR2 : FST (Fin 2) AB Unit where
  init := [0]
  accept := [0, 1]
  trans := [⟨0, [AB.a], [], 0⟩, ⟨0, [], [], 1⟩, ⟨1, [AB.b], [()], 1⟩]

private theorem fstR1_run_from_one {q : Fin 2} {u : List AB} {v : List Unit}
    (h : fstR1.Run 1 q u v) :
    q = 1 ∧ ∃ m : ℕ, u = List.replicate m AB.b ∧ v = [] := by
  generalize hs : (1 : Fin 2) = s at h
  induction h with
  | nil _ => exact ⟨rfl, 0, rfl, rfl⟩
  | step ht _ ih =>
      subst hs
      simp only [fstR1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with hEq | hEq | hEq
      · cases hEq
      · cases hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases ih rfl with ⟨rfl, m, rfl, rfl⟩
        exact ⟨rfl, m + 1, by simp [List.replicate_succ], rfl⟩

private theorem fstR1_run_from_zero {q : Fin 2} {u : List AB} {v : List Unit}
    (h : fstR1.Run 0 q u v) :
    ∃ n m : ℕ, u = List.replicate n AB.a ++ List.replicate m AB.b ∧ v = List.replicate n () := by
  generalize hs : (0 : Fin 2) = s at h
  induction h with
  | nil _ => exact ⟨0, 0, rfl, rfl⟩
  | step ht hr ih =>
      subst hs
      simp only [fstR1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with hEq | hEq | hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases ih rfl with ⟨n, m, rfl, rfl⟩
        exact ⟨n + 1, m, by simp [List.replicate_succ], by simp [List.replicate_succ]⟩
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases fstR1_run_from_one hr with ⟨_, m, rfl, rfl⟩
        exact ⟨0, m, by simp, rfl⟩
      · cases hEq

/-- `fstR1` recognizes `relR1` exactly. -/
theorem fstR1_rel : fstR1.rel = relR1 := by
  ext ⟨u, v⟩
  simp only [FST.rel, relR1, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨q₀, hq₀, _, _, hrun⟩
    simp only [fstR1, List.mem_singleton] at hq₀
    subst hq₀
    exact fstR1_run_from_zero hrun
  · rintro ⟨n, m, rfl, rfl⟩
    refine ⟨0, by simp [fstR1], 1, by simp [fstR1], ?_⟩
    have ha : ∀ k : ℕ, fstR1.Run 0 0 (List.replicate k AB.a) (List.replicate k ()) := by
      intro k
      induction k with
      | zero => exact FST.Run.nil 0
      | succ k ih =>
          rw [List.replicate_succ, List.replicate_succ]
          exact FST.Run.step (q₁ := 0) (q₂ := 0) (u₁ := [AB.a]) (v₁ := [()])
            (by simp [fstR1]) ih
    have hb : ∀ k : ℕ, fstR1.Run 1 1 (List.replicate k AB.b) [] := by
      intro k
      induction k with
      | zero => exact FST.Run.nil 1
      | succ k ih =>
          rw [List.replicate_succ]
          simpa using FST.Run.step (q₁ := 1) (q₂ := 1) (u₁ := [AB.b]) (v₁ := [])
            (by simp [fstR1]) ih
    have hmid : fstR1.Run 0 1 (List.replicate m AB.b) [] := by
      simpa using FST.Run.step (q₁ := 0) (q₂ := 1) (u₁ := []) (v₁ := [])
        (by simp [fstR1]) (hb m)
    simpa using (ha n).append hmid

/-- `relR1` is a rational relation. -/
theorem isRationalRel_R1 : IsRationalRel relR1 :=
  ⟨Fin 2, inferInstance, fstR1, fstR1_rel⟩

private theorem fstR2_run_from_one {q : Fin 2} {u : List AB} {v : List Unit}
    (h : fstR2.Run 1 q u v) :
    q = 1 ∧ ∃ n : ℕ, u = List.replicate n AB.b ∧ v = List.replicate n () := by
  generalize hs : (1 : Fin 2) = s at h
  induction h with
  | nil _ => exact ⟨rfl, 0, rfl, rfl⟩
  | step ht _ ih =>
      subst hs
      simp only [fstR2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with hEq | hEq | hEq
      · cases hEq
      · cases hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases ih rfl with ⟨rfl, n, rfl, rfl⟩
        exact ⟨rfl, n + 1, by simp [List.replicate_succ], by simp [List.replicate_succ]⟩

private theorem fstR2_run_from_zero {q : Fin 2} {u : List AB} {v : List Unit}
    (h : fstR2.Run 0 q u v) :
    ∃ m n : ℕ, u = List.replicate m AB.a ++ List.replicate n AB.b ∧ v = List.replicate n () := by
  generalize hs : (0 : Fin 2) = s at h
  induction h with
  | nil _ => exact ⟨0, 0, rfl, rfl⟩
  | step ht hr ih =>
      subst hs
      simp only [fstR2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with hEq | hEq | hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases ih rfl with ⟨m, n, rfl, rfl⟩
        exact ⟨m + 1, n, by simp [List.replicate_succ], rfl⟩
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases fstR2_run_from_one hr with ⟨_, n, rfl, rfl⟩
        exact ⟨0, n, by simp, rfl⟩
      · cases hEq

/-- `fstR2` recognizes `relR2` exactly. -/
theorem fstR2_rel : fstR2.rel = relR2 := by
  ext ⟨u, v⟩
  simp only [FST.rel, relR2, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨q₀, hq₀, _, _, hrun⟩
    simp only [fstR2, List.mem_singleton] at hq₀
    subst hq₀
    exact fstR2_run_from_zero hrun
  · rintro ⟨m, n, rfl, rfl⟩
    refine ⟨0, by simp [fstR2], 1, by simp [fstR2], ?_⟩
    have ha : ∀ k : ℕ, fstR2.Run 0 0 (List.replicate k AB.a) [] := by
      intro k
      induction k with
      | zero => exact FST.Run.nil 0
      | succ k ih =>
          rw [List.replicate_succ]
          simpa using FST.Run.step (q₁ := 0) (q₂ := 0) (u₁ := [AB.a]) (v₁ := [])
            (by simp [fstR2]) ih
    have hb : ∀ k : ℕ, fstR2.Run 1 1 (List.replicate k AB.b) (List.replicate k ()) := by
      intro k
      induction k with
      | zero => exact FST.Run.nil 1
      | succ k ih =>
          rw [List.replicate_succ, List.replicate_succ]
          exact FST.Run.step (q₁ := 1) (q₂ := 1) (u₁ := [AB.b]) (v₁ := [()])
            (by simp [fstR2]) ih
    have hmid : fstR2.Run 0 1 (List.replicate n AB.b) (List.replicate n ()) := by
      simpa using FST.Run.step (q₁ := 0) (q₂ := 1) (u₁ := []) (v₁ := [])
        (by simp [fstR2]) (hb n)
    simpa using (ha m).append hmid

/-- `relR2` is a rational relation. -/
theorem isRationalRel_R2 : IsRationalRel relR2 :=
  ⟨Fin 2, inferInstance, fstR2, fstR2_rel⟩

/-- Uniqueness of `(n, m)` in `aⁿbᵐ`. -/
theorem replicate_ab_inj {n₁ m₁ n₂ m₂ : ℕ}
    (h : List.replicate n₁ AB.a ++ List.replicate m₁ AB.b =
      List.replicate n₂ AB.a ++ List.replicate m₂ AB.b) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have hca : (List.replicate n₁ AB.a ++ List.replicate m₁ AB.b).count AB.a =
      (List.replicate n₂ AB.a ++ List.replicate m₂ AB.b).count AB.a :=
    congrArg (List.count AB.a) h
  have hcb : (List.replicate n₁ AB.a ++ List.replicate m₁ AB.b).count AB.b =
      (List.replicate n₂ AB.a ++ List.replicate m₂ AB.b).count AB.b :=
    congrArg (List.count AB.b) h
  simp only [List.count_append, List.count_replicate] at hca hcb
  exact ⟨by simpa using hca, by simpa using hcb⟩

/-- Exact characterization of `relR1 ∩ relR2 = {(aⁿbⁿ, cⁿ) | n : ℕ}`. -/
theorem relR1_inter_relR2 :
    relR1 ∩ relR2 =
      {p | ∃ n : ℕ, p = (List.replicate n AB.a ++ List.replicate n AB.b, List.replicate n ())} := by
  ext ⟨u, v⟩
  simp only [Set.mem_inter_iff, relR1, relR2, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨n₁, m₁, rfl, rfl⟩, ⟨m₂, n₂, hu, hv⟩⟩
    have hn : n₁ = n₂ := by
      have hlen := congrArg List.length hv
      simpa using hlen
    obtain ⟨_, hm'⟩ := replicate_ab_inj hu
    exact ⟨n₁, by rw [hm', ← hn], rfl⟩
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨⟨n, n, rfl, rfl⟩, ⟨n, n, rfl, rfl⟩⟩

/-- The classic non-regular context-free language `{aⁿbⁿ | n : ℕ}`. -/
def anbnLang : Language AB :=
  {w | ∃ n : ℕ, w = List.replicate n AB.a ++ List.replicate n AB.b}

/-- The domain of `relR1 ∩ relR2` is `anbnLang`. -/
theorem relDomain_R1_inter_R2 : relDomain (relR1 ∩ relR2) = anbnLang := by
  ext u
  rw [relR1_inter_relR2]
  simp only [relDomain, anbnLang, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨v, n, rfl, _⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n (), n, rfl, rfl⟩

/-- `anbnLang = {aⁿbⁿ}` is NOT regular (proved unconditionally via Mathlib's `DFA.pumping_lemma`). -/
theorem anbnLang_not_regular : ¬ anbnLang.IsRegular := by
  rintro ⟨Q, hFQ, M, hM⟩
  let _ := hFQ
  let p : ℕ := Fintype.card Q
  let w : List AB := List.replicate p AB.a ++ List.replicate p AB.b
  have hw : w ∈ M.accepts := by
    rw [hM]
    exact ⟨p, rfl⟩
  have hlen : Fintype.card Q ≤ w.length := by
    simp only [w, List.length_append, List.length_replicate, p]
    omega
  obtain ⟨x, y, z, hwEq, hxy, hyne, hpump⟩ := M.pumping_lemma hw hlen
  have hxz_mem : x ++ z ∈ M.accepts := by
    apply hpump
    change x ++ z ∈ ({x} * KStar.kstar {y} * {z} : Language AB)
    rw [Language.mem_mul]
    refine ⟨x ++ [], ?_, z, Set.mem_singleton z, by simp⟩
    rw [Language.mem_mul]
    exact ⟨x, Set.mem_singleton x, [], Language.nil_mem_kstar _, rfl⟩
  rw [hM] at hxz_mem
  rcases hxz_mem with ⟨k, hxz⟩
  -- Since `x.length + y.length ≤ p`, every letter in `x ++ y` is `AB.a`.
  have hxy_pref : ∀ i (hi : i < (x ++ y).length), (x ++ y)[i] = AB.a := by
    intro i hi
    have hiw : i < w.length := by
      rw [hwEq, List.length_append]
      omega
    have h1 : (x ++ y)[i] = w[i] := by
      have hget : ((x ++ y) ++ z)[i]'(by rw [← hwEq]; exact hiw) = (x ++ y)[i] :=
        List.getElem_append_left hi
      simpa [hwEq] using hget.symm
    have h2 : w[i] = AB.a := by
      have hip : i < (List.replicate p AB.a).length := by
        simp only [List.length_replicate]
        simp only [List.length_append] at hi
        omega
      have hget : (List.replicate p AB.a ++ List.replicate p AB.b)[i]'hiw =
          (List.replicate p AB.a)[i] :=
        List.getElem_append_left hip
      simpa [w] using hget
    exact h1.trans h2
  have hy_all_a : ∀ c ∈ y, c = AB.a := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hidx : x.length + j < (x ++ y).length := by
      simp only [List.length_append]
      omega
    have hget : (x ++ y)[x.length + j]'hidx = y[x.length + j - x.length]'(by omega) :=
      List.getElem_append_right (by omega)
    have hEq := hxy_pref (x.length + j) hidx
    simpa [Nat.add_sub_cancel_left] using hget.symm.trans hEq
  have hy_rep : y = List.replicate y.length AB.a := List.eq_replicate_iff.mpr ⟨rfl, hy_all_a⟩
  have hcount_b_y : y.count AB.b = 0 := by
    rw [hy_rep, List.count_replicate]
    simp
  have hcount_a_y : y.count AB.a = y.length := by
    rw [hy_rep, List.count_replicate]
    simp
  have hcb_w : w.count AB.b = p := by
    simp [w, List.count_append, List.count_replicate]
  have hca_w : w.count AB.a = p := by
    simp [w, List.count_append, List.count_replicate]
  have hcb_xz : (x ++ z).count AB.b = p := by
    have h1 := congrArg (List.count AB.b) hwEq
    simp only [hcb_w, List.count_append, hcount_b_y, Nat.add_zero] at h1
    rw [List.count_append]
    omega
  have hca_xz : (x ++ z).count AB.a + y.length = p := by
    have h1 := congrArg (List.count AB.a) hwEq
    simp only [hca_w, List.count_append, hcount_a_y] at h1
    rw [List.count_append]
    omega
  have hcb_k : (x ++ z).count AB.b = k := by
    rw [hxz]
    simp [List.count_append, List.count_replicate]
  have hca_k : (x ++ z).count AB.a = k := by
    rw [hxz]
    simp [List.count_append, List.count_replicate]
  have hylen_pos : 0 < y.length := List.length_pos_of_ne_nil hyne
  omega

/-- **Sharpness 1a — Rational Relations Are NOT Closed Under Intersection:**
Both `relR1` and `relR2` are rational, yet `relR1 ∩ relR2` is NOT rational. -/
theorem em65_rational_not_closed_inter :
    IsRationalRel relR1 ∧ IsRationalRel relR2 ∧ ¬ IsRationalRel (relR1 ∩ relR2) := by
  refine ⟨isRationalRel_R1, isRationalRel_R2, fun hRat => ?_⟩
  have hReg := fstDomain_isRegular hRat
  rw [relDomain_R1_inter_R2] at hReg
  exact anbnLang_not_regular hReg

/-- **Sharpness 1b — Rational Relations Are NOT Closed Under Complement:**
By De Morgan's law and closure under union, closure under complement would imply closure under
intersection, contradicting `em65_rational_not_closed_inter`. -/
theorem em65_rational_not_closed_compl :
    ¬ (∀ R : Set (List AB × List Unit), IsRationalRel R → IsRationalRel Rᶜ) := by
  intro hCompl
  have h1 : IsRationalRel relR1ᶜ := hCompl relR1 isRationalRel_R1
  have h2 : IsRationalRel relR2ᶜ := hCompl relR2 isRationalRel_R2
  have hunion : IsRationalRel (relR1ᶜ ∪ relR2ᶜ) := isRationalRel_union h1 h2
  have hinter : IsRationalRel (relR1ᶜ ∪ relR2ᶜ)ᶜ := hCompl _ hunion
  have hdm : (relR1ᶜ ∪ relR2ᶜ)ᶜ = relR1 ∩ relR2 := by
    ext p
    simp
  rw [hdm] at hinter
  exact em65_rational_not_closed_inter.2.2 hinter

/-- A Post Correspondence Problem (PCP) instance over alphabet `α`: a finite list of domino
pairs `(top, bottom)`. -/
abbrev PCPInstance (α : Type) : Type :=
  List (List α × List α)

/-- A PCP instance `P` has a solution iff there is a non-empty sequence of tile indices whose
concatenated top words equal its concatenated bottom words. -/
def PCPHasSolution {α : Type} (P : PCPInstance α) : Prop :=
  ∃ idxs : List (Fin P.length),
    idxs ≠ [] ∧
    idxs.flatMap (fun i => (P[i]).1) = idxs.flatMap (fun i => (P[i]).2)

/-- Constructive 2-state transducer `pcpFST P` accepting all non-empty tile-sequence pairs
`{(u_{i₁}⋯u_{iₖ}, v_{i₁}⋯v_{iₖ}) | k ≥ 1}`. -/
def pcpFST {α : Type} (P : PCPInstance α) : FST Bool α α where
  init := [false]
  accept := [true]
  trans := P.flatMap (fun tile =>
    [⟨false, tile.1, tile.2, true⟩, ⟨true, tile.1, tile.2, true⟩])

private theorem pcpFST_run_from_true {α : Type} (P : PCPInstance α)
    {q : Bool} {u v : List α} (h : (pcpFST P).Run true q u v) :
    q = true ∧ ∃ idxs : List (Fin P.length),
      u = idxs.flatMap (fun i => (P[i]).1) ∧ v = idxs.flatMap (fun i => (P[i]).2) := by
  generalize hs : true = s at h
  induction h with
  | nil _ => exact ⟨rfl, [], rfl, rfl⟩
  | step ht _ ih =>
      subst hs
      simp only [pcpFST, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨tile, htile, hEq | hEq⟩
      · cases hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases ih rfl with ⟨rfl, idxs, rfl, rfl⟩
        obtain ⟨idx, hlt, htileEq⟩ := List.getElem_of_mem htile
        refine ⟨rfl, ⟨idx, hlt⟩ :: idxs, ?_, ?_⟩
        · simp [List.flatMap_cons, htileEq]
        · simp [List.flatMap_cons, htileEq]

private theorem pcpFST_run_from_false {α : Type} (P : PCPInstance α)
    {u v : List α} (h : (pcpFST P).Run false true u v) :
    ∃ idxs : List (Fin P.length), idxs ≠ [] ∧
      u = idxs.flatMap (fun i => (P[i]).1) ∧ v = idxs.flatMap (fun i => (P[i]).2) := by
  generalize h1 : false = s₁ at h
  generalize h2 : true = s₂ at h
  cases h with
  | nil _ =>
      rw [← h1] at h2
      cases h2
  | step ht hr =>
      subst h1 h2
      simp only [pcpFST, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨tile, htile, hEq | hEq⟩
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases pcpFST_run_from_true P hr with ⟨_, idxs, rfl, rfl⟩
        obtain ⟨idx, hlt, htileEq⟩ := List.getElem_of_mem htile
        refine ⟨⟨idx, hlt⟩ :: idxs, List.cons_ne_nil _ _, ?_, ?_⟩
        · simp [List.flatMap_cons, htileEq]
        · simp [List.flatMap_cons, htileEq]
      · cases hEq

private theorem pcpFST_run_of_idxs {α : Type} (P : PCPInstance α) :
    ∀ (idxs : List (Fin P.length)),
      (pcpFST P).Run true true
        (idxs.flatMap (fun i => (P[i]).1))
        (idxs.flatMap (fun i => (P[i]).2))
  | [] => FST.Run.nil true
  | i :: idxs => by
      have hmem : ⟨true, (P[i]).1, (P[i]).2, true⟩ ∈ (pcpFST P).trans := by
        simp only [pcpFST, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨P[i], List.getElem_mem i.isLt, Or.inr rfl⟩
      exact FST.Run.step hmem (pcpFST_run_of_idxs P idxs)

/-- **Sharpness 2 — Exact PCP-to-FST-Intersection Reduction (`pcp_iff_fst_inter_id_nonempty`):**
A Post Correspondence Problem instance `P` has a solution iff `(pcpFST P).rel ∩ idRel α` is
non-empty. -/
theorem pcp_iff_fst_inter_id_nonempty {α : Type} (P : PCPInstance α) :
    PCPHasSolution P ↔ ((pcpFST P).rel ∩ idRel α).Nonempty := by
  constructor
  · rintro ⟨idxs, hne, hEq⟩
    cases idxs with
    | nil => exact (hne rfl).elim
    | cons i rest =>
        refine ⟨((i :: rest).flatMap (fun j => (P[j]).1),
          (i :: rest).flatMap (fun j => (P[j]).2)), ?_, ?_⟩
        · refine ⟨false, by simp [pcpFST], true, by simp [pcpFST], ?_⟩
          have hfirst : ⟨false, (P[i]).1, (P[i]).2, true⟩ ∈ (pcpFST P).trans := by
            simp only [pcpFST, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨P[i], List.getElem_mem i.isLt, Or.inl rfl⟩
          exact FST.Run.step hfirst (pcpFST_run_of_idxs P rest)
        · exact hEq
  · rintro ⟨⟨u, v⟩, ⟨q₀, hq₀, qf, hqf, hrun⟩, huv⟩
    simp only [pcpFST, List.mem_singleton] at hq₀ hqf
    subst hq₀ hqf
    change u = v at huv
    subst huv
    obtain ⟨idxs, hne, hu, hv⟩ := pcpFST_run_from_false P hrun
    exact ⟨idxs, hne, hu.symm.trans hv⟩

/-- Two-rational-relations intersection form of the PCP reduction over any finite alphabet. -/
theorem pcp_rational_inter_reduction {α : Type} [Fintype α] (P : PCPInstance α) :
    IsRationalRel (pcpFST P).rel ∧ IsRationalRel (idRel α) ∧
      (PCPHasSolution P ↔ ((pcpFST P).rel ∩ idRel α).Nonempty) :=
  ⟨⟨Bool, inferInstance, pcpFST P, rfl⟩, isRationalRel_id α, pcp_iff_fst_inter_id_nonempty P⟩

/-- Inequality word relation `{(u, v) | u ≠ v}` over `List α`. -/
def neqRel (α : Type) : Set (List α × List α) :=
  {p | p.1 ≠ p.2}

/-- 4-state transducer recognizing word inequality `neqRel α` over any finite alphabet `α`:
state `0` matches a common prefix, state `1` absorbs a strictly longer left suffix, state `2`
absorbs a strictly longer right suffix, and state `3` absorbs arbitrary suffixes after a letter
mismatch `a ≠ b`. -/
noncomputable def fstNeq (α : Type) [Fintype α] [DecidableEq α] : FST (Fin 4) α α where
  init := [0]
  accept := [1, 2, 3]
  trans :=
    (Finset.univ : Finset α).toList.map (fun a => ⟨0, [a], [a], 0⟩) ++
    (((Finset.univ : Finset α) ×ˢ (Finset.univ : Finset α)).toList.filter
      (fun p => decide (p.1 ≠ p.2))).map (fun p => ⟨0, [p.1], [p.2], 3⟩) ++
    (Finset.univ : Finset α).toList.flatMap (fun a =>
      [⟨0, [a], [], 1⟩, ⟨1, [a], [], 1⟩, ⟨0, [], [a], 2⟩, ⟨2, [], [a], 2⟩,
       ⟨3, [a], [], 3⟩, ⟨3, [], [a], 3⟩])

private theorem fstNeq_mem_trans {α : Type} [Fintype α] [DecidableEq α]
    {tr : Trans (Fin 4) α α} (ht : tr ∈ (fstNeq α).trans) :
    (∃ a : α, tr = ⟨0, [a], [a], 0⟩) ∨
    (∃ a b : α, a ≠ b ∧ tr = ⟨0, [a], [b], 3⟩) ∨
    (∃ a : α, tr = ⟨0, [a], [], 1⟩ ∨ tr = ⟨1, [a], [], 1⟩ ∨
      tr = ⟨0, [], [a], 2⟩ ∨ tr = ⟨2, [], [a], 2⟩ ∨
      tr = ⟨3, [a], [], 3⟩ ∨ tr = ⟨3, [], [a], 3⟩) := by
  simp only [fstNeq, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_product, Finset.mem_univ, and_self, true_and,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (⟨a, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨a, ha⟩
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr (Or.inl ⟨a, b, hab, rfl⟩)
  · exact Or.inr (Or.inr ⟨a, ha⟩)

private theorem fstNeq_run_from_one {α : Type} [Fintype α] [DecidableEq α]
    {q : Fin 4} {u v : List α} (h : (fstNeq α).Run 1 q u v) : v = [] := by
  generalize hs : (1 : Fin 4) = s at h
  induction h with
  | nil _ => rfl
  | step ht _ ih =>
      subst hs
      rcases fstNeq_mem_trans ht with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩ |
        ⟨_, hEq | hEq | hEq | hEq | hEq | hEq⟩
      · cases hEq
      · cases hEq
      · cases hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        simpa using ih rfl
      · cases hEq
      · cases hEq
      · cases hEq
      · cases hEq

private theorem fstNeq_run_from_two {α : Type} [Fintype α] [DecidableEq α]
    {q : Fin 4} {u v : List α} (h : (fstNeq α).Run 2 q u v) : u = [] := by
  generalize hs : (2 : Fin 4) = s at h
  induction h with
  | nil _ => rfl
  | step ht _ ih =>
      subst hs
      rcases fstNeq_mem_trans ht with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩ |
        ⟨_, hEq | hEq | hEq | hEq | hEq | hEq⟩
      · cases hEq
      · cases hEq
      · cases hEq
      · cases hEq
      · cases hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        simpa using ih rfl
      · cases hEq
      · cases hEq

private theorem fstNeq_run_from_zero {α : Type} [Fintype α] [DecidableEq α]
    {q : Fin 4} {u v : List α} (h : (fstNeq α).Run 0 q u v) (hq : q ∈ ([1, 2, 3] : List (Fin 4))) :
    u ≠ v := by
  generalize hs : (0 : Fin 4) = s at h
  induction h with
  | nil _ =>
      subst hs
      simp at hq
  | step ht hr ih =>
      subst hs
      rcases fstNeq_mem_trans ht with ⟨a, hEq⟩ | ⟨a, b, hab, hEq⟩ |
        ⟨a, hEq | hEq | hEq | hEq | hEq | hEq⟩
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        intro hEqUv
        simp only [List.singleton_append, List.cons.injEq] at hEqUv
        exact ih hq rfl hEqUv.2
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        intro hEqUv
        simp only [List.singleton_append, List.cons.injEq] at hEqUv
        exact hab hEqUv.1
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        have hv : _ = [] := fstNeq_run_from_one hr
        rw [hv]
        simp
      · cases hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        have hu : _ = [] := fstNeq_run_from_two hr
        rw [hu]
        simp
      · cases hEq
      · cases hEq
      · cases hEq

/-- `fstNeq α` recognizes the exact word-inequality relation `neqRel α`. -/
theorem fstNeq_rel (α : Type) [Fintype α] [DecidableEq α] : (fstNeq α).rel = neqRel α := by
  have h1 : ∀ u : List α, (fstNeq α).Run 1 1 u [] := by
    intro u
    induction u with
    | nil => exact FST.Run.nil 1
    | cons a u ih =>
        have ht : ⟨1, [a], [], 1⟩ ∈ (fstNeq α).trans := by
          simp only [fstNeq, List.mem_append, List.mem_flatMap, Finset.mem_toList,
            Finset.mem_univ, true_and, List.mem_cons]
          exact Or.inr ⟨a, Or.inr (Or.inl rfl)⟩
        simpa using FST.Run.step ht ih
  have h2 : ∀ v : List α, (fstNeq α).Run 2 2 [] v := by
    intro v
    induction v with
    | nil => exact FST.Run.nil 2
    | cons b v ih =>
        have ht : ⟨2, [], [b], 2⟩ ∈ (fstNeq α).trans := by
          simp only [fstNeq, List.mem_append, List.mem_flatMap, Finset.mem_toList,
            Finset.mem_univ, true_and, List.mem_cons]
          exact Or.inr ⟨b, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        simpa using FST.Run.step ht ih
  have h3 : ∀ (u v : List α), (fstNeq α).Run 3 3 u v := by
    intro u v
    induction u with
    | nil =>
        induction v with
        | nil => exact FST.Run.nil 3
        | cons b v ihv =>
            have ht : ⟨3, [], [b], 3⟩ ∈ (fstNeq α).trans := by
              simp only [fstNeq, List.mem_append, List.mem_flatMap, Finset.mem_toList,
                Finset.mem_univ, true_and, List.mem_cons]
              exact Or.inr ⟨b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
            simpa using FST.Run.step ht ihv
    | cons a u ihu =>
        have ht : ⟨3, [a], [], 3⟩ ∈ (fstNeq α).trans := by
          simp only [fstNeq, List.mem_append, List.mem_flatMap, Finset.mem_toList,
            Finset.mem_univ, true_and, List.mem_cons]
          exact Or.inr ⟨a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
        simpa using FST.Run.step ht ihu
  ext ⟨u, v⟩
  simp only [FST.rel, neqRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    simp only [fstNeq, List.mem_singleton] at hq₀
    subst hq₀
    exact fstNeq_run_from_zero hrun hqf
  · intro hne
    refine ⟨0, by simp [fstNeq], ?_⟩
    induction u generalizing v with
    | nil =>
        cases v with
        | nil => exact (hne rfl).elim
        | cons b v =>
            have ht : ⟨0, [], [b], 2⟩ ∈ (fstNeq α).trans := by
              simp only [fstNeq, List.mem_append, List.mem_flatMap, Finset.mem_toList,
                Finset.mem_univ, true_and, List.mem_cons]
              exact Or.inr ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩
            exact ⟨2, by simp [fstNeq], by simpa using FST.Run.step ht (h2 v)⟩
    | cons a u ih =>
        cases v with
        | nil =>
            have ht : ⟨0, [a], [], 1⟩ ∈ (fstNeq α).trans := by
              simp only [fstNeq, List.mem_append, List.mem_flatMap, Finset.mem_toList,
                Finset.mem_univ, true_and, List.mem_cons]
              exact Or.inr ⟨a, Or.inl rfl⟩
            exact ⟨1, by simp [fstNeq], by simpa using FST.Run.step ht (h1 u)⟩
        | cons b v =>
            by_cases hab : a = b
            · subst hab
              have hne' : u ≠ v := fun h => hne (congrArg (a :: ·) h)
              rcases ih v hne' with ⟨qf, hqf, hrun⟩
              have ht : ⟨0, [a], [a], 0⟩ ∈ (fstNeq α).trans := by
                simp only [fstNeq, List.mem_append, List.mem_map, Finset.mem_toList,
                  Finset.mem_univ, true_and]
                exact Or.inl (Or.inl ⟨a, rfl⟩)
              exact ⟨qf, hqf, FST.Run.step ht hrun⟩
            · have ht : ⟨0, [a], [b], 3⟩ ∈ (fstNeq α).trans := by
                simp only [fstNeq, List.mem_append, List.mem_map, List.mem_filter,
                  Finset.mem_toList, Finset.mem_product, Finset.mem_univ, and_self, true_and,
                  decide_eq_true_eq]
                exact Or.inl (Or.inr ⟨(a, b), hab, rfl⟩)
              exact ⟨3, by simp [fstNeq], FST.Run.step ht (h3 u v)⟩

/-- Word inequality `neqRel α` over any finite alphabet is a rational relation. -/
theorem isRationalRel_neq (α : Type) [Fintype α] [DecidableEq α] : IsRationalRel (neqRel α) :=
  ⟨Fin 4, inferInstance, fstNeq α, fstNeq_rel α⟩

/-- Transducer mapping each non-empty tile-index sequence `idxs` to its projected word
`idxs.flatMap (fun i => side (P[i]))`. -/
def pcpProjFST {α : Type} (P : PCPInstance α) (side : List α × List α → List α) :
    FST Bool (Fin P.length) α where
  init := [false]
  accept := [true]
  trans := (List.finRange P.length).flatMap (fun i =>
    [⟨false, [i], side (P[i]), true⟩, ⟨true, [i], side (P[i]), true⟩])

private theorem pcpProjFST_run_from_true {α : Type} (P : PCPInstance α)
    (side : List α × List α → List α) {q : Bool} {idxs : List (Fin P.length)} {w : List α}
    (h : (pcpProjFST P side).Run true q idxs w) :
    q = true ∧ w = idxs.flatMap (fun i => side (P[i])) := by
  generalize hs : true = s at h
  induction h with
  | nil _ => exact ⟨rfl, rfl⟩
  | step ht _ ih =>
      subst hs
      simp only [pcpProjFST, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with ⟨i, hEq | hEq⟩
      · cases hEq
      · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
        rcases ih rfl with ⟨rfl, rfl⟩
        simp

/-- `pcpProjFST P side` recognizes `{(idxs, idxs.flatMap (side ∘ P)) | idxs ≠ []}`. -/
theorem pcpProjFST_rel {α : Type} (P : PCPInstance α) (side : List α × List α → List α) :
    (pcpProjFST P side).rel =
      {p | p.1 ≠ [] ∧ p.2 = p.1.flatMap (fun i => side (P[i]))} := by
  have hrun_true : ∀ idxs : List (Fin P.length),
      (pcpProjFST P side).Run true true idxs (idxs.flatMap (fun i => side (P[i]))) := by
    intro idxs
    induction idxs with
    | nil => exact FST.Run.nil true
    | cons i idxs ih =>
        have ht : ⟨true, [i], side (P[i]), true⟩ ∈ (pcpProjFST P side).trans := by
          simp only [pcpProjFST, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
          exact ⟨i, Or.inr (Or.inl rfl)⟩
        exact FST.Run.step ht ih
  ext ⟨idxs, w⟩
  simp only [FST.rel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    simp only [pcpProjFST, List.mem_singleton] at hq₀ hqf
    subst hq₀ hqf
    generalize h1 : false = s₁ at hrun
    generalize h2 : true = s₂ at hrun
    cases hrun with
    | nil _ =>
        rw [← h1] at h2
        cases h2
    | step ht hr =>
        subst h1 h2
        simp only [pcpProjFST, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with ⟨i, hEq | hEq⟩
        · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
          rcases pcpProjFST_run_from_true P side hr with ⟨_, rfl⟩
          exact ⟨List.cons_ne_nil _ _, by simp⟩
        · cases hEq
  · rintro ⟨hne, rfl⟩
    cases idxs with
    | nil => exact (hne rfl).elim
    | cons i idxs =>
        refine ⟨false, by simp [pcpProjFST], true, by simp [pcpProjFST], ?_⟩
        have ht : ⟨false, [i], side (P[i]), true⟩ ∈ (pcpProjFST P side).trans := by
          simp only [pcpProjFST, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
          exact ⟨i, Or.inl rfl⟩
        exact FST.Run.step ht (hrun_true idxs)

/-- Non-empty index universal relation `{(idxs, w) | idxs ≠ []}` for a PCP instance `P`. -/
def pcpNonEmptyUnivRel {α : Type} (P : PCPInstance α) : Set (List (Fin P.length) × List α) :=
  {p | p.1 ≠ []}

/-- 2-state transducer recognizing `pcpNonEmptyUnivRel P` over any finite alphabet `α`. -/
noncomputable def pcpNonEmptyUnivFST {α : Type} [Fintype α] (P : PCPInstance α) :
    FST Bool (Fin P.length) α where
  init := [false]
  accept := [true]
  trans :=
    (List.finRange P.length).flatMap (fun i =>
      [⟨false, [i], [], true⟩, ⟨true, [i], [], true⟩]) ++
    (Finset.univ : Finset α).toList.map (fun a => ⟨true, [], [a], true⟩)

/-- `pcpNonEmptyUnivFST P` recognizes `pcpNonEmptyUnivRel P`. -/
theorem pcpNonEmptyUnivFST_rel {α : Type} [Fintype α] (P : PCPInstance α) :
    (pcpNonEmptyUnivFST P).rel = pcpNonEmptyUnivRel P := by
  have hrun_idxs : ∀ idxs : List (Fin P.length), (pcpNonEmptyUnivFST P).Run true true idxs [] := by
    intro idxs
    induction idxs with
    | nil => exact FST.Run.nil true
    | cons i idxs ih =>
        have ht : ⟨true, [i], [], true⟩ ∈ (pcpNonEmptyUnivFST P).trans := by
          simp only [pcpNonEmptyUnivFST, List.mem_append, List.mem_flatMap, List.mem_finRange,
            true_and, List.mem_cons]
          exact Or.inl ⟨i, Or.inr (Or.inl rfl)⟩
        simpa using FST.Run.step ht ih
  have hrun_w : ∀ w : List α, (pcpNonEmptyUnivFST P).Run true true [] w := by
    intro w
    induction w with
    | nil => exact FST.Run.nil true
    | cons a w ih =>
        have ht : ⟨true, [], [a], true⟩ ∈ (pcpNonEmptyUnivFST P).trans := by
          simp only [pcpNonEmptyUnivFST, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨a, rfl⟩
        simpa using FST.Run.step ht ih
  ext ⟨idxs, w⟩
  simp only [FST.rel, pcpNonEmptyUnivRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    simp only [pcpNonEmptyUnivFST, List.mem_singleton] at hq₀ hqf
    subst hq₀ hqf
    generalize h1 : false = s₁ at hrun
    generalize h2 : true = s₂ at hrun
    cases hrun with
    | nil _ =>
        rw [← h1] at h2
        cases h2
    | step ht _ =>
        subst h1 h2
        simp only [pcpNonEmptyUnivFST, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Finset.mem_toList,
          Finset.mem_univ] at ht
        rcases ht with ⟨i, hEq | hEq⟩ | ⟨_, hEq⟩
        · rcases Trans.mk.inj hEq with ⟨_, rfl, rfl, rfl⟩
          exact List.cons_ne_nil _ _
        · cases hEq
        · cases hEq
  · intro hne
    cases idxs with
    | nil => exact (hne rfl).elim
    | cons i idxs =>
        refine ⟨false, by simp [pcpNonEmptyUnivFST], true, by simp [pcpNonEmptyUnivFST], ?_⟩
        have ht : ⟨false, [i], [], true⟩ ∈ (pcpNonEmptyUnivFST P).trans := by
          simp only [pcpNonEmptyUnivFST, List.mem_append, List.mem_flatMap, List.mem_finRange,
            true_and, List.mem_cons]
          exact Or.inl ⟨i, Or.inl rfl⟩
        have hstep : (pcpNonEmptyUnivFST P).Run false true (i :: idxs) [] := by
          simpa using FST.Run.step ht (hrun_idxs idxs)
        simpa using hstep.append (hrun_w w)

/-- Rational mismatch relation `{(idxs, w) | idxs ≠ [] ∧ (top(idxs) ≠ w ∨ bot(idxs) ≠ w)}`
for reducing PCP directly to rational-relation equivalence. -/
def pcpMismatchRel {α : Type} (P : PCPInstance α) : Set (List (Fin P.length) × List α) :=
  relComp (pcpProjFST P Prod.fst).rel (neqRel α) ∪
  relComp (pcpProjFST P Prod.snd).rel (neqRel α)

/-- `pcpMismatchRel P` is a rational relation for any finite alphabet `α`. -/
theorem isRationalRel_pcpMismatchRel {α : Type} [Fintype α] [DecidableEq α] (P : PCPInstance α) :
    IsRationalRel (pcpMismatchRel P) :=
  isRationalRel_union
    (em65_composition_rational ⟨Bool, inferInstance, pcpProjFST P Prod.fst, rfl⟩
      (isRationalRel_neq α))
    (em65_composition_rational ⟨Bool, inferInstance, pcpProjFST P Prod.snd, rfl⟩
      (isRationalRel_neq α))

/-- **Sharpness 2b — Exact PCP-to-Rational-Equivalence Reduction (`pcp_iff_rational_equiv`):**
For any PCP instance `P` over a finite alphabet `α`, both `pcpMismatchRel P` and
`pcpNonEmptyUnivRel P` are rational relations, and they are equal iff `P` has NO PCP solution
(contrasting sharply with `decideSyncEquiv_iff` for synchronous transducers). -/
theorem pcp_iff_rational_equiv {α : Type} [Fintype α] [DecidableEq α] (P : PCPInstance α) :
    IsRationalRel (pcpMismatchRel P) ∧ IsRationalRel (pcpNonEmptyUnivRel P) ∧
      (¬ PCPHasSolution P ↔ pcpMismatchRel P = pcpNonEmptyUnivRel P) := by
  refine ⟨isRationalRel_pcpMismatchRel P,
    ⟨Bool, inferInstance, pcpNonEmptyUnivFST P, pcpNonEmptyUnivFST_rel P⟩, ?_⟩
  constructor
  · intro hNoSol
    ext ⟨idxs, w⟩
    simp only [pcpMismatchRel, relComp, pcpProjFST_rel, neqRel, pcpNonEmptyUnivRel,
      Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, ⟨hne, _⟩, _⟩ | ⟨_, ⟨hne, _⟩, _⟩) <;> exact hne
    · intro hne
      by_cases htop : idxs.flatMap (fun i => (P[i]).1) = w
      · refine Or.inr ⟨idxs.flatMap (fun i => (P[i]).2), ⟨hne, rfl⟩, ?_⟩
        intro hbot
        exact hNoSol ⟨idxs, hne, htop.trans hbot.symm⟩
      · exact Or.inl ⟨idxs.flatMap (fun i => (P[i]).1), ⟨hne, rfl⟩, htop⟩
  · intro hEq ⟨idxs, hne, hSol⟩
    have hmem : (idxs, idxs.flatMap (fun i => (P[i]).1)) ∈ pcpMismatchRel P := by
      rw [hEq]
      exact hne
    simp only [pcpMismatchRel, relComp, pcpProjFST_rel, neqRel, Set.mem_union,
      Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨v, ⟨_, rfl⟩, hne1⟩ | ⟨v, ⟨_, rfl⟩, hne2⟩
    · exact hne1 rfl
    · exact hne2 hSol.symm

/-! ### Kernel-Checked `decide` Witnesses -/

/-- LSB-first binary incrementer as a 2-state normalized transducer (`false` = carry 1,
`true` = carry 0). -/
def binIncFST : NormFST Bool Bool Bool where
  init := [false]
  accept := [true]
  trans :=
    [ ⟨false, some false, some true, true⟩,
      ⟨false, some true, some false, false⟩,
      ⟨false, none, some true, true⟩,
      ⟨true, some false, some false, true⟩,
      ⟨true, some true, some true, true⟩ ]

/-- Kernel-checked `decide` witness: binary incrementer maps `00` (`0`) to `10` (`1`). -/
theorem binInc_witness_zero : decideNormFSTMem binIncFST [false, false] [true, false] = true := by
  decide

/-- Kernel-checked `decide` witness: binary incrementer maps `10` (`1`) to `01` (`2`). -/
theorem binInc_witness_one : decideNormFSTMem binIncFST [true, false] [false, true] = true := by
  decide

/-- Kernel-checked `decide` witness: binary incrementer maps `11` (`3`) to `001` (`4`, carry
overflow). -/
theorem binInc_witness_overflow :
    decideNormFSTMem binIncFST [true, true] [false, false, true] = true := by
  decide

/-- Kernel-checked `decide` negative witness: binary incrementer rejects `11 ↦ 11`. -/
theorem binInc_witness_reject :
    decideNormFSTMem binIncFST [true, true] [true, true] = false := by
  decide

/-- Single-state bit-flip cipher transducer (`false ↦ true`, `true ↦ false`). -/
def flipNormFST : NormFST Unit Bool Bool where
  init := [()]
  accept := [()]
  trans := [⟨(), some false, some true, ()⟩, ⟨(), some true, some false, ()⟩]

/-- 3-state letter-duplication normalized transducer (`b ↦ bb`). -/
def dupNormFST : NormFST (Fin 3) Bool Bool where
  init := [0]
  accept := [0]
  trans :=
    [ ⟨0, some false, some false, 1⟩, ⟨1, none, some false, 0⟩,
      ⟨0, some true, some true, 2⟩, ⟨2, none, some true, 0⟩ ]

/-- Kernel-checked `decide` witness on `fstCompose flipNormFST dupNormFST`:
`[false, true]` flips to `[true, false]` and duplicates to `[true, true, false, false]`. -/
theorem compose_cipher_dup_witness_pos :
    decideNormFSTMem (fstCompose flipNormFST dupNormFST)
      [false, true] [true, true, false, false] = true := by
  decide

/-- Kernel-checked `decide` negative witness on `fstCompose flipNormFST dupNormFST`. -/
theorem compose_cipher_dup_witness_neg :
    decideNormFSTMem (fstCompose flipNormFST dupNormFST)
      [false, true] [false, false, true, true] = false := by
  decide

/-- Kernel-checked `decide` witness: `(aabb, cc)` belongs to both `fstR1` and `fstR2`. -/
theorem r1_r2_inter_witness_pos :
    decideFSTMem fstR1 [AB.a, AB.a, AB.b, AB.b] [(), ()] = true ∧
    decideFSTMem fstR2 [AB.a, AB.a, AB.b, AB.b] [(), ()] = true := by
  decide

/-- Kernel-checked `decide` witness: `(abb, c)` belongs to `fstR1` but NOT `fstR2`. -/
theorem r1_r2_inter_witness_sep :
    decideFSTMem fstR1 [AB.a, AB.b, AB.b] [()] = true ∧
    decideFSTMem fstR2 [AB.a, AB.b, AB.b] [()] = false := by
  decide

/-- Concrete solvable 2-tile PCP instance over `Bool`: tile 0 is `(0, 01)`, tile 1 is `(10, 0)`,
with solution `[0, 1]` yielding common word `[false, true, false]`. -/
def pcpDemoSolvable : PCPInstance Bool :=
  [([false], [false, true]), ([true, false], [false])]

/-- Kernel-checked `decide` witness: `[false, true, false]` lies in
`(pcpFST pcpDemoSolvable).rel ∩ idRel Bool`. -/
theorem pcp_demo_witness :
    decideFSTMem (pcpFST pcpDemoSolvable) [false, true, false] [false, true, false] = true := by
  decide

/-- Corollary: `pcpDemoSolvable` has a PCP solution, derived directly from the `decide` witness
and `pcp_iff_fst_inter_id_nonempty`. -/
theorem pcp_demo_has_solution : PCPHasSolution pcpDemoSolvable := by
  rw [pcp_iff_fst_inter_id_nonempty]
  exact ⟨([false, true, false], [false, true, false]),
    (decideFSTMem_iff _ _ _).mp pcp_demo_witness, rfl⟩

/-- **Flagship Theorem 4 (`em65_nonclosure_and_sharpness_witnesses`):**
Bundles intersection and complement non-closure of rational relations, the exact PCP
intersection-emptiness reduction, and verified executable witnesses. -/
theorem em65_nonclosure_and_sharpness_witnesses :
    (IsRationalRel relR1 ∧ IsRationalRel relR2 ∧ ¬ IsRationalRel (relR1 ∩ relR2)) ∧
    (¬ ∀ R : Set (List AB × List Unit), IsRationalRel R → IsRationalRel Rᶜ) ∧
    (∀ P : PCPInstance Bool, PCPHasSolution P ↔ ((pcpFST P).rel ∩ idRel Bool).Nonempty) ∧
    PCPHasSolution pcpDemoSolvable :=
  ⟨em65_rational_not_closed_inter, em65_rational_not_closed_compl,
    pcp_iff_fst_inter_id_nonempty, pcp_demo_has_solution⟩

end NonClosureAndPCPSharpness

end PNP.EM65DecidabilityAndSharpnessTheorem
