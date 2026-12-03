/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKSAlternatingTMCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
# The Four Chandra–Kozen–Stockmeyer Time–Space Simulations

This module proves the four fundamental simulations of Chandra, Kozen, and Stockmeyer,
*Alternation* (J. ACM 28(1):114–133, 1981, Theorems 3.1–3.4), on the configuration-graph
machines of `PNP.CKSAlternatingTMCore`, with every resource made explicit.

1. **`ATIME(T) ⊆ DSPACE(O(T))` (`dfsEval_eq_eval`, `dfs_calls_bound`):** a path-replay
   depth-first evaluator that stores only the current root-to-node list of branch indices and
   recomputes the current configuration from the root. Every recursive call carries a path of
   length at most `T` with entries below the branching bound, and every configuration it
   recomputes satisfies the machine's space bound. For `TapeATM`s this is `O(T)` space
   (`tape_atime_dfs`).
2. **`NSPACE(S) ⊆ ATIME(O(S²))` (`savitch_eval_iff`, `nspace_subset_atime_sq`):** an explicit
   alternating machine `savitchATM` over width-`W` bit-string configurations that guesses
   midpoints bit by bit existentially and branches universally on the two halves. Reachability
   within `2^k` steps is decided at depth exactly `k (W + 2)`, and walks among `2^W`
   configurations can be shortened below `2^W` steps (`reach_shorten`), giving depth
   `W (W + 2) + W + 1 = O(W²)`.
3. **`ASPACE(S) ⊆ DTIME(2^{O(S)})` (`accepts_iff_mem_fixpoint`, `tape_aspace_fixpoint`):** the
   bottom-up fixed-point evaluation of the alternating game graph over a finite universe of `N`
   configurations stabilizes after `N` rounds and coincides with finite accepting computation
   trees; the number of successor tests is at most `N · N · (1 + b)`. For `TapeATM`s with work
   space `S` on inputs of length `n`, `N ≤ |Q| (n + 1) S (|Γ| + 1)^S` (`card_cfgSet_le`).
4. **`DTIME(T) ⊆ ASPACE(O(log T))` (`tableau_eval_iff`, `tableau_space_bound`):** for any
   width-3 local tableau (in particular the space–time diagram of a deterministic one-tape
   Turing machine, `DTM1.cellOf_step`), an alternating machine verifies the claim
   "cell `(t, p)` holds `a`" by existentially guessing the three predecessor cells and
   universally checking them. Its configurations store only `(t, p, a)`, i.e.
   `O(log T + log |p₀|)` bits.

**Scope.** The deterministic evaluators of items 1 and 3 are Lean functions with explicit
resource accounting (stack contents and successor-test counts), not Turing-machine programs;
the alternating machines of items 2 and 4 are configuration-graph machines over explicit
configuration types whose sizes are measured, not `TapeATM` transition tables. Compiling them
to tape machines with constant-factor overhead is the standard but unformalized step.
-/

namespace PNP.CKSAlternatingTimeVsSpaceCore

open PNP.CKSAlternatingTMCore

/-! ## Section 1: Path-Replay Depth-First Evaluation (`ATIME(T) ⊆ DSPACE(O(T))`) -/

section DFS

variable {C : Type}

/-- Follow a list of branch indices from `c`, returning the configuration reached (if every
index is in range). -/
def follow (M : ATM C) : C → List ℕ → Option C
  | c, [] => some c
  | c, i :: is =>
    match (M.next c)[i]? with
    | some d => follow M d is
    | none => none

/-- Following an extended path extends the followed configuration by one indexed step. -/
theorem follow_append_single (M : ATM C) :
    ∀ (c : C) (path : List ℕ) (i : ℕ),
      follow M c (path ++ [i]) = (follow M c path).bind fun d => (M.next d)[i]?
  | c, [], i => by
    simp only [follow, List.nil_append, Option.bind_some]
    cases (M.next c)[i]? <;> rfl
  | c, j :: path, i => by
    simp only [follow, List.cons_append]
    cases (M.next c)[j]? with
    | none => rfl
    | some d => exact follow_append_single M d path i

/-- The path-replay depth-first evaluator. The only data passed between recursive calls is
the depth budget and the list of branch indices from the root; the current configuration is
recomputed with `follow`. -/
def dfsEval (M : ATM C) (root : C) : ℕ → List ℕ → Bool
  | 0, path =>
    match follow M root path with
    | some c => decide (M.mode c = .acc)
    | none => false
  | t + 1, path =>
    match follow M root path with
    | none => false
    | some c =>
      match M.mode c with
      | .acc => true
      | .rej => false
      | .exist => (List.range (M.next c).length).any fun i => dfsEval M root t (path ++ [i])
      | .univ => (List.range (M.next c).length).all fun i => dfsEval M root t (path ++ [i])

/-- Index-wise `any` over `List.range L.length` equals `any` over `L`. -/
theorem any_range_eq {α : Type} (L : List α) (f : α → Bool) (g : ℕ → Bool)
    (h : ∀ i (hi : i < L.length), g i = f L[i]) :
    (List.range L.length).any g = L.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, hg⟩
    exact ⟨L[i], List.getElem_mem hi, (h i hi) ▸ hg⟩
  · rintro ⟨a, ha, hf⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨i, hi, (h i hi).symm ▸ hf⟩

/-- Index-wise `all` over `List.range L.length` equals `all` over `L`. -/
theorem all_range_eq {α : Type} (L : List α) (f : α → Bool) (g : ℕ → Bool)
    (h : ∀ i (hi : i < L.length), g i = f L[i]) :
    (List.range L.length).all g = L.all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro hg a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact (h i hi) ▸ hg i hi
  · intro hf i hi
    exact (h i hi).symm ▸ hf _ (List.getElem_mem hi)

/-- **Correctness of path replay.** Whenever `path` leads from `root` to `c`, the path-replay
evaluator computes the minimax value of `c`. -/
theorem dfsEval_follow (M : ATM C) (root : C) :
    ∀ (t : ℕ) (path : List ℕ) (c : C), follow M root path = some c →
      dfsEval M root t path = M.eval t c
  | 0, path, c, h => by simp only [dfsEval, h, ATM.eval]
  | t + 1, path, c, h => by
    have hchild : ∀ i (hi : i < (M.next c).length),
        dfsEval M root t (path ++ [i]) = M.eval t (M.next c)[i] := fun i hi =>
      dfsEval_follow M root t _ _ (by
        rw [follow_append_single, h, Option.bind_some, List.getElem?_eq_getElem hi])
    simp only [dfsEval, h, ATM.eval]
    cases M.mode c with
    | acc => rfl
    | rej => rfl
    | exist => exact any_range_eq _ _ _ hchild
    | univ => exact all_range_eq _ _ _ hchild

/-- **Theorem 3.1 correctness (CKS).** Started at the root with the empty path, the
path-replay evaluator decides depth-`T` acceptance. -/
theorem dfsEval_eq_eval (M : ATM C) (root : C) (T : ℕ) : dfsEval M root T [] = M.eval T root :=
  dfsEval_follow M root T [] root rfl

/-- The recursive calls made by `dfsEval M root`: evaluating `(t, path)` calls `(t', q)`.
A child call is made exactly at an active configuration for each in-range branch index. -/
inductive Calls (M : ATM C) (root : C) : ℕ → List ℕ → ℕ → List ℕ → Prop
  -- Every call trivially includes itself.
  | self (t : ℕ) (path : List ℕ) : Calls M root t path t path
  -- A call at an active configuration makes child calls one level deeper.
  | child {t : ℕ} {path : List ℕ} {c : C} {i t' : ℕ} {q : List ℕ} :
      follow M root path = some c → (M.mode c).IsActive → i < (M.next c).length →
      Calls M root t (path ++ [i]) t' q → Calls M root (t + 1) path t' q

/-- Along a call chain, the path grows by one index per level, every index is below the
branching bound, and the path reaches a configuration along an active-transition path. -/
theorem calls_invariant (M : ATM C) (root : C) (b : ℕ) (hb : ∀ c, (M.next c).length ≤ b) :
    ∀ {t : ℕ} {path : List ℕ} {t' : ℕ} {q : List ℕ}, Calls M root t path t' q →
      ∀ c, follow M root path = some c → M.Reach path.length root c →
      (∀ i ∈ path, i < b) →
      t' + q.length = t + path.length ∧ (∀ i ∈ q, i < b) ∧
        ∃ d, follow M root q = some d ∧ M.Reach q.length root d := by
  intro t path t' q h
  induction h with
  | self t path => exact fun c hc hr hpath => ⟨rfl, hpath, c, hc, hr⟩
  | @child t path c i t' q hc ha hi _ ih =>
    intro c' hc' hr hpath
    rw [hc] at hc'
    cases hc'
    have hfollow : follow M root (path ++ [i]) = some (M.next c)[i] := by
      rw [follow_append_single, hc, Option.bind_some, List.getElem?_eq_getElem hi]
    have hreach : M.Reach (path ++ [i]).length root (M.next c)[i] := by
      rw [List.length_append, List.length_singleton]
      exact M.reach_snoc hr ha (List.getElem_mem hi)
    have hpath' : ∀ j ∈ path ++ [i], j < b := by
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hpath j hj
      · rw [List.mem_singleton.mp hj]; exact lt_of_lt_of_le hi (hb c)
    obtain ⟨hlen, hq, d, hd, hrd⟩ := ih _ hfollow hreach hpath'
    refine ⟨?_, hq, d, hd, hrd⟩
    rw [List.length_append, List.length_singleton] at hlen
    omega

/-- **Theorem 3.1 space accounting (CKS).** Every recursive call of `dfsEval M root T` carries a
path of at most `T` branch indices, each below the branching bound `b`, and the configuration it
recomputes satisfies the machine's space bound `s`. So the evaluator's storage is at most
`T` indices of `Nat.size b` bits plus one configuration of size `s`. -/
theorem dfs_calls_bound (M : ATM C) (root : C) (size : C → ℕ) (b T s : ℕ)
    (hb : ∀ c, (M.next c).length ≤ b) (hs : M.SpaceBound size s root)
    {t' : ℕ} {q : List ℕ} (h : Calls M root T [] t' q) :
    q.length ≤ T ∧ (∀ i ∈ q, i < b) ∧ ∃ d, follow M root q = some d ∧ size d ≤ s := by
  obtain ⟨hlen, hq, d, hd, hr⟩ :=
    calls_invariant M root b hb h root rfl (.refl root) (fun _ h => by cases h)
  refine ⟨?_, hq, d, hd, hs _ _ hr⟩
  simp only [List.length_nil, Nat.add_zero] at hlen
  omega

/-- Bits needed to store a stack of branch indices below `b`. -/
def pathBits (b : ℕ) (q : List ℕ) : ℕ := q.length * Nat.size b

/-- The stack of every recursive call of `dfsEval M root T` fits in `T · size(b)` bits. -/
theorem dfs_pathBits_le (M : ATM C) (root : C) (b T : ℕ) (hb : ∀ c, (M.next c).length ≤ b)
    {t' : ℕ} {q : List ℕ} (h : Calls M root T [] t' q) : pathBits b q ≤ T * Nat.size b := by
  obtain ⟨hlen, -, -⟩ := dfs_calls_bound M root (fun _ => 0) b T 0 hb (fun _ _ _ => le_refl 0) h
  exact Nat.mul_le_mul_right _ hlen

end DFS

/-- **`ATIME(T) ⊆ DSPACE(O(T))` for tape machines (CKS Theorem 3.1).** If a `TapeATM` with at
most `b` transitions per table entry decides `L` in time `T`, then the path-replay evaluator
decides `L`, every recursive call stores at most `T` indices below `b`, and every recomputed
configuration uses at most `T + 1` work cells. -/
theorem tape_atime_dfs {Q Γ : Type} (M : TapeATM Q Γ) (T : ℕ → ℕ) (L : List Bool → Bool)
    (b : ℕ) (hb : ∀ q a g, (M.delta q a g).length ≤ b) (hM : M.DecidesInTime T L)
    (x : List Bool) :
    dfsEval (M.toATM x) M.init (T x.length) [] = L x ∧
      ∀ t' q, Calls (M.toATM x) M.init (T x.length) [] t' q →
        q.length ≤ T x.length ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ T x.length + 1 := by
  have hb' : ∀ c, ((M.toATM x).next c).length ≤ b := fun c => by
    simp only [TapeATM.toATM, List.length_map]; exact hb _ _ _
  refine ⟨by rw [dfsEval_eq_eval, (hM x).2], fun t' q hc => ?_⟩
  obtain ⟨hlen, hq, d, hd, hr⟩ :=
    calls_invariant (M.toATM x) M.init b hb' hc M.init rfl (.refl _) (fun _ h => by cases h)
  simp only [List.length_nil, Nat.add_zero] at hlen
  have hsz := M.size_reach_le x hr
  rw [M.init_size] at hsz
  exact ⟨by omega, hq, d, hd, by omega⟩

/-! ## Section 2: Stabilization of Monotone Finite Chains -/

/-- A chain whose step is determined by its previous value stays constant once it repeats. -/
theorem chain_const_of_eq {α : Type} (f : ℕ → Finset α)
    (hstep : ∀ i, f i = f (i + 1) → f (i + 1) = f (i + 2)) {i : ℕ} (h : f i = f (i + 1)) :
    ∀ m, f (i + m) = f i := by
  have hloc : ∀ m, f (i + m) = f (i + m + 1) := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih => exact hstep (i + m) ih
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, ← hloc m, ih]

/-- A strictly increasing chain of finite sets has cardinality at least its index. -/
theorem card_ge_of_strict {α : Type} (f : ℕ → Finset α) (hmono : ∀ i, f i ⊆ f (i + 1)) :
    ∀ k, (∀ j < k, f j ≠ f (j + 1)) → k ≤ (f k).card
  | 0, _ => Nat.zero_le _
  | k + 1, h => by
    have ih := card_ge_of_strict f hmono k fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hlt : (f k).card < (f (k + 1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, h k (Nat.lt_succ_self k)⟩)
    omega

/-- **Finite stabilization.** A monotone chain of subsets of `U`, each determined by its
predecessor, is constant from index `U.card` onward. -/
theorem chain_stable {α : Type} (U : Finset α) (f : ℕ → Finset α) (hsub : ∀ i, f i ⊆ U)
    (hmono : ∀ i, f i ⊆ f (i + 1)) (hstep : ∀ i, f i = f (i + 1) → f (i + 1) = f (i + 2)) :
    ∀ m, f (U.card + m) = f U.card := by
  by_cases hex : ∃ i ≤ U.card, f i = f (i + 1)
  · obtain ⟨i, hi, hfi⟩ := hex
    intro m
    have h1 := chain_const_of_eq f hstep hfi (U.card - i + m)
    have h2 := chain_const_of_eq f hstep hfi (U.card - i)
    rw [show i + (U.card - i + m) = U.card + m by omega] at h1
    rw [show i + (U.card - i) = U.card by omega] at h2
    rw [h1, h2]
  · simp only [not_exists, not_and] at hex
    have hk := card_ge_of_strict f hmono (U.card + 1) fun j hj => hex j (by omega)
    have := Finset.card_le_card (hsub (U.card + 1))
    omega

/-- Monotone chains are monotone across arbitrary index gaps. -/
theorem chain_mono_le {α : Type} (f : ℕ → Finset α) (hmono : ∀ i, f i ⊆ f (i + 1)) {i j : ℕ}
    (hij : i ≤ j) : f i ⊆ f j := by
  induction hij with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (hmono _)

/-! ## Section 3: Bottom-Up Fixed-Point Evaluation (`ASPACE(S) ⊆ DTIME(2^{O(S)})`) -/

section Fixpoint

variable {C : Type} [DecidableEq C]

/-- Restrict a machine to a finite universe `U`: configurations outside `U` reject. -/
def restrictSet (M : ATM C) (U : Finset C) : ATM C :=
  ⟨fun c => if c ∈ U then M.mode c else .rej, M.next⟩

/-- One local minimax test of `c` against a current set `A` of known-accepting
configurations. -/
def localTest (M : ATM C) (A : Finset C) (c : C) : Bool :=
  match M.mode c with
  | .acc => true
  | .rej => false
  | .exist => (M.next c).any fun d => decide (d ∈ A)
  | .univ => (M.next c).all fun d => decide (d ∈ A)

/-- One bottom-up round over the universe `U`. -/
def round (M : ATM C) (U : Finset C) (A : Finset C) : Finset C :=
  U.filter fun c => localTest M A c = true

/-- The bottom-up labels: `labels M U i` is the set of configurations of `U` accepted within
depth `i` by the `U`-restricted machine. -/
def labels (M : ATM C) (U : Finset C) : ℕ → Finset C
  | 0 => U.filter fun c => M.mode c = .acc
  | i + 1 => round M U (labels M U i)

/-- The bottom-up labels are exactly the depth-bounded minimax values of the restricted
machine. -/
theorem mem_labels (M : ATM C) (U : Finset C) :
    ∀ (i : ℕ) (c : C), c ∈ labels M U i ↔ (restrictSet M U).eval i c = true
  | 0, c => by
    by_cases hc : c ∈ U <;> simp [labels, restrictSet, ATM.eval, hc]
  | i + 1, c => by
    by_cases hc : c ∈ U
    · have e1 : c ∈ labels M U (i + 1) ↔ localTest M (labels M U i) c = true := by
        simp [labels, round, hc]
      rw [e1]
      unfold localTest
      cases hm : M.mode c <;>
        simp [ATM.eval, restrictSet, hc, hm, List.any_eq_true, List.all_eq_true, mem_labels M U i]
    · simp [labels, round, hc, ATM.eval, restrictSet]

/-- Bottom-up labels only contain configurations of the universe. -/
theorem labels_subset (M : ATM C) (U : Finset C) : ∀ i, labels M U i ⊆ U
  | 0 => Finset.filter_subset _ _
  | _ + 1 => Finset.filter_subset _ _

/-- Bottom-up labels grow monotonically. -/
theorem labels_mono (M : ATM C) (U : Finset C) (i : ℕ) : labels M U i ⊆ labels M U (i + 1) :=
  fun c hc => (mem_labels M U (i + 1) c).mpr ((restrictSet M U).eval_mono
    ((mem_labels M U i c).mp hc))

/-- Each round is a function of the previous labels. -/
theorem labels_step (M : ATM C) (U : Finset C) (i : ℕ) (h : labels M U i = labels M U (i + 1)) :
    labels M U (i + 1) = labels M U (i + 2) := by
  show round M U (labels M U i) = round M U (labels M U (i + 1))
  rw [h]

/-- **Theorem 3.3 correctness (CKS).** Over a finite universe of `N = U.card` configurations,
finite accepting computation trees of the restricted machine are exactly the bottom-up labels
after `N` rounds. -/
theorem accepts_iff_mem_fixpoint (M : ATM C) (U : Finset C) (c : C) :
    (restrictSet M U).Accepts c ↔ c ∈ labels M U U.card := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (restrictSet M U).exists_eval_of_accepts h
    have hmem := (mem_labels M U t c).mpr ht
    by_cases htle : t ≤ U.card
    · exact chain_mono_le _ (labels_mono M U) htle hmem
    · have hst := chain_stable U (labels M U) (labels_subset M U) (labels_mono M U)
        (labels_step M U) (t - U.card)
      rw [show U.card + (t - U.card) = t by omega] at hst
      rw [← hst]
      exact hmem
  · intro h
    exact (restrictSet M U).accepts_of_eval ((mem_labels M U U.card c).mp h)

/-- Restricting to a universe that contains every configuration reachable from `c` does not
change acceptance at `c`. -/
theorem accepts_restrictSet_iff (M : ATM C) (U : Finset C) {c : C}
    (hU : ∀ n d, M.Reach n c d → d ∈ U) : (restrictSet M U).Accepts c ↔ M.Accepts c := by
  constructor
  · intro h
    clear hU
    induction h with
    | @acc c hm =>
      simp only [restrictSet] at hm
      split at hm
      · exact .acc hm
      · cases hm
    | @exist c d hm hd _ ih =>
      simp only [restrictSet] at hm
      split at hm
      · exact .exist hm hd ih
      · cases hm
    | @univ c hm _ ih =>
      simp only [restrictSet] at hm
      split at hm
      · exact .univ hm ih
      · cases hm
  · intro h
    induction h with
    | @acc c hm =>
      exact .acc (by simp [restrictSet, hU 0 c (.refl c), hm])
    | @exist c d hm hd _ ih =>
      refine .exist (by simp [restrictSet, hU 0 c (.refl c), hm]) hd (ih fun n e he => ?_)
      exact hU (n + 1) e (.step (Or.inl hm) hd he)
    | @univ c hm _ ih =>
      refine .univ (by simp [restrictSet, hU 0 c (.refl c), hm]) fun d hd => ih d hd ?_
      exact fun n e he => hU (n + 1) e (.step (Or.inr hm) hd he)

/-- **Theorem 3.3 (CKS), space-restricted form.** If `U` contains every configuration of size
at most `s`, then space-`s` acceptance is decided by the bottom-up labels after `U.card`
rounds. -/
theorem acceptsSp_iff_mem_fixpoint (M : ATM C) (size : C → ℕ) (s : ℕ) (U : Finset C)
    (hU : ∀ c, size c ≤ s → c ∈ U) (c : C) :
    M.AcceptsSp size s c ↔ c ∈ labels (M.restrict size s) U U.card := by
  have heq : restrictSet (M.restrict size s) U = M.restrict size s := by
    simp only [restrictSet, ATM.restrict]
    congr 1
    funext d
    by_cases hd : size d ≤ s
    · simp [hd, hU d hd]
    · simp [hd]
  rw [← accepts_iff_mem_fixpoint, heq]
  rfl

/-- Successor tests performed by one bottom-up round: one mode test plus one membership test
per successor, for every configuration of the universe. -/
def roundTests (M : ATM C) (U : Finset C) : ℕ := ∑ c ∈ U, ((M.next c).length + 1)

/-- Successor tests performed by `U.card` bottom-up rounds. -/
def fixpointTests (M : ATM C) (U : Finset C) : ℕ := U.card * roundTests M U

omit [DecidableEq C] in
/-- **Theorem 3.3 cost (CKS).** With branching at most `b`, the `N`-round bottom-up
evaluation over `N` configurations performs at most `N · N · (b + 1)` successor tests. -/
theorem fixpointTests_le (M : ATM C) (U : Finset C) (b : ℕ) (hb : ∀ c, (M.next c).length ≤ b) :
    fixpointTests M U ≤ U.card * U.card * (b + 1) := by
  unfold fixpointTests roundTests
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc ∑ c ∈ U, ((M.next c).length + 1) ≤ ∑ _c ∈ U, (b + 1) :=
        Finset.sum_le_sum fun c _ => Nat.add_le_add_right (hb c) 1
    _ = U.card * (b + 1) := Finset.sum_const_nat fun _ _ => rfl

end Fixpoint

/-! ### Counting tape-machine configurations -/

section Counting

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- All lists over `Γ` of length at most `s`. -/
def listsUpTo : ℕ → Finset (List Γ)
  | 0 => {[]}
  | s + 1 => insert [] ((Finset.univ ×ˢ listsUpTo s).image fun p => p.1 :: p.2)

/-- Every list of length at most `s` is enumerated by `listsUpTo s`. -/
theorem mem_listsUpTo : ∀ (s : ℕ) (l : List Γ), l.length ≤ s → l ∈ listsUpTo s
  | 0, l, h => by
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
    exact Finset.mem_singleton_self _
  | s + 1, [], _ => Finset.mem_insert_self _ _
  | s + 1, a :: l, h => by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a, l), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      mem_listsUpTo s l (Nat.le_of_succ_le_succ (by simpa using h))⟩

/-- There are at most `(|Γ| + 1)^s` lists of length at most `s`. -/
theorem card_listsUpTo_le : ∀ s : ℕ, (listsUpTo (Γ := Γ) s).card ≤ (Fintype.card Γ + 1) ^ s
  | 0 => by simp [listsUpTo]
  | s + 1 => by
    have ih := card_listsUpTo_le s
    have h1 := Finset.card_insert_le ([] : List Γ)
      ((Finset.univ ×ˢ listsUpTo (Γ := Γ) s).image fun p => p.1 :: p.2)
    have h2 := Finset.card_image_le (s := Finset.univ ×ˢ listsUpTo (Γ := Γ) s)
      (f := fun p : Γ × List Γ => p.1 :: p.2)
    rw [Finset.card_product, Finset.card_univ] at h2
    have hX : 1 ≤ (Fintype.card Γ + 1) ^ s := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h3 : Fintype.card Γ * (listsUpTo (Γ := Γ) s).card ≤
        Fintype.card Γ * (Fintype.card Γ + 1) ^ s := Nat.mul_le_mul_left _ ih
    simp only [listsUpTo]
    rw [pow_succ, Nat.mul_succ, Nat.mul_comm ((Fintype.card Γ + 1) ^ s)]
    omega

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- All `TapeATM` configurations with input head at most `n` and work space at most `s`. -/
def cfgSet (n s : ℕ) : Finset (TCfg Q Γ) :=
  (Finset.univ ×ˢ (Finset.range (n + 1) ×ˢ (Finset.range s ×ˢ listsUpTo s))).image
    fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- Every configuration with input head at most `n` and work space at most `s` lies in
`cfgSet n s`. -/
theorem mem_cfgSet {n s : ℕ} (c : TCfg Q Γ) (hi : c.ihead ≤ n) (hs : c.size ≤ s) :
    c ∈ cfgSet n s := by
  simp only [TCfg.size, max_le_iff] at hs
  refine Finset.mem_image.mpr ⟨(c.state, c.ihead, c.whead, c.tape), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
  exact ⟨by omega, by omega, mem_listsUpTo s c.tape hs.1⟩

/-- **Configuration count.** At most `|Q| (n + 1) s (|Γ| + 1)^s` configurations have input
head at most `n` and work space at most `s`. -/
theorem card_cfgSet_le (n s : ℕ) :
    (cfgSet (Q := Q) (Γ := Γ) n s).card ≤
      Fintype.card Q * ((n + 1) * (s * (Fintype.card Γ + 1) ^ s)) := by
  refine (Finset.card_image_le).trans ?_
  simp only [Finset.card_product, Finset.card_univ, Finset.card_range]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_listsUpTo_le s)))

end Counting

/-- Input-head positions stay at most `|x|` along every path from a configuration that starts
within the input. -/
theorem ihead_reach_le {Q Γ : Type} (M : TapeATM Q Γ) (x : List Bool) {n : ℕ}
    {c d : TCfg Q Γ} (h : (M.toATM x).Reach n c d) (hc : c.ihead ≤ x.length) :
    d.ihead ≤ x.length := by
  induction h with
  | refl => exact hc
  | step _ hd _ ih => exact ih (M.ihead_succ_le x hd)

/-- **`ASPACE(S) ⊆ DTIME(2^{O(S)})` for tape machines (CKS Theorem 3.3).** If a `TapeATM`
decides `L` in work space `S`, then on every input `x` of length `n`, membership is decided by
the bottom-up labels over the `N ≤ |Q| (n + 1) S(n) (|Γ| + 1)^{S(n)}` configurations of
`cfgSet n (S n)` after `N` rounds, using at most `N · N · (b + 1)` successor tests. -/
theorem tape_aspace_fixpoint {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    [DecidableEq Γ] (M : TapeATM Q Γ) (S : ℕ → ℕ) (L : List Bool → Bool) (b : ℕ)
    (hb : ∀ q a g, (M.delta q a g).length ≤ b) (hM : M.DecidesInSpace S L) (x : List Bool) :
    (L x = true ↔ M.init ∈ labels (M.toATM x) (cfgSet x.length (S x.length))
        (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) ∧
      (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
        Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
      fixpointTests (M.toATM x) (cfgSet x.length (S x.length)) ≤
        (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
          (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card * (b + 1) := by
  obtain ⟨-, hB, hA⟩ := hM x
  have hU : ∀ n d, (M.toATM x).Reach n M.init d → d ∈ cfgSet x.length (S x.length) :=
    fun n d hr => mem_cfgSet d (ihead_reach_le M x hr (Nat.zero_le _)) (hB n d hr)
  refine ⟨?_, card_cfgSet_le _ _, fixpointTests_le _ _ b fun c => ?_⟩
  · rw [← hA, ← accepts_restrictSet_iff _ _ hU, accepts_iff_mem_fixpoint]
  · simp only [TapeATM.toATM, List.length_map]; exact hb _ _ _

/-! ## Section 4: Alternating Midpoint Splitting (`NSPACE(S) ⊆ ATIME(O(S²))`) -/

section Savitch

variable (E : List Bool → List Bool → Bool) (W : ℕ)

/-- Walks of exactly `n` edges in a graph on bit strings whose intermediate and final vertices
all have width `W`. -/
inductive Walk : ℕ → List Bool → List Bool → Prop
  -- The empty walk.
  | refl (u : List Bool) : Walk 0 u u
  -- Prepend an edge into a width-`W` vertex.
  | step {u w v : List Bool} {n : ℕ} : E u w = true → w.length = W → Walk n w v →
      Walk (n + 1) u v

variable {E W}

/-- Concatenate two walks. -/
theorem Walk.trans {m n : ℕ} {u w v : List Bool} (h₁ : Walk E W m u w) (h₂ : Walk E W n w v) :
    Walk E W (m + n) u v := by
  induction h₁ with
  | refl => simpa using h₂
  | @step u w' _ m he hw _ ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    exact .step he hw (ih h₂)

/-- Split a walk at an intermediate width-`W` vertex. -/
theorem Walk.split : ∀ (m n : ℕ) (u v : List Bool), Walk E W (m + n) u v → u.length = W →
    ∃ w, w.length = W ∧ Walk E W m u w ∧ Walk E W n w v
  | 0, n, u, v, h, hu => ⟨u, hu, .refl u, by simpa using h⟩
  | m + 1, n, u, v, h, _ => by
    rw [show m + 1 + n = (m + n) + 1 by omega] at h
    cases h with
    | @step _ w' _ _ he hw hrest =>
      obtain ⟨w, hwW, h₁, h₂⟩ := Walk.split m n w' v hrest hw
      exact ⟨w, hwW, .step he hw h₁, h₂⟩

/-- Endpoints of walks from a width-`W` vertex have width `W`. -/
theorem Walk.length_eq {n : ℕ} {u v : List Bool} (h : Walk E W n u v) (hu : u.length = W) :
    v.length = W := by
  induction h with
  | refl => exact hu
  | step _ hw _ ih => exact ih hw

/-- Reachability within `m` steps. -/
def ReachLe (E : List Bool → List Bool → Bool) (W m : ℕ) (u v : List Bool) : Prop :=
  ∃ n ≤ m, Walk E W n u v

/-- Reachability within `1` step. -/
theorem reachLe_one {u v : List Bool} :
    ReachLe E W 1 u v ↔ u = v ∨ (E u v = true ∧ v.length = W) := by
  constructor
  · rintro ⟨n, hn, h⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · cases h; exact Or.inl rfl
    · cases h with
      | step he hw hrest => cases hrest; exact Or.inr ⟨he, hw⟩
  · rintro (rfl | ⟨he, hw⟩)
    · exact ⟨0, Nat.zero_le _, .refl _⟩
    · exact ⟨1, le_refl _, .step he hw (.refl v)⟩

/-- **Midpoint splitting.** Reachability within `2m` steps from a width-`W` vertex holds iff
some width-`W` midpoint is reachable within `m` steps and reaches the target within `m`
steps. -/
theorem reachLe_double {m : ℕ} {u v : List Bool} (hu : u.length = W) :
    ReachLe E W (2 * m) u v ↔ ∃ w, w.length = W ∧ ReachLe E W m u w ∧ ReachLe E W m w v := by
  constructor
  · rintro ⟨n, hn, h⟩
    rw [show n = min n m + (n - min n m) by omega] at h
    obtain ⟨w, hw, h₁, h₂⟩ := Walk.split _ _ u v h hu
    exact ⟨w, hw, ⟨_, min_le_right _ _, h₁⟩, ⟨_, by omega, h₂⟩⟩
  · rintro ⟨w, _, ⟨n₁, hn₁, h₁⟩, ⟨n₂, hn₂, h₂⟩⟩
    exact ⟨n₁ + n₂, by omega, h₁.trans h₂⟩

/-- Reachability within `j + 1` steps adds one final edge to reachability within `j`. -/
theorem reachLe_succ {j : ℕ} {u v : List Bool} (hu : u.length = W) :
    ReachLe E W (j + 1) u v ↔
      ReachLe E W j u v ∨ ∃ w, ReachLe E W j u w ∧ E w v = true ∧ v.length = W := by
  constructor
  · rintro ⟨n, hn, h⟩
    by_cases hnj : n ≤ j
    · exact Or.inl ⟨n, hnj, h⟩
    · rw [show n = j + 1 by omega] at h
      obtain ⟨w, _, h₁, h₂⟩ := Walk.split j 1 u v h hu
      cases h₂ with
      | step he hw hrest => cases hrest; exact Or.inr ⟨w, ⟨j, le_refl _, h₁⟩, he, hw⟩
  · rintro (⟨n, hn, h⟩ | ⟨w, ⟨n, hn, h⟩, he, hw⟩)
    · exact ⟨n, by omega, h⟩
    · exact ⟨n + 1, by omega, h.trans (.step he hw (.refl v))⟩

/-- Every list of width `W` is `List.ofFn` of some bit vector. -/
theorem mem_widthSet {l : List Bool} (hl : l.length = W) :
    l ∈ (Finset.univ : Finset (Fin W → Bool)).image List.ofFn := by
  subst hl
  exact Finset.mem_image.mpr ⟨fun i => l[i], Finset.mem_univ _, List.ofFn_getElem⟩

/-- There are at most `2^W` width-`W` bit strings. -/
theorem card_widthSet_le : ((Finset.univ : Finset (Fin W → Bool)).image List.ofFn).card ≤ 2 ^ W := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]

open Classical in
/-- The width-`W` vertices reachable from `u` within `j` steps. -/
noncomputable def reachSet (E : List Bool → List Bool → Bool) (W : ℕ) (u : List Bool) (j : ℕ) :
    Finset (List Bool) :=
  ((Finset.univ : Finset (Fin W → Bool)).image List.ofFn).filter fun v => ReachLe E W j u v

/-- Membership in `reachSet` for width-`W` vertices. -/
theorem mem_reachSet {u v : List Bool} {j : ℕ} (hv : v.length = W) :
    v ∈ reachSet E W u j ↔ ReachLe E W j u v := by
  classical
  simp only [reachSet, Finset.mem_filter, mem_widthSet hv, true_and]

/-- **Walk shortening.** Among at most `2^W` width-`W` configurations, anything reachable at
all from a width-`W` vertex is reachable within `2^W` steps. -/
theorem reach_shorten {n : ℕ} {u v : List Bool} (hu : u.length = W) (h : Walk E W n u v) :
    ReachLe E W (2 ^ W) u v := by
  classical
  set U := (Finset.univ : Finset (Fin W → Bool)).image List.ofFn
  have hsub : ∀ j, reachSet E W u j ⊆ U := fun j => Finset.filter_subset _ _
  have hmono : ∀ j, reachSet E W u j ⊆ reachSet E W u (j + 1) := by
    intro j w hw
    have hwW : w.length = W := by
      obtain ⟨_, _, hwalk⟩ := (Finset.mem_filter.mp hw).2
      exact hwalk.length_eq hu
    obtain ⟨m, hm, hwalk⟩ := (mem_reachSet hwW).mp hw
    exact (mem_reachSet hwW).mpr ⟨m, by omega, hwalk⟩
  have hstep : ∀ j, reachSet E W u j = reachSet E W u (j + 1) →
      reachSet E W u (j + 1) = reachSet E W u (j + 2) := by
    intro j hj
    ext w
    by_cases hwW : w.length = W
    · rw [mem_reachSet hwW, mem_reachSet hwW, reachLe_succ (j := j + 1) hu]
      constructor
      · exact Or.inl
      · rintro (h | ⟨w', hw', he, hw⟩)
        · exact h
        · have hw'W : w'.length = W := by
            obtain ⟨_, _, hwalk⟩ := hw'
            exact hwalk.length_eq hu
          rw [← mem_reachSet hw'W, ← hj, mem_reachSet hw'W] at hw'
          exact (reachLe_succ hu).mpr (Or.inr ⟨w', hw', he, hw⟩)
    · constructor <;> intro hmem <;> exact absurd (by
        obtain ⟨_, _, hwalk⟩ := (Finset.mem_filter.mp hmem).2
        exact hwalk.length_eq hu) hwW
  have hvW : v.length = W := h.length_eq hu
  have hvn : v ∈ reachSet E W u n := (mem_reachSet hvW).mpr ⟨n, le_refl _, h⟩
  have hvN : v ∈ reachSet E W u U.card := by
    by_cases hn : n ≤ U.card
    · exact chain_mono_le _ hmono hn hvn
    · have := chain_stable U (reachSet E W u) hsub hmono hstep (n - U.card)
      rw [show U.card + (n - U.card) = n by omega] at this
      rw [← this]
      exact hvn
  obtain ⟨m, hm, hwalk⟩ := (mem_reachSet hvW).mp hvN
  exact ⟨m, hm.trans card_widthSet_le, hwalk⟩

/-- Configurations of the alternating midpoint-splitting machine. -/
inductive SCfg where
  -- Claim: `v` is reachable from `u` within `2^k` steps.
  | reach (u v : List Bool) (k : ℕ)
  -- Guessing the midpoint for `reach u v (k + 1)`; `w` is the reversed guessed prefix.
  | guess (u v : List Bool) (k : ℕ) (w : List Bool)
  -- Guessing a goal configuration reachable from `u` within `2^k` steps; `w` is the reversed
  -- guessed prefix.
  | target (u : List Bool) (k : ℕ) (w : List Bool)
  deriving DecidableEq

/-- The alternating midpoint-splitting machine for the graph `E` on width-`W` bit strings with
goal predicate `G`. Midpoints and goals are guessed one bit per existential step; the two
halves of a split are checked by one universal step. -/
def savitchATM (E : List Bool → List Bool → Bool) (G : List Bool → Bool) (W : ℕ) :
    ATM SCfg where
  mode
    | .reach u v 0 => if u = v ∨ (E u v = true ∧ v.length = W) then .acc else .rej
    | .reach _ _ (_ + 1) => .exist
    | .guess _ _ _ w => if w.length < W then .exist else .univ
    | .target _ _ w => if w.length < W then .exist else if G w.reverse = true then .exist else .rej
  next
    | .reach _ _ 0 => []
    | .reach u v (k + 1) => [.guess u v k []]
    | .guess u v k w =>
      if w.length < W then [.guess u v k (false :: w), .guess u v k (true :: w)]
      else [.reach u w.reverse k, .reach w.reverse v k]
    | .target u k w =>
      if w.length < W then [.target u k (false :: w), .target u k (true :: w)]
      else [.reach u w.reverse k]

variable {G : List Bool → Bool}

/-- Base case: a depth-`0` claim accepts iff `v = u` or `v` is one edge away. -/
theorem savitch_reach_zero (u v : List Bool) :
    (savitchATM E G W).eval 0 (.reach u v 0) = true ↔ u = v ∨ (E u v = true ∧ v.length = W) := by
  rw [ATM.eval_zero_iff]
  simp only [savitchATM]
  split_ifs with h <;> simp [h]

/-- **Bit-by-bit midpoint guessing.** With `j` bits left to guess, the guessing configuration
accepts at depth `D + j + 1` iff some completion `z` of the midpoint makes both halves accept at
depth `D`. -/
theorem savitch_guess (D : ℕ) (u v : List Bool) (k : ℕ) :
    ∀ (j : ℕ) (w : List Bool), j + w.length = W →
      ((savitchATM E G W).eval (D + j + 1) (.guess u v k w) = true ↔
        ∃ z : List Bool, z.length = j ∧
          (savitchATM E G W).eval D (.reach u (w.reverse ++ z) k) = true ∧
          (savitchATM E G W).eval D (.reach (w.reverse ++ z) v k) = true)
  | 0, w, hw => by
    have hlt : ¬ w.length < W := by omega
    have hm : (savitchATM E G W).mode (.guess u v k w) = .univ := by simp [savitchATM, hlt]
    have hn : (savitchATM E G W).next (.guess u v k w) = [.reach u w.reverse k, .reach w.reverse v k] := by
      simp [savitchATM, hlt]
    rw [show D + 0 + 1 = D + 1 by omega, ATM.eval_succ_univ D hm, hn]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h₁, h₂⟩; exact ⟨[], rfl, by simpa using h₁, by simpa using h₂⟩
    · rintro ⟨z, hz, h₁, h₂⟩
      rw [List.length_eq_zero_iff.mp hz, List.append_nil] at h₁ h₂
      exact ⟨h₁, h₂⟩
  | j + 1, w, hw => by
    have hlt : w.length < W := by omega
    have hm : (savitchATM E G W).mode (.guess u v k w) = .exist := by simp [savitchATM, hlt]
    rw [show D + (j + 1) + 1 = (D + j + 1) + 1 by omega, ATM.eval_succ_exist _ hm]
    have ih := fun b => savitch_guess D u v k j (b :: w) (by simp; omega)
    have hn : (savitchATM E G W).next (.guess u v k w) =
        [.guess u v k (false :: w), .guess u v k (true :: w)] := by simp [savitchATM, hlt]
    rw [hn]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨d, hd, hdt⟩
      rcases hd with rfl | rfl
      · obtain ⟨z, hz, h₁, h₂⟩ := (ih false).mp hdt
        exact ⟨false :: z, by simp [hz], by simpa using h₁, by simpa using h₂⟩
      · obtain ⟨z, hz, h₁, h₂⟩ := (ih true).mp hdt
        exact ⟨true :: z, by simp [hz], by simpa using h₁, by simpa using h₂⟩
    · rintro ⟨z, hz, h₁, h₂⟩
      cases z with
      | nil => simp at hz
      | cons b z =>
        have hz' : z.length = j := by simpa using hz
        have hb := (ih b).mpr ⟨z, hz', by simpa using h₁, by simpa using h₂⟩
        cases b
        · exact ⟨_, Or.inl rfl, hb⟩
        · exact ⟨_, Or.inr rfl, hb⟩

/-- **Bit-by-bit goal guessing.** With `j` bits left to guess, the goal-guessing configuration
accepts at depth `D + j + 1` iff some completion `z` is a goal reachable at depth `D`. -/
theorem savitch_target (D : ℕ) (u : List Bool) (k : ℕ) :
    ∀ (j : ℕ) (w : List Bool), j + w.length = W →
      ((savitchATM E G W).eval (D + j + 1) (.target u k w) = true ↔
        ∃ z : List Bool, z.length = j ∧ G (w.reverse ++ z) = true ∧
          (savitchATM E G W).eval D (.reach u (w.reverse ++ z) k) = true)
  | 0, w, hw => by
    have hlt : ¬ w.length < W := by omega
    rw [show D + 0 + 1 = D + 1 by omega]
    by_cases hG : G w.reverse = true
    · have hm : (savitchATM E G W).mode (.target u k w) = .exist := by
        simp [savitchATM, hlt, hG]
      have hn : (savitchATM E G W).next (.target u k w) = [.reach u w.reverse k] := by
        simp [savitchATM, hlt]
      rw [ATM.eval_succ_exist D hm, hn]
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨d, rfl, hd⟩; exact ⟨[], rfl, by simpa using hG, by simpa using hd⟩
      · rintro ⟨z, hz, _, hd⟩
        rw [List.length_eq_zero_iff.mp hz, List.append_nil] at hd
        exact ⟨_, rfl, hd⟩
    · have hm : (savitchATM E G W).mode (.target u k w) = .rej := by
        simp [savitchATM, hlt, hG]
      rw [ATM.eval_succ_rej D hm]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro z hz hGz
      rw [List.length_eq_zero_iff.mp hz, List.append_nil] at hGz
      exact absurd hGz hG
  | j + 1, w, hw => by
    have hlt : w.length < W := by omega
    have hm : (savitchATM E G W).mode (.target u k w) = .exist := by simp [savitchATM, hlt]
    rw [show D + (j + 1) + 1 = (D + j + 1) + 1 by omega, ATM.eval_succ_exist _ hm]
    have ih := fun b => savitch_target D u k j (b :: w) (by simp; omega)
    have hn : (savitchATM E G W).next (.target u k w) =
        [.target u k (false :: w), .target u k (true :: w)] := by simp [savitchATM, hlt]
    rw [hn]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨d, hd, hdt⟩
      rcases hd with rfl | rfl
      · obtain ⟨z, hz, h₁, h₂⟩ := (ih false).mp hdt
        exact ⟨false :: z, by simp [hz], by simpa using h₁, by simpa using h₂⟩
      · obtain ⟨z, hz, h₁, h₂⟩ := (ih true).mp hdt
        exact ⟨true :: z, by simp [hz], by simpa using h₁, by simpa using h₂⟩
    · rintro ⟨z, hz, h₁, h₂⟩
      cases z with
      | nil => simp at hz
      | cons b z =>
        have hz' : z.length = j := by simpa using hz
        have hb := (ih b).mpr ⟨z, hz', by simpa using h₁, by simpa using h₂⟩
        cases b
        · exact ⟨_, Or.inl rfl, hb⟩
        · exact ⟨_, Or.inr rfl, hb⟩

/-- **Theorem 3.2 core (CKS).** For a width-`W` source, the claim `reach u v k` accepts at depth
exactly `k (W + 2)` iff `v` is reachable from `u` within `2^k` steps. -/
theorem savitch_reach_eval : ∀ (k : ℕ) (u v : List Bool), u.length = W →
    ((savitchATM E G W).eval (k * (W + 2)) (.reach u v k) = true ↔ ReachLe E W (2 ^ k) u v)
  | 0, u, v, _ => by
    rw [Nat.zero_mul, savitch_reach_zero, pow_zero, reachLe_one]
  | k + 1, u, v, hu => by
    have hm : (savitchATM E G W).mode (.reach u v (k + 1)) = .exist := rfl
    rw [show (k + 1) * (W + 2) = (k * (W + 2) + W + 1) + 1 by ring, ATM.eval_succ_exist _ hm]
    have hn : (savitchATM E G W).next (.reach u v (k + 1)) = [.guess u v k []] := rfl
    rw [hn]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left]
    rw [savitch_guess (k * (W + 2)) u v k W [] (by simp), pow_succ, Nat.mul_comm (2 ^ k) 2, reachLe_double hu]
    simp only [List.reverse_nil, List.nil_append]
    constructor
    · rintro ⟨z, hz, h₁, h₂⟩
      exact ⟨z, hz, (savitch_reach_eval k u z hu).mp h₁, (savitch_reach_eval k z v hz).mp h₂⟩
    · rintro ⟨z, hz, h₁, h₂⟩
      exact ⟨z, hz, (savitch_reach_eval k u z hu).mpr h₁, (savitch_reach_eval k z v hz).mpr h₂⟩

/-- **Theorem 3.2 (CKS), goal form.** From a width-`W` source `u`, the root configuration
`target u k []` accepts at depth `k (W + 2) + W + 1` iff some width-`W` goal configuration is
reachable from `u` within `2^k` steps. -/
theorem savitch_eval_iff (u : List Bool) (hu : u.length = W) (k : ℕ) :
    (savitchATM E G W).eval (k * (W + 2) + W + 1) (.target u k []) = true ↔
      ∃ v, v.length = W ∧ G v = true ∧ ReachLe E W (2 ^ k) u v := by
  rw [savitch_target (k * (W + 2)) u k W [] (by simp)]
  simp only [List.reverse_nil, List.nil_append]
  constructor
  · rintro ⟨z, hz, hG, h⟩; exact ⟨z, hz, hG, (savitch_reach_eval k u z hu).mp h⟩
  · rintro ⟨z, hz, hG, h⟩; exact ⟨z, hz, hG, (savitch_reach_eval k u z hu).mpr h⟩

/-- **Theorem 3.2 (CKS), unbounded form.** With `k = W` rounds the midpoint-splitting machine
accepts at depth `W (W + 2) + W + 1 = O(W²)` iff some goal configuration is reachable at all. -/
theorem savitch_reachable_iff (u : List Bool) (hu : u.length = W) :
    (savitchATM E G W).eval (W * (W + 2) + W + 1) (.target u W []) = true ↔
      ∃ v n, G v = true ∧ Walk E W n u v := by
  rw [savitch_eval_iff u hu W]
  constructor
  · rintro ⟨v, _, hG, n, _, h⟩; exact ⟨v, n, hG, h⟩
  · rintro ⟨v, n, hG, h⟩; exact ⟨v, h.length_eq hu, hG, reach_shorten hu h⟩

end Savitch

/-- The edge relation of a configuration graph on bit strings: an edge leaves every active
configuration toward each of its successors. -/
def nEdge (N : ATM (List Bool)) (c d : List Bool) : Bool :=
  decide ((N.mode c).IsActive) && decide (d ∈ N.next c)

/-- The goal predicate of a configuration graph: accepting configurations. -/
def nGoal (N : ATM (List Bool)) (d : List Bool) : Bool := decide (N.mode d = .acc)

/-- Active-transition paths of a width-`W` configuration graph are walks of `nEdge`. -/
theorem walk_of_reach (N : ATM (List Bool)) (W : ℕ) {n : ℕ} {c d : List Bool}
    (h : N.Reach n c d) (hW : ∀ m e, N.Reach m c e → e.length = W) : Walk (nEdge N) W n c d := by
  induction h with
  | refl => exact .refl _
  | @step c d' e n ha hd _ ih =>
    refine .step (by simp [nEdge, ha, hd]) (hW 1 d' (.step ha hd (.refl d'))) (ih fun m f hf => ?_)
    exact hW (m + 1) f (.step ha hd hf)

/-- Walks of `nEdge` are active-transition paths. -/
theorem reach_of_walk (N : ATM (List Bool)) (W : ℕ) {n : ℕ} {c d : List Bool}
    (h : Walk (nEdge N) W n c d) : N.Reach n c d := by
  induction h with
  | refl => exact .refl _
  | step he _ _ ih =>
    simp only [nEdge, Bool.and_eq_true, decide_eq_true_eq] at he
    exact .step he.1 he.2 ih

/-- **`NSPACE(S) ⊆ ATIME(O(S²))` (CKS Theorem 3.2).** Let `N` be a nondeterministic machine on
bit-string configurations such that every configuration reachable from `root` has width `W`.
Then `N` accepts from `root` iff the midpoint-splitting machine accepts its root at depth
`W (W + 2) + W + 1`. -/
theorem nspace_subset_atime_sq (N : ATM (List Bool)) (hN : N.IsNondet) (W : ℕ)
    (root : List Bool) (hW : ∀ n d, N.Reach n root d → d.length = W) :
    N.Accepts root ↔
      (savitchATM (nEdge N) (nGoal N) W).eval (W * (W + 2) + W + 1) (.target root W []) =
        true := by
  have hroot : root.length = W := hW 0 root (.refl root)
  rw [savitch_reachable_iff root hroot, N.accepts_iff_exists_eval]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, -, d, hr, hd⟩ := (N.eval_iff_path_of_nondet hN).mp ht
    exact ⟨d, n, by simp [nGoal, hd], walk_of_reach N W hr hW⟩
  · rintro ⟨d, n, hG, h⟩
    refine ⟨n, (N.eval_iff_path_of_nondet hN).mpr ⟨n, le_refl _, d, reach_of_walk N W h, ?_⟩⟩
    simpa [nGoal] using hG

/-- The midpoint-splitting depth `W (W + 2) + W + 1` is at most `2 (W + 1)²`. -/
theorem savitch_depth_le (W : ℕ) : W * (W + 2) + W + 1 ≤ 2 * (W + 1) ^ 2 := by
  nlinarith

/-! ## Section 5: Alternating Tableau Verification (`DTIME(T) ⊆ ASPACE(O(log T))`) -/

/-- A width-3 local tableau over the alphabet `Γ`: row `0` is `init`, and each later cell is
determined by the three cells above it via `rule`. -/
structure LocalTableau (Γ : Type) where
  -- The initial row.
  init : ℤ → Γ
  -- The local update rule (left, center, right neighbors one row above).
  rule : Γ → Γ → Γ → Γ

/-- The cell at row `t` and position `p` of a local tableau. -/
def LocalTableau.cell {Γ : Type} (A : LocalTableau Γ) : ℕ → ℤ → Γ
  | 0, p => A.init p
  | t + 1, p => A.rule (A.cell t (p - 1)) (A.cell t p) (A.cell t (p + 1))

/-- Configurations of the tableau-verifying alternating machine. -/
inductive TabCfg (Γ : Type) where
  -- Claim: the cell at row `t`, position `p` holds `a`.
  | claim (t : ℕ) (p : ℤ) (a : Γ)
  -- Universal check of three guessed predecessor cells of row `t + 1`, position `p`.
  | triple (t : ℕ) (p : ℤ) (x y z : Γ)
  -- Root: some cell of row `T` within positions `[-T, T]` holds a goal symbol.
  | root (T : ℕ)

/-- The positions `-T, …, T`. -/
def positions (T : ℕ) : List ℤ := (List.range (2 * T + 1)).map fun i : ℕ => (i : ℤ) - (T : ℤ)

/-- Membership in `positions T`. -/
theorem mem_positions {T : ℕ} {p : ℤ} : p ∈ positions T ↔ -(T : ℤ) ≤ p ∧ p ≤ T := by
  simp only [positions, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(p + T).toNat, by omega, by omega⟩

section Tableau

variable {Γ : Type} [DecidableEq Γ]

/-- The existential guesses for the claim `(t + 1, p, a)`: all triples of candidate
predecessor symbols consistent with the local rule. -/
def guesses (A : LocalTableau Γ) (cells : List Γ) (t : ℕ) (p : ℤ) (a : Γ) : List (TabCfg Γ) :=
  cells.flatMap fun x => cells.flatMap fun y =>
    (cells.filter fun z => decide (A.rule x y z = a)).map fun z => .triple t p x y z

/-- Membership in the guess list. -/
theorem mem_guesses {A : LocalTableau Γ} {cells : List Γ} {t : ℕ} {p : ℤ} {a : Γ}
    {d : TabCfg Γ} : d ∈ guesses A cells t p a ↔
      ∃ x ∈ cells, ∃ y ∈ cells, ∃ z ∈ cells, A.rule x y z = a ∧ d = .triple t p x y z := by
  simp only [guesses, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, y, hy, z, ⟨hz, hr⟩, rfl⟩; exact ⟨x, hx, y, hy, z, hz, hr, rfl⟩
  · rintro ⟨x, hx, y, hy, z, hz, hr, rfl⟩; exact ⟨x, hx, y, hy, z, ⟨hz, hr⟩, rfl⟩

/-- The tableau-verifying alternating machine (CKS Theorem 3.4): claims at row `t + 1` guess
three predecessor symbols existentially and check them universally; claims at row `0` compare
with the initial row; the root guesses a goal cell of row `T`. -/
def tableauATM (A : LocalTableau Γ) (cells goal : List Γ) : ATM (TabCfg Γ) where
  mode
    | .claim 0 p a => if A.init p = a then .acc else .rej
    | .claim (_ + 1) _ _ => .exist
    | .triple .. => .univ
    | .root _ => .exist
  next
    | .claim 0 _ _ => []
    | .claim (t + 1) p a => guesses A cells t p a
    | .triple t p x y z => [.claim t (p - 1) x, .claim t p y, .claim t (p + 1) z]
    | .root T => (positions T).flatMap fun p => goal.map fun a => .claim T p a

/-- **Theorem 3.4 correctness (CKS).** If `cells` lists every symbol, the claim `(t, p, a)`
accepts at depth `2t` iff the tableau really holds `a` at `(t, p)`. -/
theorem tableau_eval_iff (A : LocalTableau Γ) (cells goal : List Γ) (hcells : ∀ a, a ∈ cells) :
    ∀ (t : ℕ) (p : ℤ) (a : Γ),
      (tableauATM A cells goal).eval (2 * t) (.claim t p a) = true ↔ A.cell t p = a
  | 0, p, a => by
    rw [Nat.mul_zero, ATM.eval_zero_iff]
    show (if A.init p = a then Mode.acc else Mode.rej) = .acc ↔ A.init p = a
    split_ifs with h <;> simp [h]
  | t + 1, p, a => by
    have hm : (tableauATM A cells goal).mode (.claim (t + 1) p a) = .exist := rfl
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, ATM.eval_succ_exist _ hm]
    have htr : ∀ x y z,
        (tableauATM A cells goal).eval (2 * t + 1) (.triple t p x y z) = true ↔
          A.cell t (p - 1) = x ∧ A.cell t p = y ∧ A.cell t (p + 1) = z := by
      intro x y z
      have hu : (tableauATM A cells goal).mode (.triple t p x y z) = .univ := rfl
      have hn : (tableauATM A cells goal).next (.triple t p x y z) =
          [.claim t (p - 1) x, .claim t p y, .claim t (p + 1) z] := rfl
      rw [ATM.eval_succ_univ _ hu, hn]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      rw [tableau_eval_iff A cells goal hcells t, tableau_eval_iff A cells goal hcells t,
        tableau_eval_iff A cells goal hcells t]
    have hn : (tableauATM A cells goal).next (.claim (t + 1) p a) = guesses A cells t p a := rfl
    rw [hn]
    constructor
    · rintro ⟨d, hd, hdt⟩
      obtain ⟨x, -, y, -, z, -, hr, rfl⟩ := mem_guesses.mp hd
      obtain ⟨rfl, rfl, rfl⟩ := (htr x y z).mp hdt
      exact hr
    · intro h
      exact ⟨.triple t p (A.cell t (p - 1)) (A.cell t p) (A.cell t (p + 1)),
        mem_guesses.mpr ⟨_, hcells _, _, hcells _, _, hcells _, h, rfl⟩,
        (htr _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩

/-- **Theorem 3.4, root form.** The root configuration accepts at depth `2T + 1` iff some cell
of row `T` within positions `[-T, T]` holds a goal symbol. -/
theorem tableau_root_iff (A : LocalTableau Γ) (cells goal : List Γ) (hcells : ∀ a, a ∈ cells)
    (T : ℕ) : (tableauATM A cells goal).eval (2 * T + 1) (.root T) = true ↔
      ∃ p : ℤ, -(T : ℤ) ≤ p ∧ p ≤ T ∧ ∃ a ∈ goal, A.cell T p = a := by
  have hm : (tableauATM A cells goal).mode (.root T) = .exist := rfl
  have hn : (tableauATM A cells goal).next (.root T) =
      (positions T).flatMap fun p => goal.map fun a => .claim T p a := rfl
  rw [ATM.eval_succ_exist _ hm, hn]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨d, ⟨p, hp, a, ha, rfl⟩, hd⟩
    exact ⟨p, (mem_positions.mp hp).1, (mem_positions.mp hp).2, a, ha,
      (tableau_eval_iff A cells goal hcells T p a).mp hd⟩
  · rintro ⟨p, h1, h2, a, ha, hc⟩
    exact ⟨_, ⟨p, mem_positions.mpr ⟨h1, h2⟩, a, ha, rfl⟩,
      (tableau_eval_iff A cells goal hcells T p a).mpr hc⟩

/-- Every computation path from a claim at row `t` halts within `2t` steps. -/
theorem tableau_halts (A : LocalTableau Γ) (cells goal : List Γ) :
    ∀ (t : ℕ) (p : ℤ) (a : Γ), (tableauATM A cells goal).HaltsIn (2 * t) (.claim t p a)
  | 0, p, a => by
    show (if A.init p = a then Mode.acc else Mode.rej) = .acc ∨
      (if A.init p = a then Mode.acc else Mode.rej) = .rej
    split_ifs <;> simp
  | t + 1, p, a => by
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring]
    refine Or.inr (Or.inr fun d hd => ?_)
    obtain ⟨x, -, y, -, z, -, -, rfl⟩ := mem_guesses.mp hd
    refine Or.inr (Or.inr fun d' hd' => ?_)
    have hn : (tableauATM A cells goal).next (.triple t p x y z) =
        [.claim t (p - 1) x, .claim t p y, .claim t (p + 1) z] := rfl
    rw [hn] at hd'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd'
    rcases hd' with rfl | rfl | rfl <;> exact tableau_halts A cells goal t _ _

/-- Every computation path from the root of row `T` halts within `2T + 1` steps. -/
theorem tableau_root_halts (A : LocalTableau Γ) (cells goal : List Γ) (T : ℕ) :
    (tableauATM A cells goal).HaltsIn (2 * T + 1) (.root T) := by
  refine Or.inr (Or.inr fun d hd => ?_)
  have hn : (tableauATM A cells goal).next (.root T) =
      (positions T).flatMap fun p => goal.map fun a => .claim T p a := rfl
  rw [hn] at hd
  simp only [List.mem_flatMap, List.mem_map] at hd
  obtain ⟨p, -, a, -, rfl⟩ := hd
  exact tableau_halts A cells goal T p a

end Tableau

/-- Size of a tableau configuration: the binary lengths of the row and position indices plus a
constant number of cells for the sign and the stored symbols. -/
def TabCfg.size {Γ : Type} : TabCfg Γ → ℕ
  | .claim t p _ => Nat.size t + Nat.size p.natAbs + 2
  | .triple t p _ _ _ => Nat.size t + Nat.size p.natAbs + 4
  | .root T => Nat.size T + 1

/-- Invariant of configurations reachable from a root of row `T` whose initial positions have
absolute value at most `P`: rows stay at most `T` and positions drift by at most one per row. -/
def TabInv {Γ : Type} (T P : ℕ) : TabCfg Γ → Prop
  | .claim t p _ => t ≤ T ∧ p + t ≤ (P : ℤ) + T ∧ -p + t ≤ (P : ℤ) + T
  | .triple t p _ _ _ => t + 1 ≤ T ∧ p + t + 1 ≤ (P : ℤ) + T ∧ -p + t + 1 ≤ (P : ℤ) + T
  | .root T' => T' = T ∧ T ≤ P

section TableauSpace

variable {Γ : Type} [DecidableEq Γ]

/-- The tableau invariant is preserved by every transition. -/
theorem tabInv_succ (A : LocalTableau Γ) (cells goal : List Γ) {T P : ℕ} {c d : TabCfg Γ}
    (hc : TabInv T P c) (hd : d ∈ (tableauATM A cells goal).next c) : TabInv T P d := by
  cases c with
  | claim t p a =>
    cases t with
    | zero => cases hd
    | succ t =>
      obtain ⟨x, -, y, -, z, -, -, rfl⟩ := mem_guesses.mp hd
      simp only [TabInv] at hc ⊢
      push_cast at hc
      omega
  | triple t p x y z =>
    have hn : (tableauATM A cells goal).next (.triple t p x y z) =
        [.claim t (p - 1) x, .claim t p y, .claim t (p + 1) z] := rfl
    rw [hn] at hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    simp only [TabInv] at hc
    rcases hd with rfl | rfl | rfl <;> simp only [TabInv] <;> omega
  | root T' =>
    have hn : (tableauATM A cells goal).next (.root T') =
        (positions T').flatMap fun p => goal.map fun a => .claim T' p a := rfl
    rw [hn] at hd
    simp only [List.mem_flatMap, List.mem_map] at hd
    obtain ⟨p, hp, a, -, rfl⟩ := hd
    have := mem_positions.mp hp
    simp only [TabInv] at hc ⊢
    omega

/-- The tableau invariant holds along every path. -/
theorem tabInv_reach (A : LocalTableau Γ) (cells goal : List Γ) {T P n : ℕ} {c d : TabCfg Γ}
    (h : (tableauATM A cells goal).Reach n c d) (hc : TabInv T P c) : TabInv T P d := by
  induction h with
  | refl => exact hc
  | step _ hd _ ih => exact ih (tabInv_succ A cells goal hc hd)

omit [DecidableEq Γ] in
/-- Configurations satisfying the invariant have size `O(log T + log P)`. -/
theorem size_le_of_tabInv {T P : ℕ} {c : TabCfg Γ} (h : TabInv T P c) :
    c.size ≤ Nat.size T + Nat.size (P + T) + 4 := by
  cases c with
  | claim t p a =>
    simp only [TabInv] at h
    have h1 : Nat.size t ≤ Nat.size T := Nat.size_le_size h.1
    have h2 : Nat.size p.natAbs ≤ Nat.size (P + T) := Nat.size_le_size (by omega)
    simp only [TabCfg.size]
    omega
  | triple t p x y z =>
    simp only [TabInv] at h
    have h1 : Nat.size t ≤ Nat.size T := Nat.size_le_size (by omega)
    have h2 : Nat.size p.natAbs ≤ Nat.size (P + T) := Nat.size_le_size (by omega)
    simp only [TabCfg.size]
    omega
  | root T' =>
    simp only [TabInv] at h
    simp only [TabCfg.size, h.1]
    omega

/-- **Theorem 3.4 space bound (CKS).** Every configuration reachable from the root of row `T`
has size at most `size(T) + size(2T) + 4 = O(log T)`. -/
theorem tableau_space_bound (A : LocalTableau Γ) (cells goal : List Γ) (T : ℕ) :
    (tableauATM A cells goal).SpaceBound TabCfg.size (Nat.size T + Nat.size (T + T) + 4)
      (.root T) :=
  fun _ _ h => size_le_of_tabInv (tabInv_reach A cells goal h ⟨rfl, le_refl T⟩)

/-- Every configuration reachable from a claim `(T, p₀, a)` has size at most
`size(T) + size(|p₀| + T) + 4`. -/
theorem tableau_claim_space_bound (A : LocalTableau Γ) (cells goal : List Γ) (T : ℕ) (p₀ : ℤ)
    (a : Γ) : (tableauATM A cells goal).SpaceBound TabCfg.size
      (Nat.size T + Nat.size (p₀.natAbs + T) + 4) (.claim T p₀ a) :=
  fun _ _ h => size_le_of_tabInv (tabInv_reach A cells goal h ⟨le_refl T, by omega, by omega⟩)

end TableauSpace

/-! ### Deterministic one-tape Turing machines have local tableaux -/

/-- Integer displacement of a head movement. -/
def _root_.PNP.CKSAlternatingTMCore.Dir.toInt : Dir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A deterministic one-tape Turing machine over a two-way infinite tape indexed by `ℤ`:
a transition function and a set of halting states (which never move). -/
structure DTM1 (Q Γ : Type) where
  -- Transition: state and scanned symbol ↦ next state, written symbol, head move.
  delta : Q → Γ → Q × Γ × Dir
  -- Halting states.
  halting : Q → Bool

/-- Configurations of a `DTM1`: state, head position, and tape contents. -/
structure Cfg1 (Q Γ : Type) where
  -- Control state.
  state : Q
  -- Head position.
  head : ℤ
  -- Tape contents.
  tape : ℤ → Γ

namespace DTM1

variable {Q Γ : Type}

/-- One step of a `DTM1`; halting configurations are fixed points. -/
def step (M : DTM1 Q Γ) (c : Cfg1 Q Γ) : Cfg1 Q Γ :=
  if M.halting c.state then c
  else ⟨(M.delta c.state (c.tape c.head)).1,
    c.head + (M.delta c.state (c.tape c.head)).2.2.toInt,
    Function.update c.tape c.head (M.delta c.state (c.tape c.head)).2.1⟩

/-- The tableau cell of a configuration at position `p`: the tape symbol and, if the head is
there, the control state. -/
def cellOf (c : Cfg1 Q Γ) (p : ℤ) : Γ × Option Q :=
  (c.tape p, if c.head = p then some c.state else none)

/-- The state entering a cell from a neighbor holding the head `o` over symbol `sym`, if that
neighbor moves in direction `d`. -/
def arrive (M : DTM1 Q Γ) (o : Option Q) (sym : Γ) (d : Dir) : Option Q :=
  match o with
  | some q => if M.halting q = false ∧ (M.delta q sym).2.2 = d then some (M.delta q sym).1 else none
  | none => none

/-- The local update rule of a `DTM1` space–time diagram. -/
def rule (M : DTM1 Q Γ) (l m r : Γ × Option Q) : Γ × Option Q :=
  match m.2 with
  | some q =>
    if M.halting q then m
    else ((M.delta q m.1).2.1,
      if (M.delta q m.1).2.2 = .stay then some (M.delta q m.1).1 else none)
  | none => (m.1, (M.arrive l.2 l.1 .right).orElse fun _ => M.arrive r.2 r.1 .left)

/-- **Locality of Turing-machine computation.** The cell at position `p` after one step is
determined by the three cells around `p` before the step. -/
theorem cellOf_step (M : DTM1 Q Γ) (c : Cfg1 Q Γ) (p : ℤ) :
    cellOf (M.step c) p = M.rule (cellOf c (p - 1)) (cellOf c p) (cellOf c (p + 1)) := by
  obtain ⟨q, h, τ⟩ := c
  by_cases hq : M.halting q = true
  · have hs : M.step ⟨q, h, τ⟩ = ⟨q, h, τ⟩ := by simp [step, hq]
    rw [hs]
    by_cases hp : h = p
    · subst hp; simp [cellOf, rule, hq]
    · have hl : (if h = p - 1 then some q else none) = (none : Option Q) ∨
          (if h = p - 1 then some q else none) = some q := by split_ifs <;> simp
      simp only [cellOf, rule, hp, ↓reduceIte]
      simp only [arrive]
      split_ifs <;> simp_all
  · have hq' : M.halting q = false := by simpa using hq
    set r := M.delta q (τ h) with hr
    have hs : M.step ⟨q, h, τ⟩ = ⟨r.1, h + r.2.2.toInt, Function.update τ h r.2.1⟩ := by
      simp [step, hq', hr]
    rw [hs]
    by_cases hp : h = p
    · subst hp
      simp only [cellOf, rule, ↓reduceIte, hq', Function.update_self, ← hr]
      cases hd : r.2.2 <;> simp [Dir.toInt]
    · by_cases hl : h = p - 1
      · obtain rfl : p = h + 1 := by omega
        have hne : h + 1 ≠ h := by omega
        simp only [cellOf, rule, show ¬ (h = h + 1) from fun e => hne e.symm, ↓reduceIte,
          add_sub_cancel_right, show ¬ (h = h + 1 + 1) by omega, arrive, hq',
          Function.update_of_ne hne, ← hr]
        cases hd : r.2.2 <;> simp [Dir.toInt]
      · by_cases hr' : h = p + 1
        · obtain rfl : p = h - 1 := by omega
          have hne : h - 1 ≠ h := by omega
          simp only [cellOf, rule, show ¬ (h = h - 1) from fun e => hne e.symm, ↓reduceIte,
            sub_add_cancel, show ¬ (h = h - 1 - 1) by omega, arrive, hq',
            Function.update_of_ne hne, ← hr]
          cases hd : r.2.2
          · have e : h + -1 = h - 1 := by omega
            simp [Dir.toInt, Option.orElse, e]
          · simp [Dir.toInt, Option.orElse, hp]
          · have e : ¬ h + 1 = h - 1 := by omega
            simp [Dir.toInt, Option.orElse, e]
        · have hne : p ≠ h := fun e => hp e.symm
          have hmv : h + r.2.2.toInt ≠ p := by
            cases r.2.2 <;> simp only [Dir.toInt] <;> omega
          simp only [cellOf, rule, hp, hl, hr', hmv, ↓reduceIte, Function.update_of_ne hne, arrive]
          rfl

/-- The space–time diagram of a `DTM1` started from `c₀`, as a local tableau. -/
def tableau (M : DTM1 Q Γ) (c₀ : Cfg1 Q Γ) : LocalTableau (Γ × Option Q) :=
  ⟨cellOf c₀, M.rule⟩

/-- The local tableau of a `DTM1` is exactly its sequence of configurations. -/
theorem tableau_cell (M : DTM1 Q Γ) (c₀ : Cfg1 Q Γ) :
    ∀ (t : ℕ) (p : ℤ), (M.tableau c₀).cell t p = cellOf (M.step^[t] c₀) p
  | 0, _ => rfl
  | t + 1, p => by
    show M.rule ((M.tableau c₀).cell t (p - 1)) ((M.tableau c₀).cell t p)
      ((M.tableau c₀).cell t (p + 1)) = _
    rw [tableau_cell M c₀ t, tableau_cell M c₀ t, tableau_cell M c₀ t,
      Function.iterate_succ_apply', cellOf_step]

/-- One step moves the head by at most one cell. -/
theorem head_step (M : DTM1 Q Γ) (c : Cfg1 Q Γ) :
    c.head - 1 ≤ (M.step c).head ∧ (M.step c).head ≤ c.head + 1 := by
  unfold step
  split_ifs
  · omega
  · cases (M.delta c.state (c.tape c.head)).2.2 <;> simp only [Dir.toInt] <;> omega

/-- After `t` steps the head is within `t` cells of its start. -/
theorem head_iterate (M : DTM1 Q Γ) (c₀ : Cfg1 Q Γ) : ∀ t : ℕ,
    c₀.head - t ≤ (M.step^[t] c₀).head ∧ (M.step^[t] c₀).head ≤ c₀.head + t
  | 0 => by simp
  | t + 1 => by
    have ih := head_iterate M c₀ t
    have hs := head_step M (M.step^[t] c₀)
    rw [Function.iterate_succ_apply']
    push_cast
    omega

/-- **`DTIME(T) ⊆ ASPACE(O(log T))` for one-tape machines (CKS Theorem 3.4).** Started with
the head at `0`, a `DTM1` is in state `qacc` at time `T` iff the tableau-verifying alternating
machine accepts its root at depth `2T + 1`. Every computation path of that machine halts within
`2T + 1` steps and every reachable configuration has size at most `size(T) + size(2T) + 4`. -/
theorem dtm1_in_alogspace [DecidableEq Q] [DecidableEq Γ] (M : DTM1 Q Γ) (c₀ : Cfg1 Q Γ)
    (h0 : c₀.head = 0) (qacc : Q) (cells : List (Γ × Option Q)) (hcells : ∀ a, a ∈ cells)
    (syms : List Γ) (hsyms : ∀ a, a ∈ syms) (T : ℕ) :
    ((M.step^[T] c₀).state = qacc ↔
      (tableauATM (M.tableau c₀) cells (syms.map fun a => (a, some qacc))).eval (2 * T + 1)
        (.root T) = true) ∧
    (tableauATM (M.tableau c₀) cells (syms.map fun a => (a, some qacc))).HaltsIn (2 * T + 1)
        (.root T) ∧
    (tableauATM (M.tableau c₀) cells (syms.map fun a => (a, some qacc))).SpaceBound
        TabCfg.size (Nat.size T + Nat.size (T + T) + 4) (.root T) := by
  refine ⟨?_, tableau_root_halts _ _ _ T, tableau_space_bound _ _ _ T⟩
  rw [tableau_root_iff _ _ _ hcells]
  have hb := head_iterate M c₀ T
  rw [h0] at hb
  constructor
  · intro hst
    refine ⟨(M.step^[T] c₀).head, by omega, by omega,
      ((M.step^[T] c₀).tape (M.step^[T] c₀).head, some qacc), List.mem_map_of_mem (hsyms _), ?_⟩
    rw [tableau_cell]
    simp [cellOf, hst]
  · rintro ⟨p, -, -, a, ha, hc⟩
    rw [tableau_cell] at hc
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
    simp only [cellOf, Prod.mk.injEq] at hc
    split_ifs at hc with hp
    · simpa using hc.2
    · simp at hc

end DTM1

end PNP.CKSAlternatingTimeVsSpaceCore
