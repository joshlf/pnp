/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.Language
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Finite-State Transducers and Rational Word Relations (Elgot & Mezei 1965)

This module develops the foundational theory of finite-state transducers (`FST`) and rational
word relations over finite monoid products `List α × List β`, following C. C. Elgot and
J. E. Mezei, *On Relations Defined by Generalized Finite Automata*, IBM Journal of Research and
Development 9(1):47–68 (1965), `doi:10.1147/rd.91.0047`.

## Main Definitions and Results

- `FST Q α β` and `FST.rel`: generalized finite-state transducers reading finite input blocks
  `u : List α` and emitting finite output blocks `v : List β`, together with `IsRationalRel`.
- `NormFST Q α β` and `fstToNormFST`: normalized letter-or-epsilon transducers (`|u| ≤ 1` and
  `|v| ≤ 1`) with exact relation preservation `fstToNormFST_rel` and equivalence
  `isRationalRel_iff_normFST`.
- `RatExpr α β` and `em65_fst_iff_rational_expr`: Kleene / Elgot–Mezei equivalence between
  finite-state transducer acceptance and rational expressions over `List α × List β` under union,
  componentwise concatenation, and Kleene star (constructive Thompson translation in one
  direction and McNaughton–Yamada state elimination in the other).
- Structural closures: union (`fstUnion`), concatenation (`fstConcat`), Kleene star (`fstStar`),
  inversion (`fstInverse`), reversal (`fstReverse`), domain and range regularity
  (`fstDomain_isRegular`, `fstRange_isRegular`), regular image and preimage preservation
  (`em65_rational_image_reg`, `em65_rational_preimage_reg`), and identity, homomorphism,
  inverse-homomorphism, and regular-language identity transducers.

## Prior-Art Note

General finite-state language theory (`DFA`, `NFA`, `εNFA`, `Language.IsRegular`) is imported
from `Mathlib.Computability`; finite automata over regular languages have also been formalized
in libraries such as Coq `reglang` and Lean `cslib-frontier`. This module builds the
two-tape rational-relation transducer layer on top of Mathlib's `Language.IsRegular`.
-/

namespace PNP.EM65FiniteTransducerCore

section CoreDefinitions

variable {Q α β : Type}

/-- A single transition of a generalized finite-state transducer from state `src` to state `dst`,
reading input word `inp : List α` and emitting output word `out : List β`. -/
structure Trans (Q α β : Type) where
  -- Source state of the transition.
  src : Q
  -- Input block consumed by the transition.
  inp : List α
  -- Output block emitted by the transition.
  out : List β
  -- Destination state of the transition.
  dst : Q
  deriving DecidableEq

/-- A generalized finite-state transducer (Elgot & Mezei 1965) with finite lists of initial
states, accepting states, and block transitions. -/
structure FST (Q α β : Type) where
  -- Initial states of the transducer.
  init : List Q
  -- Accepting states of the transducer.
  accept : List Q
  -- Finite list of block transitions.
  trans : List (Trans Q α β)

/-- Inductive multi-step run relation for a generalized finite-state transducer `T`:
`T.Run q₁ q₂ u v` means `T` can move from `q₁` to `q₂` while consuming `u` and emitting `v`. -/
inductive FST.Run (T : FST Q α β) : Q → Q → List α → List β → Prop where
  -- Zero-step empty run at any state `q`.
  | nil (q : Q) : T.Run q q [] []
  -- Prepending a single transition `⟨q₁, u₁, v₁, q₂⟩ ∈ T.trans` to a run from `q₂` to `q₃`.
  | step {q₁ q₂ q₃ : Q} {u₁ u₂ : List α} {v₁ v₂ : List β}
      (ht : ⟨q₁, u₁, v₁, q₂⟩ ∈ T.trans) (hr : T.Run q₂ q₃ u₂ v₂) :
      T.Run q₁ q₃ (u₁ ++ u₂) (v₁ ++ v₂)

/-- Concatenation of two consecutive runs of an `FST`. -/
theorem FST.Run.append {T : FST Q α β} {q₁ q₂ q₃ : Q} {u₁ u₂ : List α} {v₁ v₂ : List β}
    (h₁ : T.Run q₁ q₂ u₁ v₁) (h₂ : T.Run q₂ q₃ u₂ v₂) :
    T.Run q₁ q₃ (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | step ht _ ih =>
      rw [List.append_assoc, List.append_assoc]
      exact FST.Run.step ht (ih h₂)

/-- Single-transition run of an `FST`. -/
theorem FST.Run.single {T : FST Q α β} {q₁ q₂ : Q} {u : List α} {v : List β}
    (ht : ⟨q₁, u, v, q₂⟩ ∈ T.trans) : T.Run q₁ q₂ u v := by
  simpa using FST.Run.step ht (FST.Run.nil q₂)

/-- The word relation `T.rel ⊆ List α × List β` accepted by a finite-state transducer `T`. -/
def FST.rel (T : FST Q α β) : Set (List α × List β) :=
  {p | ∃ q₀ ∈ T.init, ∃ qf ∈ T.accept, T.Run q₀ qf p.1 p.2}

/-- Membership characterization for `FST.rel`. -/
theorem FST.mem_rel_iff {T : FST Q α β} {u : List α} {v : List β} :
    (u, v) ∈ T.rel ↔ ∃ q₀ ∈ T.init, ∃ qf ∈ T.accept, T.Run q₀ qf u v := Iff.rfl

/-- All states syntactically referenced by `T` (initial, accepting, or transition endpoints). -/
def FST.usedStates (T : FST Q α β) : List Q :=
  T.init ++ T.accept ++ T.trans.map Trans.src ++ T.trans.map Trans.dst

/-- A word relation `R ⊆ List α × List β` is rational (Elgot & Mezei 1965) if it is accepted
by some finite-state transducer over a finite state space `Q`. -/
def IsRationalRel (R : Set (List α × List β)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (T : FST Q α β), T.rel = R

/-- Converts an optional single symbol into a word of length at most one. -/
def optToList {α : Type} : Option α → List α
  | none => []
  | some a => [a]

/-- A normalized transition reading at most one input symbol and emitting at most one output
symbol. -/
structure NormTrans (Q α β : Type) where
  -- Source state.
  src : Q
  -- Optional single input symbol (`none` represents ε).
  inp : Option α
  -- Optional single output symbol (`none` represents ε).
  out : Option β
  -- Destination state.
  dst : Q
  deriving DecidableEq

/-- A normalized letter-or-epsilon finite-state transducer where every edge satisfies
`|u| ≤ 1` and `|v| ≤ 1`. -/
structure NormFST (Q α β : Type) where
  -- Initial states.
  init : List Q
  -- Accepting states.
  accept : List Q
  -- Finite list of normalized transitions.
  trans : List (NormTrans Q α β)

/-- Inductive multi-step run relation for a normalized transducer `NormFST`. -/
inductive NormFST.Run (T : NormFST Q α β) : Q → Q → List α → List β → Prop where
  -- Zero-step empty run.
  | nil (q : Q) : T.Run q q [] []
  -- Prepending a single normalized edge to a run.
  | step {q₁ q₂ q₃ : Q} {a : Option α} {b : Option β} {u : List α} {v : List β}
      (ht : ⟨q₁, a, b, q₂⟩ ∈ T.trans) (hr : T.Run q₂ q₃ u v) :
      T.Run q₁ q₃ (optToList a ++ u) (optToList b ++ v)

/-- Concatenation of two consecutive runs of a `NormFST`. -/
theorem NormFST.Run.append {T : NormFST Q α β} {q₁ q₂ q₃ : Q} {u₁ u₂ : List α} {v₁ v₂ : List β}
    (h₁ : T.Run q₁ q₂ u₁ v₁) (h₂ : T.Run q₂ q₃ u₂ v₂) :
    T.Run q₁ q₃ (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | step ht _ ih =>
      rw [List.append_assoc, List.append_assoc]
      exact NormFST.Run.step ht (ih h₂)

/-- The word relation accepted by a `NormFST`. -/
def NormFST.rel (T : NormFST Q α β) : Set (List α × List β) :=
  {p | ∃ q₀ ∈ T.init, ∃ qf ∈ T.accept, T.Run q₀ qf p.1 p.2}

/-- Membership characterization for `NormFST.rel`. -/
theorem NormFST.mem_rel_iff {T : NormFST Q α β} {u : List α} {v : List β} :
    (u, v) ∈ T.rel ↔ ∃ q₀ ∈ T.init, ∃ qf ∈ T.accept, T.Run q₀ qf u v := Iff.rfl

/-- All states syntactically referenced by a normalized transducer `T`. -/
def NormFST.usedStates (T : NormFST Q α β) : List Q :=
  T.init ++ T.accept ++ T.trans.map NormTrans.src ++ T.trans.map NormTrans.dst

/-- Every state appearing as the source of a non-empty run or at an initial/accepting endpoint
lies in `T.usedStates`. -/
theorem NormFST.mem_usedStates_of_init {T : NormFST Q α β} {q : Q} (h : q ∈ T.init) :
    q ∈ T.usedStates := by
  simp [NormFST.usedStates, h]

/-- Every accepting state lies in `T.usedStates`. -/
theorem NormFST.mem_usedStates_of_accept {T : NormFST Q α β} {q : Q} (h : q ∈ T.accept) :
    q ∈ T.usedStates := by
  simp [NormFST.usedStates, h]

/-- Every transition source lies in `T.usedStates`. -/
theorem NormFST.mem_usedStates_of_trans_src {T : NormFST Q α β} {e : NormTrans Q α β}
    (h : e ∈ T.trans) : e.src ∈ T.usedStates := by
  simp only [NormFST.usedStates, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨e, h, rfl⟩)

/-- Every transition destination lies in `T.usedStates`. -/
theorem NormFST.mem_usedStates_of_trans_dst {T : NormFST Q α β} {e : NormTrans Q α β}
    (h : e ∈ T.trans) : e.dst ∈ T.usedStates := by
  simp only [NormFST.usedStates, List.mem_append, List.mem_map]
  exact Or.inr ⟨e, h, rfl⟩

/-- Embeds any normalized transducer `NormFST` directly as a generalized `FST`. -/
def NormFST.toFST (T : NormFST Q α β) : FST Q α β where
  init := T.init
  accept := T.accept
  trans := T.trans.map (fun e => ⟨e.src, optToList e.inp, optToList e.out, e.dst⟩)

/-- `NormFST.toFST` preserves multi-step runs identically. -/
theorem NormFST.toFST_run_iff (T : NormFST Q α β) (q₁ q₂ : Q) (u : List α) (v : List β) :
    T.toFST.Run q₁ q₂ u v ↔ T.Run q₁ q₂ u v := by
  constructor
  · intro h
    induction h with
    | nil q => exact NormFST.Run.nil q
    | step ht _ ih =>
        simp only [NormFST.toFST, List.mem_map] at ht
        rcases ht with ⟨e, he, hEq⟩
        cases hEq
        exact NormFST.Run.step he ih
  · intro h
    induction h with
    | nil q => exact FST.Run.nil q
    | step ht _ ih =>
        exact FST.Run.step (List.mem_map.mpr ⟨_, ht, rfl⟩) ih

/-- `NormFST.toFST` preserves the accepted word relation identically. -/
theorem NormFST.toFST_rel (T : NormFST Q α β) : T.toFST.rel = T.rel := by
  ext ⟨u, v⟩
  simp only [FST.rel, NormFST.rel, Set.mem_ofPred_eq, NormFST.toFST]
  refine exists_congr fun q₀ => and_congr_right fun _ =>
    exists_congr fun qf => and_congr_right fun _ => ?_
  exact T.toFST_run_iff q₀ qf u v

end CoreDefinitions

section Normalization

variable {Q α β : Type}

/-- Decomposes an input/output block pair `(u, v)` into a sequence of single-symbol steps,
first reading the letters of `u` with ε output, then emitting the letters of `v` with ε input. -/
def splitSteps (u : List α) (v : List β) : List (Option α × Option β) :=
  u.map (fun a => (some a, none)) ++ v.map (fun b => (none, some b))

/-- Projecting the first components of `splitSteps u v` recovers `u`. -/
theorem splitSteps_flatMap_fst (u : List α) (v : List β) :
    (splitSteps u v).flatMap (fun p => optToList p.1) = u := by
  simp only [splitSteps, List.flatMap_append, List.flatMap_map]
  have h1 : u.flatMap (fun a => optToList (some a)) = u := by
    induction u with
    | nil => rfl
    | cons a as ih => simp [optToList]
  have h2 : v.flatMap (fun (_ : β) => optToList (none : Option α)) = [] := by
    induction v with
    | nil => rfl
    | cons b bs ih => simp [optToList]
  simp [h1, h2]

/-- Projecting the second components of `splitSteps u v` recovers `v`. -/
theorem splitSteps_flatMap_snd (u : List α) (v : List β) :
    (splitSteps u v).flatMap (fun p => optToList p.2) = v := by
  simp only [splitSteps, List.flatMap_append, List.flatMap_map]
  have h1 : u.flatMap (fun (_ : α) => optToList (none : Option β)) = [] := by
    induction u with
    | nil => rfl
    | cons a as ih => simp [optToList]
  have h2 : v.flatMap (fun b => optToList (some b)) = v := by
    induction v with
    | nil => rfl
    | cons b bs ih => simp [optToList]
  simp [h1, h2]

/-- Every element of `splitSteps u v` is single-tape (at least one of input or output is ε). -/
theorem splitSteps_pure {u : List α} {v : List β} {p : Option α × Option β}
    (hp : p ∈ splitSteps u v) : p.1 = none ∨ p.2 = none := by
  simp only [splitSteps, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Step-chain state space for normalizing an `FST`: original states `Sum.inl q` plus
intermediate positions `Sum.inr ⟨i, k⟩` along the single-symbol chain of transition `i`. -/
abbrev NormState (T : FST Q α β) : Type :=
  Q ⊕ ((i : Fin T.trans.length) × Fin ((splitSteps (T.trans[i]).inp (T.trans[i]).out).length + 1))

/-- Builds the normalized transition chain for transition index `i` of `T`. -/
def edgeChain (T : FST Q α β) (i : Fin T.trans.length) : List (NormTrans (NormState T) α β) :=
  let e := T.trans[i]
  let steps := splitSteps e.inp e.out
  let enter : NormTrans (NormState T) α β :=
    ⟨Sum.inl e.src, none, none, Sum.inr ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩⟩
  let mid : List (NormTrans (NormState T) α β) :=
    (List.finRange steps.length).map (fun k =>
      let p := steps[k]
      ⟨Sum.inr ⟨i, k.castSucc⟩, p.1, p.2, Sum.inr ⟨i, k.succ⟩⟩)
  let exit : NormTrans (NormState T) α β :=
    ⟨Sum.inr ⟨i, Fin.last steps.length⟩, none, none, Sum.inl e.dst⟩
  enter :: (mid ++ [exit])

/-- Normalizes any generalized `FST` into an equivalent letter-or-epsilon `NormFST` whose edges
each read at most one input symbol and emit at most one output symbol (and never both). -/
def fstToNormFST (T : FST Q α β) : NormFST (NormState T) α β where
  init := T.init.map Sum.inl
  accept := T.accept.map Sum.inl
  trans := (List.finRange T.trans.length).flatMap (edgeChain T)

/-- Membership characterization for `edgeChain T i`. -/
private theorem mem_edgeChain_iff (T : FST Q α β) (i : Fin T.trans.length)
    (e : NormTrans (NormState T) α β) :
    e ∈ edgeChain T i ↔
      e = ⟨Sum.inl (T.trans[i]).src, none, none, Sum.inr ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩⟩ ∨
      (∃ k : Fin (splitSteps (T.trans[i]).inp (T.trans[i]).out).length,
        e = ⟨Sum.inr ⟨i, k.castSucc⟩,
          ((splitSteps (T.trans[i]).inp (T.trans[i]).out)[k]).1,
          ((splitSteps (T.trans[i]).inp (T.trans[i]).out)[k]).2,
          Sum.inr ⟨i, k.succ⟩⟩) ∨
      e = ⟨Sum.inr ⟨i, Fin.last _⟩, none, none, Sum.inl (T.trans[i]).dst⟩ := by
  simp only [edgeChain, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
    true_and, List.not_mem_nil, or_false]
  tauto

/-- Every transition of `fstToNormFST T` satisfies the pure single-tape condition
`e.inp = none ∨ e.out = none`. -/
theorem fstToNormFST_pure (T : FST Q α β) {e : NormTrans (NormState T) α β}
    (he : e ∈ (fstToNormFST T).trans) : e.inp = none ∨ e.out = none := by
  simp only [fstToNormFST, List.mem_flatMap, List.mem_finRange, true_and] at he
  rcases he with ⟨i, hi⟩
  rw [mem_edgeChain_iff] at hi
  rcases hi with rfl | ⟨k, rfl⟩ | rfl
  · exact Or.inl rfl
  · exact splitSteps_pure (List.getElem_mem k.isLt)
  · exact Or.inl rfl

/-- Helper: running along the suffix of `edgeChain T i` from position `k` to the end consumes
the dropped suffix of `splitSteps`. -/
private theorem edgeChain_suffix_run (T : FST Q α β) (i : Fin T.trans.length) :
    let steps := splitSteps (T.trans[i]).inp (T.trans[i]).out
    ∀ (k : ℕ) (hk : k ≤ steps.length),
      (fstToNormFST T).Run (Sum.inr ⟨i, ⟨k, Nat.lt_succ_of_le hk⟩⟩) (Sum.inl (T.trans[i]).dst)
        ((steps.drop k).flatMap (fun p => optToList p.1))
        ((steps.drop k).flatMap (fun p => optToList p.2)) := by
  intro steps k hk
  induction hrem : steps.length - k generalizing k with
  | zero =>
      have hkEq : k = steps.length := by omega
      subst hkEq
      have hdrop : steps.drop steps.length = [] := List.drop_length
      rw [hdrop]
      simp only [List.flatMap_nil]
      have hexit : ⟨Sum.inr ⟨i, Fin.last steps.length⟩, none, none, Sum.inl (T.trans[i]).dst⟩ ∈
          (fstToNormFST T).trans := by
        simp only [fstToNormFST, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨i, (mem_edgeChain_iff T i _).mpr (Or.inr (Or.inr rfl))⟩
      simpa [optToList, Fin.last] using NormFST.Run.step hexit (NormFST.Run.nil _)
  | succ d ih =>
      have hklt : k < steps.length := by omega
      have hmid : ⟨Sum.inr ⟨i, (⟨k, hklt⟩ : Fin steps.length).castSucc⟩,
          (steps[k]).1, (steps[k]).2,
          Sum.inr ⟨i, (⟨k, hklt⟩ : Fin steps.length).succ⟩⟩ ∈ (fstToNormFST T).trans := by
        simp only [fstToNormFST, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨i, (mem_edgeChain_iff T i _).mpr (Or.inr (Or.inl ⟨⟨k, hklt⟩, rfl⟩))⟩
      have hdrop : steps.drop k = steps[k] :: steps.drop (k + 1) :=
        List.drop_eq_getElem_cons hklt
      rw [hdrop, List.flatMap_cons, List.flatMap_cons]
      have hrest := ih (k + 1) (Nat.succ_le_of_lt hklt) (by omega)
      exact NormFST.Run.step hmid hrest

/-- Forward direction of normalization: every single transition of `T` lifts to a run of
`fstToNormFST T` between the corresponding `Sum.inl` states. -/
theorem fstToNormFST_single_run (T : FST Q α β) (i : Fin T.trans.length) :
    (fstToNormFST T).Run (Sum.inl (T.trans[i]).src) (Sum.inl (T.trans[i]).dst)
      (T.trans[i]).inp (T.trans[i]).out := by
  have henter : ⟨Sum.inl (T.trans[i]).src, none, none,
      Sum.inr ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩⟩ ∈ (fstToNormFST T).trans := by
    simp only [fstToNormFST, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨i, (mem_edgeChain_iff T i _).mpr (Or.inl rfl)⟩
  have hsuf := edgeChain_suffix_run T i 0 (Nat.zero_le _)
  simp only [List.drop_zero, splitSteps_flatMap_fst, splitSteps_flatMap_snd] at hsuf
  simpa [optToList] using NormFST.Run.step henter hsuf

/-- Forward direction of normalization on arbitrary runs. -/
theorem fstToNormFST_run_of_run (T : FST Q α β) {q₁ q₂ : Q} {u : List α} {v : List β}
    (h : T.Run q₁ q₂ u v) : (fstToNormFST T).Run (Sum.inl q₁) (Sum.inl q₂) u v := by
  induction h with
  | nil q => exact NormFST.Run.nil (Sum.inl q)
  | step ht _ ih =>
      obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem ht
      have h1 := fstToNormFST_single_run T ⟨i, hi⟩
      change (fstToNormFST T).Run (Sum.inl (T.trans[i]).src) (Sum.inl (T.trans[i]).dst)
        (T.trans[i]).inp (T.trans[i]).out at h1
      rw [hEq] at h1
      exact h1.append ih

/-- Step-counted normalized run predicate used for strong induction in normalization
completeness. -/
private inductive NormRunN (T : NormFST Q α β) : ℕ → Q → Q → List α → List β → Prop where
  | nil (q : Q) : NormRunN T 0 q q [] []
  | step {n : ℕ} {q₁ q₂ q₃ : Q} {a : Option α} {b : Option β} {u : List α} {v : List β}
      (ht : ⟨q₁, a, b, q₂⟩ ∈ T.trans) (hr : NormRunN T n q₂ q₃ u v) :
      NormRunN T (n + 1) q₁ q₃ (optToList a ++ u) (optToList b ++ v)

private theorem normRunN_of_run {T : NormFST Q α β} {q₁ q₂ : Q} {u : List α} {v : List β}
    (h : T.Run q₁ q₂ u v) : ∃ n, NormRunN T n q₁ q₂ u v := by
  induction h with
  | nil q => exact ⟨0, NormRunN.nil q⟩
  | step ht _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, NormRunN.step ht hn⟩

/-- Deterministic forced exit along the intermediate chain `edgeChain T i`: any run of
`fstToNormFST T` starting at `Sum.inr ⟨i, k⟩` and ending at `Sum.inl qf` must follow the
remaining chain steps to `Sum.inl (T.trans[i]).dst` and then continue to `Sum.inl qf` in
strictly fewer steps. -/
private theorem edgeChain_forced_exit (T : FST Q α β) (i : Fin T.trans.length) (qf : Q) :
    let steps := splitSteps (T.trans[i]).inp (T.trans[i]).out
    ∀ (n : ℕ) (k : ℕ) (hk : k ≤ steps.length) (u : List α) (v : List β),
      NormRunN (fstToNormFST T) n (Sum.inr ⟨i, ⟨k, Nat.lt_succ_of_le hk⟩⟩) (Sum.inl qf) u v →
      ∃ (m : ℕ) (u' : List α) (v' : List β),
        m < n ∧
        u = (steps.drop k).flatMap (fun p => optToList p.1) ++ u' ∧
        v = (steps.drop k).flatMap (fun p => optToList p.2) ++ v' ∧
        NormRunN (fstToNormFST T) m (Sum.inl (T.trans[i]).dst) (Sum.inl qf) u' v' := by
  intro steps n
  induction n with
  | zero =>
      intro k hk u v h
      cases h
  | succ n ih =>
      intro k hk u v h
      cases h with
      | step ht hr =>
          simp only [fstToNormFST, List.mem_flatMap, List.mem_finRange, true_and] at ht
          rcases ht with ⟨j, hj⟩
          rw [mem_edgeChain_iff] at hj
          rcases hj with hEq | ⟨r, hEq⟩ | hEq
          · cases hEq
          · cases hEq
            have hdrop : steps.drop r.val = steps[r.val] :: steps.drop (r.val + 1) :=
              List.drop_eq_getElem_cons r.isLt
            obtain ⟨m, u', v', hm, hu', hv', hrest⟩ :=
              ih (r.val + 1) (Nat.succ_le_of_lt r.isLt) _ _ hr
            refine ⟨m, u', v', Nat.lt_trans hm (Nat.lt_succ_self n), ?_, ?_, hrest⟩
            · rw [hu', hdrop, List.flatMap_cons, List.append_assoc]; rfl
            · rw [hv', hdrop, List.flatMap_cons, List.append_assoc]; rfl
          · cases hEq
            refine ⟨n, _, _, Nat.lt_succ_self n, ?_, ?_, hr⟩
            · simp [steps, optToList, List.drop_length]
            · simp [steps, optToList, List.drop_length]

/-- Backward direction of normalization: any run of `fstToNormFST T` between `Sum.inl` states
corresponds to a genuine run of `T`. -/
theorem run_of_fstToNormFST_run (T : FST Q α β) {q₁ q₂ : Q} {u : List α} {v : List β}
    (h : (fstToNormFST T).Run (Sum.inl q₁) (Sum.inl q₂) u v) : T.Run q₁ q₂ u v := by
  obtain ⟨n, hn⟩ := normRunN_of_run h
  have hstrong : ∀ (N : ℕ) (n : ℕ), n ≤ N → ∀ (q₁ : Q) (u : List α) (v : List β),
      NormRunN (fstToNormFST T) n (Sum.inl q₁) (Sum.inl q₂) u v → T.Run q₁ q₂ u v := by
    intro N
    induction N with
    | zero =>
        intro n hn0 q₁ u v hrun
        have hnEq : n = 0 := Nat.eq_zero_of_le_zero hn0
        subst hnEq
        cases hrun
        exact FST.Run.nil q₂
    | succ N ih =>
        intro n hnN q₁ u v hrun
        cases hrun with
        | nil _ => exact FST.Run.nil q₂
        | step ht hr =>
            rename_i n' qmid a b u' v'
            simp only [fstToNormFST, List.mem_flatMap, List.mem_finRange, true_and] at ht
            rcases ht with ⟨i, hi⟩
            rw [mem_edgeChain_iff] at hi
            rcases hi with hEq | ⟨r, hEq⟩ | hEq
            · cases hEq
              obtain ⟨m, u'', v'', hm, hu'', hv'', htail⟩ :=
                edgeChain_forced_exit T i q₂ n' 0 (Nat.zero_le _) u' v' hr
              simp only [List.drop_zero, splitSteps_flatMap_fst, splitSteps_flatMap_snd] at hu'' hv''
              have hrec : T.Run (T.trans[i]).dst q₂ u'' v'' :=
                ih m (by omega) (T.trans[i]).dst u'' v'' htail
              have hmem : T.trans[i] ∈ T.trans := List.getElem_mem i.isLt
              simp only [optToList, List.nil_append]
              rw [hu'', hv'']
              exact FST.Run.step hmem hrec
            · cases hEq
            · cases hEq
  exact hstrong n n (le_refl n) q₁ u v hn

/-- Exact relation preservation of transducer normalization: `(fstToNormFST T).rel = T.rel`. -/
theorem fstToNormFST_rel (T : FST Q α β) : (fstToNormFST T).rel = T.rel := by
  ext ⟨u, v⟩
  simp only [NormFST.rel, FST.rel, Set.mem_ofPred_eq, fstToNormFST, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, _, ⟨qf, hqf, rfl⟩, hrun⟩
    exact ⟨q₀, hq₀, qf, hqf, run_of_fstToNormFST_run T hrun⟩
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    exact ⟨Sum.inl q₀, ⟨q₀, hq₀, rfl⟩, Sum.inl qf, ⟨qf, hqf, rfl⟩,
      fstToNormFST_run_of_run T hrun⟩

/-- A word relation is rational iff it is accepted by a finite-state normalized `NormFST`. -/
theorem isRationalRel_iff_normFST (R : Set (List α × List β)) :
    IsRationalRel R ↔ ∃ (Q : Type) (_ : Fintype Q) (T : NormFST Q α β), T.rel = R := by
  constructor
  · rintro ⟨Q, hFin, T, hrel⟩
    let _ := hFin
    exact ⟨NormState T, inferInstance, fstToNormFST T, by rw [fstToNormFST_rel, hrel]⟩
  · rintro ⟨Q, hFin, T, hrel⟩
    exact ⟨Q, hFin, T.toFST, by rw [NormFST.toFST_rel, hrel]⟩

end Normalization

section RationalExpressions

variable {Q α β : Type}

/-- Componentwise concatenation of two word relations over `List α × List β`. -/
def RelConcat (R₁ R₂ : Set (List α × List β)) : Set (List α × List β) :=
  {p | ∃ u₁ u₂ v₁ v₂, (u₁, v₁) ∈ R₁ ∧ (u₂, v₂) ∈ R₂ ∧ p = (u₁ ++ u₂, v₁ ++ v₂)}

/-- Reflexive-transitive closure (Kleene star) of a word relation under componentwise
concatenation. -/
inductive RelStar (R : Set (List α × List β)) : List α × List β → Prop where
  -- The empty pair `([], [])` always belongs to `RelStar R`.
  | nil : RelStar R ([], [])
  -- Prepending a pair in `R` to a pair in `RelStar R`.
  | cons {u₁ u₂ : List α} {v₁ v₂ : List β} (h₁ : (u₁, v₁) ∈ R) (h₂ : RelStar R (u₂, v₂)) :
      RelStar R (u₁ ++ u₂, v₁ ++ v₂)

/-- `RelStar` viewed as a `Set (List α × List β)`. -/
def relStarSet (R : Set (List α × List β)) : Set (List α × List β) :=
  {p | RelStar R p}

/-- `RelStar` is closed under componentwise concatenation. -/
theorem RelStar.append {R : Set (List α × List β)} {u₁ u₂ : List α} {v₁ v₂ : List β}
    (h₁ : RelStar R (u₁, v₁)) (h₂ : RelStar R (u₂, v₂)) :
    RelStar R (u₁ ++ u₂, v₁ ++ v₂) := by
  generalize hp : (u₁, v₁) = p at h₁
  induction h₁ generalizing u₁ v₁ with
  | nil =>
      cases hp
      simpa using h₂
  | cons ha _ ih =>
      cases hp
      rw [List.append_assoc, List.append_assoc]
      exact RelStar.cons ha (ih rfl)

/-- Rational expressions over the product monoid `List α × List β`. -/
inductive RatExpr (α β : Type) : Type where
  -- Empty relation `∅`.
  | empty : RatExpr α β
  -- Singleton empty-pair relation `{([], [])}`.
  | eps : RatExpr α β
  -- Singleton word-pair relation `{(u, v)}`.
  | atom (u : List α) (v : List β) : RatExpr α β
  -- Union of two rational expressions.
  | union (e₁ e₂ : RatExpr α β) : RatExpr α β
  -- Componentwise concatenation of two rational expressions.
  | concat (e₁ e₂ : RatExpr α β) : RatExpr α β
  -- Kleene star of a rational expression.
  | star (e : RatExpr α β) : RatExpr α β

/-- Word-relation semantics of a rational expression `RatExpr α β`. -/
def RatExpr.rel : RatExpr α β → Set (List α × List β)
  | .empty => ∅
  | .eps => {([], [])}
  | .atom u v => {(u, v)}
  | .union e₁ e₂ => e₁.rel ∪ e₂.rel
  | .concat e₁ e₂ => RelConcat e₁.rel e₂.rel
  | .star e => relStarSet e.rel

/-- Finite-state transducer accepting the empty relation `∅`. -/
def fstEmpty : FST PEmpty α β where
  init := []
  accept := []
  trans := []

/-- `fstEmpty` accepts `∅`. -/
theorem fstEmpty_rel : (fstEmpty : FST PEmpty α β).rel = ∅ := by
  ext ⟨u, v⟩
  simp [fstEmpty, FST.rel]

/-- Finite-state transducer accepting `{([], [])}`. -/
def fstEps : FST Unit α β where
  init := [()]
  accept := [()]
  trans := []

/-- `fstEps` accepts `{([], [])}`. -/
theorem fstEps_rel : (fstEps : FST Unit α β).rel = {([], [])} := by
  ext ⟨u, v⟩
  simp only [FST.rel, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, _, h⟩
    cases h with
    | nil _ => exact ⟨rfl, rfl⟩
    | step ht _ => cases ht
  · rintro ⟨rfl, rfl⟩
    exact ⟨(), by simp [fstEps], (), by simp [fstEps], FST.Run.nil ()⟩

/-- Finite-state transducer accepting the singleton pair `{(u, v)}`. -/
def fstAtom (u : List α) (v : List β) : FST Bool α β where
  init := [false]
  accept := [true]
  trans := [⟨false, u, v, true⟩]

/-- `fstAtom u v` accepts `{(u, v)}`. -/
theorem fstAtom_rel (u : List α) (v : List β) : (fstAtom u v).rel = {(u, v)} := by
  ext ⟨u', v'⟩
  simp only [fstAtom, FST.rel, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    cases h with
    | step ht hr =>
        simp only [List.mem_singleton, Trans.mk.injEq] at ht
        rcases ht with ⟨_, rfl, rfl, rfl⟩
        cases hr with
        | nil _ => simp
        | step ht₂ _ =>
            simp only [List.mem_singleton, Trans.mk.injEq] at ht₂
            exact absurd ht₂.1 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact FST.Run.single (by simp)

/-- Disjoint-union transducer accepting `T₁.rel ∪ T₂.rel`. -/
def fstUnion {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β) : FST (Q₁ ⊕ Q₂) α β where
  init := T₁.init.map Sum.inl ++ T₂.init.map Sum.inr
  accept := T₁.accept.map Sum.inl ++ T₂.accept.map Sum.inr
  trans :=
    T₁.trans.map (fun e => ⟨Sum.inl e.src, e.inp, e.out, Sum.inl e.dst⟩) ++
    T₂.trans.map (fun e => ⟨Sum.inr e.src, e.inp, e.out, Sum.inr e.dst⟩)

private theorem fstUnion_run_inl {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β)
    {q₁ : Q₁} {q : Q₁ ⊕ Q₂} {u : List α} {v : List β}
    (h : (fstUnion T₁ T₂).Run (Sum.inl q₁) q u v) :
    ∃ q₁', q = Sum.inl q₁' ∧ T₁.Run q₁ q₁' u v := by
  generalize hs : (Sum.inl q₁ : Q₁ ⊕ Q₂) = s at h
  induction h generalizing q₁ with
  | nil _ => exact ⟨q₁, hs.symm, FST.Run.nil q₁⟩
  | step ht _ ih =>
      subst hs
      simp only [fstUnion, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨e, he, hEq⟩ | ⟨e, _, hEq⟩
      · cases hEq
        obtain ⟨q₁', rfl, hr⟩ := ih rfl
        exact ⟨q₁', rfl, FST.Run.step he hr⟩
      · cases hEq

private theorem fstUnion_run_inr {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β)
    {q₂ : Q₂} {q : Q₁ ⊕ Q₂} {u : List α} {v : List β}
    (h : (fstUnion T₁ T₂).Run (Sum.inr q₂) q u v) :
    ∃ q₂', q = Sum.inr q₂' ∧ T₂.Run q₂ q₂' u v := by
  generalize hs : (Sum.inr q₂ : Q₁ ⊕ Q₂) = s at h
  induction h generalizing q₂ with
  | nil _ => exact ⟨q₂, hs.symm, FST.Run.nil q₂⟩
  | step ht _ ih =>
      subst hs
      simp only [fstUnion, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨e, _, hEq⟩ | ⟨e, he, hEq⟩
      · cases hEq
      · cases hEq
        obtain ⟨q₂', rfl, hr⟩ := ih rfl
        exact ⟨q₂', rfl, FST.Run.step he hr⟩

private theorem fstUnion_of_run_left {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β)
    {q₁ q₁' : Q₁} {u : List α} {v : List β} (h : T₁.Run q₁ q₁' u v) :
    (fstUnion T₁ T₂).Run (Sum.inl q₁) (Sum.inl q₁') u v := by
  induction h with
  | nil q => exact FST.Run.nil (Sum.inl q)
  | step ht _ ih =>
      exact FST.Run.step (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩)) ih

private theorem fstUnion_of_run_right {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β)
    {q₂ q₂' : Q₂} {u : List α} {v : List β} (h : T₂.Run q₂ q₂' u v) :
    (fstUnion T₁ T₂).Run (Sum.inr q₂) (Sum.inr q₂') u v := by
  induction h with
  | nil q => exact FST.Run.nil (Sum.inr q)
  | step ht _ ih =>
      exact FST.Run.step (List.mem_append_right _ (List.mem_map.mpr ⟨_, ht, rfl⟩)) ih

/-- `fstUnion T₁ T₂` accepts `T₁.rel ∪ T₂.rel`. -/
theorem fstUnion_rel {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β) :
    (fstUnion T₁ T₂).rel = T₁.rel ∪ T₂.rel := by
  ext ⟨u, v⟩
  simp only [FST.rel, Set.mem_union, Set.mem_ofPred_eq, fstUnion, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨q₀, ⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩, qf, hqf, hrun⟩
    · obtain ⟨q₁', rfl, hr⟩ := fstUnion_run_inl T₁ T₂ hrun
      rcases hqf with ⟨q₁'', hq₁'', hEq⟩ | ⟨_, _, hEq⟩
      · cases hEq
        exact Or.inl ⟨q₁, hq₁, q₁', hq₁'', hr⟩
      · cases hEq
    · obtain ⟨q₂', rfl, hr⟩ := fstUnion_run_inr T₁ T₂ hrun
      rcases hqf with ⟨_, _, hEq⟩ | ⟨q₂'', hq₂'', hEq⟩
      · cases hEq
      · cases hEq
        exact Or.inr ⟨q₂, hq₂, q₂', hq₂'', hr⟩
  · rintro (⟨q₁, hq₁, q₁', hq₁', hr⟩ | ⟨q₂, hq₂, q₂', hq₂', hr⟩)
    · exact ⟨Sum.inl q₁, Or.inl ⟨q₁, hq₁, rfl⟩, Sum.inl q₁', Or.inl ⟨q₁', hq₁', rfl⟩,
        fstUnion_of_run_left T₁ T₂ hr⟩
    · exact ⟨Sum.inr q₂, Or.inr ⟨q₂, hq₂, rfl⟩, Sum.inr q₂', Or.inr ⟨q₂', hq₂', rfl⟩,
        fstUnion_of_run_right T₁ T₂ hr⟩

/-- Rational relations are closed under union. -/
theorem isRationalRel_union {R₁ R₂ : Set (List α × List β)}
    (h₁ : IsRationalRel R₁) (h₂ : IsRationalRel R₂) : IsRationalRel (R₁ ∪ R₂) := by
  rcases h₁ with ⟨Q₁, hF₁, T₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, T₂, rfl⟩
  let _ := hF₁
  let _ := hF₂
  exact ⟨Q₁ ⊕ Q₂, inferInstance, fstUnion T₁ T₂, fstUnion_rel T₁ T₂⟩

/-- Sequential concatenation transducer accepting `RelConcat T₁.rel T₂.rel`. -/
def fstConcat {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β) : FST (Q₁ ⊕ Q₂) α β where
  init := T₁.init.map Sum.inl
  accept := T₂.accept.map Sum.inr
  trans :=
    T₁.trans.map (fun e => ⟨Sum.inl e.src, e.inp, e.out, Sum.inl e.dst⟩) ++
    T₂.trans.map (fun e => ⟨Sum.inr e.src, e.inp, e.out, Sum.inr e.dst⟩) ++
    T₁.accept.flatMap (fun q₁ => T₂.init.map (fun q₂ => ⟨Sum.inl q₁, [], [], Sum.inr q₂⟩))

private theorem fstConcat_run_inr {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β)
    {q₂ : Q₂} {q : Q₁ ⊕ Q₂} {u : List α} {v : List β}
    (h : (fstConcat T₁ T₂).Run (Sum.inr q₂) q u v) :
    ∃ q₂', q = Sum.inr q₂' ∧ T₂.Run q₂ q₂' u v := by
  generalize hs : (Sum.inr q₂ : Q₁ ⊕ Q₂) = s at h
  induction h generalizing q₂ with
  | nil _ => exact ⟨q₂, hs.symm, FST.Run.nil q₂⟩
  | step ht _ ih =>
      subst hs
      simp only [fstConcat, List.mem_append, List.mem_map, List.mem_flatMap] at ht
      rcases ht with (⟨e, _, hEq⟩ | ⟨e, he, hEq⟩) | ⟨_, _, _, _, hEq⟩
      · cases hEq
      · cases hEq
        obtain ⟨q₂', rfl, hr⟩ := ih rfl
        exact ⟨q₂', rfl, FST.Run.step he hr⟩
      · cases hEq

private theorem fstConcat_run_cross {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β)
    {q₁ : Q₁} {q₂' : Q₂} {u : List α} {v : List β}
    (h : (fstConcat T₁ T₂).Run (Sum.inl q₁) (Sum.inr q₂') u v) :
    ∃ (qa : Q₁) (qb : Q₂) (u₁ u₂ : List α) (v₁ v₂ : List β),
      qa ∈ T₁.accept ∧ qb ∈ T₂.init ∧
      T₁.Run q₁ qa u₁ v₁ ∧ T₂.Run qb q₂' u₂ v₂ ∧
      u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ := by
  generalize hs : (Sum.inl q₁ : Q₁ ⊕ Q₂) = s at h
  generalize htgt : (Sum.inr q₂' : Q₁ ⊕ Q₂) = tgt at h
  induction h generalizing q₁ with
  | nil _ =>
      rw [← hs] at htgt
      cases htgt
  | step ht hr ih =>
      subst hs
      subst htgt
      simp only [fstConcat, List.mem_append, List.mem_map, List.mem_flatMap] at ht
      rcases ht with (⟨e, he, hEq⟩ | ⟨e, _, hEq⟩) | ⟨qa, hqa, qb, hqb, hEq⟩
      · cases hEq
        obtain ⟨qa, qb, u₁, u₂, v₁, v₂, hqa, hqb, h1, h2, hu, hv⟩ := ih rfl rfl
        refine ⟨qa, qb, e.inp ++ u₁, u₂, e.out ++ v₁, v₂, hqa, hqb, FST.Run.step he h1, h2, ?_, ?_⟩
        · rw [hu, List.append_assoc]
        · rw [hv, List.append_assoc]
      · cases hEq
      · cases hEq
        obtain ⟨q₂'', hEq', h2⟩ := fstConcat_run_inr T₁ T₂ hr
        cases hEq'
        exact ⟨q₁, qb, [], _, [], _, hqa, hqb, FST.Run.nil q₁, h2, rfl, rfl⟩

private theorem fstConcat_of_run_left {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β)
    {q₁ q₁' : Q₁} {u : List α} {v : List β} (h : T₁.Run q₁ q₁' u v) :
    (fstConcat T₁ T₂).Run (Sum.inl q₁) (Sum.inl q₁') u v := by
  induction h with
  | nil q => exact FST.Run.nil (Sum.inl q)
  | step ht _ ih =>
      have hmem : ⟨Sum.inl _, _, _, Sum.inl _⟩ ∈ (fstConcat T₁ T₂).trans :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
      exact FST.Run.step hmem ih

private theorem fstConcat_of_run_right {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β)
    {q₂ q₂' : Q₂} {u : List α} {v : List β} (h : T₂.Run q₂ q₂' u v) :
    (fstConcat T₁ T₂).Run (Sum.inr q₂) (Sum.inr q₂') u v := by
  induction h with
  | nil q => exact FST.Run.nil (Sum.inr q)
  | step ht _ ih =>
      have hmem : ⟨Sum.inr _, _, _, Sum.inr _⟩ ∈ (fstConcat T₁ T₂).trans :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
      exact FST.Run.step hmem ih

/-- `fstConcat T₁ T₂` accepts `RelConcat T₁.rel T₂.rel`. -/
theorem fstConcat_rel {Q₁ Q₂ : Type} (T₁ : FST Q₁ α β) (T₂ : FST Q₂ α β) :
    (fstConcat T₁ T₂).rel = RelConcat T₁.rel T₂.rel := by
  ext ⟨u, v⟩
  simp only [FST.rel, RelConcat, Set.mem_ofPred_eq, fstConcat, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨q₁, hq₁, rfl⟩, _, ⟨q₂', hq₂', rfl⟩, hrun⟩
    obtain ⟨qa, qb, u₁, u₂, v₁, v₂, hqa, hqb, h1, h2, hu, hv⟩ :=
      fstConcat_run_cross T₁ T₂ hrun
    exact ⟨u₁, u₂, v₁, v₂, ⟨q₁, hq₁, qa, hqa, h1⟩, ⟨qb, hqb, q₂', hq₂', h2⟩, hu, hv⟩
  · rintro ⟨u₁, u₂, v₁, v₂, ⟨q₁, hq₁, qa, hqa, h1⟩, ⟨qb, hqb, q₂', hq₂', h2⟩, hu, hv⟩
    subst hu
    subst hv
    refine ⟨Sum.inl q₁, ⟨q₁, hq₁, rfl⟩, Sum.inr q₂', ⟨q₂', hq₂', rfl⟩, ?_⟩
    have hbridge : ⟨Sum.inl qa, ([] : List α), ([] : List β), Sum.inr qb⟩ ∈
        (fstConcat T₁ T₂).trans := by
      simp only [fstConcat, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨qa, hqa, qb, hqb, rfl⟩
    have hmid : (fstConcat T₁ T₂).Run (Sum.inl qa) (Sum.inr q₂') u₂ v₂ := by
      simpa using FST.Run.step hbridge (fstConcat_of_run_right T₁ T₂ h2)
    exact (fstConcat_of_run_left T₁ T₂ h1).append hmid

/-- Rational relations are closed under componentwise concatenation. -/
theorem isRationalRel_concat {R₁ R₂ : Set (List α × List β)}
    (h₁ : IsRationalRel R₁) (h₂ : IsRationalRel R₂) : IsRationalRel (RelConcat R₁ R₂) := by
  rcases h₁ with ⟨Q₁, hF₁, T₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, T₂, rfl⟩
  let _ := hF₁
  let _ := hF₂
  exact ⟨Q₁ ⊕ Q₂, inferInstance, fstConcat T₁ T₂, fstConcat_rel T₁ T₂⟩

/-- Kleene-star transducer accepting `relStarSet T.rel`, using `none` as the fresh
start/accept hub state. -/
def fstStar (T : FST Q α β) : FST (Option Q) α β where
  init := [none]
  accept := [none]
  trans :=
    T.trans.map (fun e => ⟨some e.src, e.inp, e.out, some e.dst⟩) ++
    T.init.map (fun q => ⟨none, [], [], some q⟩) ++
    T.accept.map (fun q => ⟨some q, [], [], none⟩)

private theorem fstStar_of_run (T : FST Q α β) {q₁ q₂ : Q} {u : List α} {v : List β}
    (h : T.Run q₁ q₂ u v) : (fstStar T).Run (some q₁) (some q₂) u v := by
  induction h with
  | nil q => exact FST.Run.nil (some q)
  | step ht _ ih =>
      have hmem : ⟨some _, _, _, some _⟩ ∈ (fstStar T).trans :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
      exact FST.Run.step hmem ih

private theorem fstStar_run_from_some (T : FST Q α β) {q : Q} {u : List α} {v : List β}
    (h : (fstStar T).Run (some q) none u v) :
    ∃ (qa : Q) (u₁ u₂ : List α) (v₁ v₂ : List β),
      qa ∈ T.accept ∧ T.Run q qa u₁ v₁ ∧ RelStar T.rel (u₂, v₂) ∧
      u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ := by
  have hmut : ∀ (s : Option Q) (u : List α) (v : List β), (fstStar T).Run s none u v →
      match s with
      | none => RelStar T.rel (u, v)
      | some q =>
          ∃ (qa : Q) (u₁ u₂ : List α) (v₁ v₂ : List β),
            qa ∈ T.accept ∧ T.Run q qa u₁ v₁ ∧ RelStar T.rel (u₂, v₂) ∧
            u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ := by
    intro s u v hrun
    generalize htgt : (none : Option Q) = tgt at hrun
    induction hrun with
    | nil s =>
        cases htgt
        exact RelStar.nil
    | step ht _ ih =>
        subst htgt
        simp only [fstStar, List.mem_append, List.mem_map] at ht
        rcases ht with (⟨e, he, hEq⟩ | ⟨q₀, hq₀, hEq⟩) | ⟨qa, hqa, hEq⟩
        · cases hEq
          obtain ⟨qa, u₁, u₂, v₁, v₂, hqa, h1, hstar, hu, hv⟩ := ih rfl
          refine ⟨qa, e.inp ++ u₁, u₂, e.out ++ v₁, v₂, hqa, FST.Run.step he h1, hstar, ?_, ?_⟩
          · rw [hu, List.append_assoc]
          · rw [hv, List.append_assoc]
        · cases hEq
          obtain ⟨qa, u₁, u₂, v₁, v₂, hqa, h1, hstar, hu, hv⟩ := ih rfl
          simp only [List.nil_append]
          rw [hu, hv]
          exact RelStar.cons ⟨q₀, hq₀, qa, hqa, h1⟩ hstar
        · cases hEq
          exact ⟨qa, [], _, [], _, hqa, FST.Run.nil qa, ih rfl, rfl, rfl⟩
  exact hmut (some q) u v h

/-- `fstStar T` accepts `relStarSet T.rel`. -/
theorem fstStar_rel (T : FST Q α β) : (fstStar T).rel = relStarSet T.rel := by
  ext ⟨u, v⟩
  simp only [FST.rel, relStarSet, Set.mem_ofPred_eq, fstStar, List.mem_singleton, exists_eq_left]
  constructor
  · intro h
    cases h with
    | nil _ => exact RelStar.nil
    | step ht hr =>
        simp only [List.mem_append, List.mem_map] at ht
        rcases ht with (⟨_, _, hEq⟩ | ⟨q₀, hq₀, hEq⟩) | ⟨_, _, hEq⟩
        · cases hEq
        · cases hEq
          obtain ⟨qa, u₁, u₂, v₁, v₂, hqa, h1, hstar, hu, hv⟩ := fstStar_run_from_some T hr
          simp only [List.nil_append]
          rw [hu, hv]
          exact RelStar.cons ⟨q₀, hq₀, qa, hqa, h1⟩ hstar
        · cases hEq
  · intro h
    generalize hp : (u, v) = p at h
    induction h generalizing u v with
    | nil =>
        cases hp
        exact FST.Run.nil none
    | @cons u₁ u₂ v₁ v₂ h1 _ ih =>
        cases hp
        rcases h1 with ⟨q₀, hq₀, qf, hqf, hrun⟩
        have henter : ⟨none, ([] : List α), ([] : List β), some q₀⟩ ∈ (fstStar T).trans := by
          simp only [fstStar, List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨q₀, hq₀, rfl⟩)
        have hexit : ⟨some qf, ([] : List α), ([] : List β), none⟩ ∈ (fstStar T).trans := by
          simp only [fstStar, List.mem_append, List.mem_map]
          exact Or.inr ⟨qf, hqf, rfl⟩
        have hloop : (fstStar T).Run none none u₁ v₁ := by
          have hstep1 : (fstStar T).Run none (some qf) u₁ v₁ := by
            simpa using FST.Run.step henter (fstStar_of_run T hrun)
          have hstep2 : (fstStar T).Run (some qf) none [] [] := FST.Run.single hexit
          simpa using hstep1.append hstep2
        exact hloop.append (ih u₂ v₂ rfl)

/-- Rational relations are closed under Kleene star. -/
theorem isRationalRel_star {R : Set (List α × List β)} (h : IsRationalRel R) :
    IsRationalRel (relStarSet R) := by
  rcases h with ⟨Q, hF, T, rfl⟩
  let _ := hF
  exact ⟨Option Q, inferInstance, fstStar T, fstStar_rel T⟩

/-- Every rational expression denotes a rational word relation (constructive Thompson
translation). -/
theorem ratExpr_isRationalRel (e : RatExpr α β) : IsRationalRel e.rel := by
  induction e with
  | empty => exact ⟨PEmpty, inferInstance, fstEmpty, fstEmpty_rel⟩
  | eps => exact ⟨Unit, inferInstance, fstEps, fstEps_rel⟩
  | atom u v => exact ⟨Bool, inferInstance, fstAtom u v, fstAtom_rel u v⟩
  | union _ _ ih₁ ih₂ => exact isRationalRel_union ih₁ ih₂
  | concat _ _ ih₁ ih₂ => exact isRationalRel_concat ih₁ ih₂
  | star _ ih => exact isRationalRel_star ih

/-- Big union of a finite list of rational expressions. -/
def ratBigUnion : List (RatExpr α β) → RatExpr α β
  | [] => .empty
  | e :: es => .union e (ratBigUnion es)

/-- Semantics of `ratBigUnion`. -/
theorem ratBigUnion_rel (es : List (RatExpr α β)) (p : List α × List β) :
    p ∈ (ratBigUnion es).rel ↔ ∃ e ∈ es, p ∈ e.rel := by
  induction es with
  | nil => simp [ratBigUnion, RatExpr.rel]
  | cons e es ih =>
      simp only [ratBigUnion, RatExpr.rel, Set.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Runs of `T : FST (Fin n) α β` from `i` to `j` whose strictly internal states all have
index `< k` (McNaughton–Yamada invariant). -/
inductive RunBelow {n : ℕ} (T : FST (Fin n) α β) (k : ℕ) :
    Fin n → Fin n → List α → List β → Prop where
  -- Zero-step empty run (no internal states).
  | nil (i : Fin n) : RunBelow T k i i [] []
  -- One-step edge run (no internal states).
  | single {i j : Fin n} {u : List α} {v : List β}
      (ht : ⟨i, u, v, j⟩ ∈ T.trans) : RunBelow T k i j u v
  -- Concatenating two runs through an internal state `m` with `m.val < k`.
  | trans {i m j : Fin n} {u₁ u₂ : List α} {v₁ v₂ : List β}
      (hm : m.val < k) (h₁ : RunBelow T k i m u₁ v₁) (h₂ : RunBelow T k m j u₂ v₂) :
      RunBelow T k i j (u₁ ++ u₂) (v₁ ++ v₂)

/-- Monotonicity of `RunBelow` in the internal-state bound `k`. -/
theorem RunBelow.mono {n : ℕ} {T : FST (Fin n) α β} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {i j : Fin n} {u : List α} {v : List β} (h : RunBelow T k₁ i j u v) :
    RunBelow T k₂ i j u v := by
  induction h with
  | nil i => exact RunBelow.nil i
  | single ht => exact RunBelow.single ht
  | trans hm _ _ ih₁ ih₂ => exact RunBelow.trans (Nat.lt_of_lt_of_le hm hle) ih₁ ih₂

/-- Every `RunBelow` is an ordinary `FST.Run`. -/
theorem RunBelow.toRun {n : ℕ} {T : FST (Fin n) α β} {k : ℕ} {i j : Fin n}
    {u : List α} {v : List β} (h : RunBelow T k i j u v) : T.Run i j u v := by
  induction h with
  | nil i => exact FST.Run.nil i
  | single ht => exact FST.Run.single ht
  | trans _ _ _ ih₁ ih₂ => exact ih₁.append ih₂

/-- Every `FST.Run` on `Fin n` satisfies `RunBelow T n`. -/
theorem runBelow_n_of_run {n : ℕ} {T : FST (Fin n) α β} {i j : Fin n}
    {u : List α} {v : List β} (h : T.Run i j u v) : RunBelow T n i j u v := by
  induction h with
  | nil q => exact RunBelow.nil q
  | @step _ q₂ _ _ _ _ _ ht _ ih => exact RunBelow.trans q₂.isLt (RunBelow.single ht) ih

/-- McNaughton–Yamada state-elimination rational expression for runs from `i` to `j` with
strictly internal states `< k`. -/
def pathExpr {n : ℕ} (T : FST (Fin n) α β) : ℕ → Fin n → Fin n → RatExpr α β
  | 0, i, j =>
      let base := if i = j then [RatExpr.eps] else []
      let edges := (T.trans.filter (fun e => decide (e.src = i ∧ e.dst = j))).map
        (fun e => RatExpr.atom e.inp e.out)
      ratBigUnion (base ++ edges)
  | k + 1, i, j =>
      if hk : k < n then
        let m : Fin n := ⟨k, hk⟩
        RatExpr.union (pathExpr T k i j)
          (RatExpr.concat (pathExpr T k i m)
            (RatExpr.concat (RatExpr.star (pathExpr T k m m)) (pathExpr T k m j)))
      else
        pathExpr T k i j

/-- Helper: `RelStar` of `RunBelow T k m m` stays within `RunBelow T (k + 1) m m` when
`m.val = k`. -/
private theorem runBelow_of_star_loop {n : ℕ} {T : FST (Fin n) α β} {k : ℕ} {hk : k < n}
    {u : List α} {v : List β}
    (h : RelStar {p | RunBelow T k ⟨k, hk⟩ ⟨k, hk⟩ p.1 p.2} (u, v)) :
    RunBelow T (k + 1) ⟨k, hk⟩ ⟨k, hk⟩ u v := by
  generalize hp : (u, v) = p at h
  induction h generalizing u v with
  | nil =>
      cases hp
      exact RunBelow.nil ⟨k, hk⟩
  | cons h1 _ ih =>
      cases hp
      exact RunBelow.trans (Nat.lt_succ_self k) (h1.mono (Nat.le_succ k)) (ih rfl)

/-- Helper: decomposing a `RunBelow T (k + 1)` run at visits to `m = ⟨k, hk⟩`. -/
private theorem runBelow_succ_decomp {n : ℕ} {T : FST (Fin n) α β} {k : ℕ} (hk : k < n)
    {i j : Fin n} {u : List α} {v : List β} (h : RunBelow T (k + 1) i j u v) :
    RunBelow T k i j u v ∨
      ∃ u₁ u₂ u₃ v₁ v₂ v₃,
        RunBelow T k i ⟨k, hk⟩ u₁ v₁ ∧
        RelStar {p | RunBelow T k ⟨k, hk⟩ ⟨k, hk⟩ p.1 p.2} (u₂, v₂) ∧
        RunBelow T k ⟨k, hk⟩ j u₃ v₃ ∧
        u = u₁ ++ (u₂ ++ u₃) ∧ v = v₁ ++ (v₂ ++ v₃) := by
  let m : Fin n := ⟨k, hk⟩
  induction h with
  | nil q => exact Or.inl (RunBelow.nil q)
  | single ht => exact Or.inl (RunBelow.single ht)
  | trans hm _ _ ih₁ ih₂ =>
      rename_i a b c u₁ u₂ v₁ v₂ h₁ h₂
      by_cases hbm : b.val < k
      · rcases ih₁ with ha₁ | ⟨x₁, x₂, x₃, y₁, y₂, y₃, hx₁, hx₂, hx₃, hux, hvy⟩
        · rcases ih₂ with ha₂ | ⟨z₁, z₂, z₃, w₁, w₂, w₃, hz₁, hz₂, hz₃, huz, hvw⟩
          · exact Or.inl (RunBelow.trans hbm ha₁ ha₂)
          · refine Or.inr ⟨u₁ ++ z₁, z₂, z₃, v₁ ++ w₁, w₂, w₃,
              RunBelow.trans hbm ha₁ hz₁, hz₂, hz₃, ?_, ?_⟩
            · rw [huz, List.append_assoc]
            · rw [hvw, List.append_assoc]
        · rcases ih₂ with ha₂ | ⟨z₁, z₂, z₃, w₁, w₂, w₃, hz₁, hz₂, hz₃, huz, hvw⟩
          · refine Or.inr ⟨x₁, x₂, x₃ ++ u₂, y₁, y₂, y₃ ++ v₂,
              hx₁, hx₂, RunBelow.trans hbm hx₃ ha₂, ?_, ?_⟩
            · rw [hux, List.append_assoc, List.append_assoc]
            · rw [hvy, List.append_assoc, List.append_assoc]
          · have hmid : RunBelow T k m m (x₃ ++ z₁) (y₃ ++ w₁) :=
              RunBelow.trans hbm hx₃ hz₁
            have hloop : RelStar {p | RunBelow T k m m p.1 p.2}
                (x₂ ++ ((x₃ ++ z₁) ++ z₂), y₂ ++ ((y₃ ++ w₁) ++ w₂)) :=
              hx₂.append (RelStar.cons hmid hz₂)
            refine Or.inr ⟨x₁, x₂ ++ ((x₃ ++ z₁) ++ z₂), z₃, y₁, y₂ ++ ((y₃ ++ w₁) ++ w₂), w₃,
              hx₁, hloop, hz₃, ?_, ?_⟩
            · rw [hux, huz]; simp [List.append_assoc]
            · rw [hvy, hvw]; simp [List.append_assoc]
      · have hbEq : b = m := Fin.ext (by simp only [m]; omega)
        subst hbEq
        rcases ih₁ with ha₁ | ⟨x₁, x₂, x₃, y₁, y₂, y₃, hx₁, hx₂, hx₃, hux, hvy⟩
        · rcases ih₂ with ha₂ | ⟨z₁, z₂, z₃, w₁, w₂, w₃, hz₁, hz₂, hz₃, huz, hvw⟩
          · refine Or.inr ⟨u₁, [], u₂, v₁, [], v₂, ha₁, RelStar.nil, ha₂, ?_, ?_⟩ <;> simp
          · refine Or.inr ⟨u₁, z₁ ++ z₂, z₃, v₁, w₁ ++ w₂, w₃, ha₁, RelStar.cons hz₁ hz₂, hz₃,
              ?_, ?_⟩
            · rw [huz, List.append_assoc]
            · rw [hvw, List.append_assoc]
        · rcases ih₂ with ha₂ | ⟨z₁, z₂, z₃, w₁, w₂, w₃, hz₁, hz₂, hz₃, huz, hvw⟩
          · have hloop : RelStar {p | RunBelow T k m m p.1 p.2} (x₂ ++ x₃, y₂ ++ y₃) :=
              hx₂.append (by simpa using RelStar.cons hx₃ RelStar.nil)
            refine Or.inr ⟨x₁, x₂ ++ x₃, u₂, y₁, y₂ ++ y₃, v₂, hx₁, hloop, ha₂, ?_, ?_⟩
            · rw [hux]; simp [List.append_assoc]
            · rw [hvy]; simp [List.append_assoc]
          · have hloop : RelStar {p | RunBelow T k m m p.1 p.2}
                (x₂ ++ (x₃ ++ (z₁ ++ z₂)), y₂ ++ (y₃ ++ (w₁ ++ w₂))) :=
              hx₂.append (RelStar.cons hx₃ (RelStar.cons hz₁ hz₂))
            refine Or.inr ⟨x₁, x₂ ++ (x₃ ++ (z₁ ++ z₂)), z₃,
              y₁, y₂ ++ (y₃ ++ (w₁ ++ w₂)), w₃, hx₁, hloop, hz₃, ?_, ?_⟩
            · rw [hux, huz]; simp [List.append_assoc]
            · rw [hvy, hvw]; simp [List.append_assoc]

/-- Exact characterization of `pathExpr T k i j`: it accepts `(u, v)` iff `RunBelow T k i j u v`. -/
theorem pathExpr_rel_iff {n : ℕ} (T : FST (Fin n) α β) (k : ℕ) (i j : Fin n)
    (u : List α) (v : List β) :
    (u, v) ∈ (pathExpr T k i j).rel ↔ RunBelow T k i j u v := by
  induction k generalizing i j u v with
  | zero =>
      simp only [pathExpr, ratBigUnion_rel, List.mem_append, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨e, he | ⟨tr, ⟨htr, rfl, rfl⟩, rfl⟩, hmem⟩
        · split_ifs at he with hij
          · subst hij
            simp only [List.mem_singleton] at he
            subst he
            simp only [RatExpr.rel, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact RunBelow.nil i
          · cases he
        · simp only [RatExpr.rel, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact RunBelow.single htr
      · intro h
        cases h with
        | nil q =>
            refine ⟨RatExpr.eps, Or.inl (by simp), by simp [RatExpr.rel]⟩
        | single ht =>
            exact ⟨RatExpr.atom u v, Or.inr ⟨⟨i, u, v, j⟩, ⟨ht, rfl, rfl⟩, rfl⟩,
              by simp [RatExpr.rel]⟩
        | trans hm _ _ => cases hm
  | succ k ih =>
      by_cases hk : k < n
      · simp only [pathExpr, hk, ↓reduceDIte, RatExpr.rel, Set.mem_union, RelConcat, relStarSet,
          Set.mem_ofPred_eq, Prod.mk.injEq]
        constructor
        · rintro (hdirect | ⟨u₁, u₂₃, v₁, v₂₃, h1, ⟨u₂, u₃, v₂, v₃, h2, h3, rfl, rfl⟩, rfl, rfl⟩)
          · exact ((ih i j u v).mp hdirect).mono (Nat.le_succ k)
          · have hr1 : RunBelow T k i ⟨k, hk⟩ u₁ v₁ := (ih i ⟨k, hk⟩ u₁ v₁).mp h1
            have hr3 : RunBelow T k ⟨k, hk⟩ j u₃ v₃ := (ih ⟨k, hk⟩ j u₃ v₃).mp h3
            have hstar : RelStar {p | RunBelow T k ⟨k, hk⟩ ⟨k, hk⟩ p.1 p.2} (u₂, v₂) := by
              have hEq : (pathExpr T k ⟨k, hk⟩ ⟨k, hk⟩).rel =
                  {p | RunBelow T k ⟨k, hk⟩ ⟨k, hk⟩ p.1 p.2} := by
                ext ⟨a, b⟩
                exact ih ⟨k, hk⟩ ⟨k, hk⟩ a b
              rwa [← hEq]
            have hr2 := runBelow_of_star_loop (hk := hk) hstar
            exact RunBelow.trans (Nat.lt_succ_self k)
              (hr1.mono (Nat.le_succ k))
              (RunBelow.trans (Nat.lt_succ_self k) hr2 (hr3.mono (Nat.le_succ k)))
        · intro h
          rcases runBelow_succ_decomp hk h with hdirect | ⟨u₁, u₂, u₃, v₁, v₂, v₃, h1, h2, h3, hu, hv⟩
          · exact Or.inl ((ih i j u v).mpr hdirect)
          · refine Or.inr ⟨u₁, u₂ ++ u₃, v₁, v₂ ++ v₃, (ih i ⟨k, hk⟩ u₁ v₁).mpr h1, ?_, hu, hv⟩
            have hEq : (pathExpr T k ⟨k, hk⟩ ⟨k, hk⟩).rel =
                {p | RunBelow T k ⟨k, hk⟩ ⟨k, hk⟩ p.1 p.2} := by
              ext ⟨a, b⟩
              exact ih ⟨k, hk⟩ ⟨k, hk⟩ a b
            exact ⟨u₂, u₃, v₂, v₃, by rwa [hEq], (ih ⟨k, hk⟩ j u₃ v₃).mpr h3, rfl, rfl⟩
      · simp only [pathExpr, hk, ↓reduceDIte]
        rw [ih i j u v]
        constructor
        · exact RunBelow.mono (Nat.le_succ k)
        · intro h
          induction h with
          | nil q => exact RunBelow.nil q
          | single ht => exact RunBelow.single ht
          | trans hm _ _ ih₁ ih₂ =>
              rename_i a b c _ _ _ _ _ _
              exact RunBelow.trans (by have := b.isLt; omega) ih₁ ih₂

/-- Reindexes an `FST` along a bijection `e : Q ≃ Q'`, preserving its accepted relation. -/
def FST.reindex {Q' : Type} (e : Q ≃ Q') (T : FST Q α β) : FST Q' α β where
  init := T.init.map e
  accept := T.accept.map e
  trans := T.trans.map (fun tr => ⟨e tr.src, tr.inp, tr.out, e tr.dst⟩)

private theorem FST.reindex_run_iff {Q' : Type} (e : Q ≃ Q') (T : FST Q α β)
    (q₁ q₂ : Q) (u : List α) (v : List β) :
    (T.reindex e).Run (e q₁) (e q₂) u v ↔ T.Run q₁ q₂ u v := by
  constructor
  · intro h
    generalize h1 : e q₁ = s₁ at h
    generalize h2 : e q₂ = s₂ at h
    induction h generalizing q₁ q₂ with
    | nil _ =>
        have hEq : q₁ = q₂ := e.injective (h1.trans h2.symm)
        subst hEq
        exact FST.Run.nil q₁
    | step ht _ ih =>
        subst h1 h2
        simp only [FST.reindex, List.mem_map] at ht
        rcases ht with ⟨⟨src, inp, out, dst⟩, htr, hEq⟩
        rcases Trans.mk.inj hEq with ⟨hsrcEq, rfl, rfl, rfl⟩
        have hsrc : src = q₁ := e.injective hsrcEq
        subst hsrc
        exact FST.Run.step htr (ih dst q₂ rfl rfl)
  · intro h
    induction h with
    | nil q => exact FST.Run.nil (e q)
    | step ht _ ih =>
        exact FST.Run.step (List.mem_map.mpr ⟨_, ht, rfl⟩) ih

/-- Reindexing an `FST` preserves its accepted relation. -/
theorem FST.reindex_rel {Q' : Type} (e : Q ≃ Q') (T : FST Q α β) :
    (T.reindex e).rel = T.rel := by
  ext ⟨u, v⟩
  simp only [FST.rel, FST.reindex, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, _, ⟨qf, hqf, rfl⟩, hrun⟩
    exact ⟨q₀, hq₀, qf, hqf, (T.reindex_run_iff e q₀ qf u v).mp hrun⟩
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, e qf, ⟨qf, hqf, rfl⟩, (T.reindex_run_iff e q₀ qf u v).mpr hrun⟩

/-- Converts an `FST (Fin n) α β` into an equivalent rational expression via
McNaughton–Yamada state elimination. -/
def fstFinToRatExpr {n : ℕ} (T : FST (Fin n) α β) : RatExpr α β :=
  ratBigUnion (T.init.flatMap (fun q₀ => T.accept.map (fun qf => pathExpr T n q₀ qf)))

/-- `fstFinToRatExpr T` denotes the exact relation accepted by `T`. -/
theorem fstFinToRatExpr_rel {n : ℕ} (T : FST (Fin n) α β) :
    (fstFinToRatExpr T).rel = T.rel := by
  ext ⟨u, v⟩
  simp only [fstFinToRatExpr, ratBigUnion_rel, List.mem_flatMap, List.mem_map, FST.rel,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, qf, hqf, rfl⟩, hmem⟩
    exact ⟨q₀, hq₀, qf, hqf, ((pathExpr_rel_iff T n q₀ qf u v).mp hmem).toRun⟩
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    exact ⟨pathExpr T n q₀ qf, ⟨q₀, hq₀, qf, hqf, rfl⟩,
      (pathExpr_rel_iff T n q₀ qf u v).mpr (runBelow_n_of_run hrun)⟩

/-- **Elgot–Mezei Kleene Equivalence (`em65_fst_iff_rational_expr`):**
A word relation `R ⊆ List α × List β` is accepted by a finite-state transducer iff it is
denoted by a rational expression over the product monoid `List α × List β`. -/
theorem em65_fst_iff_rational_expr (R : Set (List α × List β)) :
    IsRationalRel R ↔ ∃ e : RatExpr α β, e.rel = R := by
  constructor
  · rintro ⟨Q, hF, T, rfl⟩
    let _ := hF
    let _ := Classical.decEq Q
    let e := Fintype.equivFin Q
    refine ⟨fstFinToRatExpr (T.reindex e), ?_⟩
    rw [fstFinToRatExpr_rel, FST.reindex_rel]
  · rintro ⟨e, rfl⟩
    exact ratExpr_isRationalRel e

end RationalExpressions

section StructuralClosures

variable {Q α β : Type}

/-- Converse (inverse) of a word relation: `(v, u) ∈ relInv R ↔ (u, v) ∈ R`. -/
def relInv (R : Set (List α × List β)) : Set (List β × List α) :=
  {p | (p.2, p.1) ∈ R}

/-- Inverts a finite-state transducer by swapping input and output labels on every transition. -/
def fstInverse (T : FST Q α β) : FST Q β α where
  init := T.init
  accept := T.accept
  trans := T.trans.map (fun e => ⟨e.src, e.out, e.inp, e.dst⟩)

/-- Multi-step runs of `fstInverse T` correspond bijectively to runs of `T` with swapped tapes. -/
theorem fstInverse_run_iff (T : FST Q α β) (q₁ q₂ : Q) (u : List α) (v : List β) :
    (fstInverse T).Run q₁ q₂ v u ↔ T.Run q₁ q₂ u v := by
  constructor
  · intro h
    induction h with
    | nil q => exact FST.Run.nil q
    | step ht _ ih =>
        simp only [fstInverse, List.mem_map] at ht
        rcases ht with ⟨e, he, hEq⟩
        cases hEq
        exact FST.Run.step he ih
  · intro h
    induction h with
    | nil q => exact FST.Run.nil q
    | step ht _ ih =>
        exact FST.Run.step (List.mem_map.mpr ⟨_, ht, rfl⟩) ih

/-- `(fstInverse T).rel = relInv T.rel`. -/
theorem fstInverse_rel (T : FST Q α β) : (fstInverse T).rel = relInv T.rel := by
  ext ⟨v, u⟩
  simp only [FST.rel, relInv, Set.mem_ofPred_eq, fstInverse]
  refine exists_congr fun q₀ => and_congr_right fun _ =>
    exists_congr fun qf => and_congr_right fun _ => ?_
  exact fstInverse_run_iff T q₀ qf u v

/-- Rational relations are closed under inversion. -/
theorem isRationalRel_inverse {R : Set (List α × List β)} (h : IsRationalRel R) :
    IsRationalRel (relInv R) := by
  rcases h with ⟨Q, hF, T, rfl⟩
  exact ⟨Q, hF, fstInverse T, fstInverse_rel T⟩

/-- Inversion preserves and reflects rationality. -/
theorem isRationalRel_inverse_iff (R : Set (List α × List β)) :
    IsRationalRel (relInv R) ↔ IsRationalRel R := by
  refine ⟨fun h => ?_, isRationalRel_inverse⟩
  have hEq : relInv (relInv R) = R := by ext ⟨u, v⟩; rfl
  rw [← hEq]
  exact isRationalRel_inverse h

/-- Componentwise reversal of a word relation. -/
def relRev (R : Set (List α × List β)) : Set (List α × List β) :=
  {p | (p.1.reverse, p.2.reverse) ∈ R}

/-- Reverses a finite-state transducer: swaps initial and accepting states, reverses every
transition direction, and reverses each edge's input and output blocks. -/
def fstReverse (T : FST Q α β) : FST Q α β where
  init := T.accept
  accept := T.init
  trans := T.trans.map (fun e => ⟨e.dst, e.inp.reverse, e.out.reverse, e.src⟩)

private theorem fstReverse_run_of_run (T : FST Q α β) {q₁ q₂ : Q} {u : List α} {v : List β}
    (h : T.Run q₁ q₂ u v) : (fstReverse T).Run q₂ q₁ u.reverse v.reverse := by
  induction h with
  | nil q => exact FST.Run.nil q
  | step ht _ ih =>
      rw [List.reverse_append, List.reverse_append]
      exact ih.append (FST.Run.single (List.mem_map.mpr ⟨_, ht, rfl⟩))

private theorem run_of_fstReverse_run (T : FST Q α β) {q₁ q₂ : Q} {u : List α} {v : List β}
    (h : (fstReverse T).Run q₁ q₂ u v) : T.Run q₂ q₁ u.reverse v.reverse := by
  induction h with
  | nil q => exact FST.Run.nil q
  | step ht _ ih =>
      simp only [fstReverse, List.mem_map] at ht
      rcases ht with ⟨e, he, hEq⟩
      cases hEq
      rw [List.reverse_append, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
      exact ih.append (FST.Run.single he)

/-- `(fstReverse T).rel = relRev T.rel`. -/
theorem fstReverse_rel (T : FST Q α β) : (fstReverse T).rel = relRev T.rel := by
  ext ⟨u, v⟩
  simp only [FST.rel, relRev, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hqf, q₀, hq₀, hrun⟩
    exact ⟨q₀, hq₀, qf, hqf, run_of_fstReverse_run T hrun⟩
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    refine ⟨qf, hqf, q₀, hq₀, ?_⟩
    simpa [List.reverse_reverse] using fstReverse_run_of_run T hrun

/-- Rational relations are closed under reversal. -/
theorem isRationalRel_reverse {R : Set (List α × List β)} (h : IsRationalRel R) :
    IsRationalRel (relRev R) := by
  rcases h with ⟨Q, hF, T, rfl⟩
  exact ⟨Q, hF, fstReverse T, fstReverse_rel T⟩

/-- Reversal preserves and reflects rationality. -/
theorem isRationalRel_reverse_iff (R : Set (List α × List β)) :
    IsRationalRel (relRev R) ↔ IsRationalRel R := by
  refine ⟨fun h => ?_, isRationalRel_reverse⟩
  have hEq : relRev (relRev R) = R := by
    ext ⟨u, v⟩
    simp [relRev]
  rw [← hEq]
  exact isRationalRel_reverse h

/-- Domain projection of a word relation `R ⊆ List α × List β`. -/
def relDomain (R : Set (List α × List β)) : Language α :=
  {u | ∃ v, (u, v) ∈ R}

/-- Range projection of a word relation `R ⊆ List α × List β`. -/
def relRange (R : Set (List α × List β)) : Language β :=
  {v | ∃ u, (u, v) ∈ R}

/-- Relational image `R(L) = {v | ∃ u ∈ L, (u, v) ∈ R}`. -/
def relImage (R : Set (List α × List β)) (L : Language α) : Language β :=
  {v | ∃ u ∈ L, (u, v) ∈ R}

/-- Relational preimage `R⁻¹(L) = {u | ∃ v ∈ L, (u, v) ∈ R}`. -/
def relPreimage (R : Set (List α × List β)) (L : Language β) : Language α :=
  {u | ∃ v ∈ L, (u, v) ∈ R}

/-- Projects a normalized transducer `T` onto its input tape as a Mathlib `εNFA`. -/
def normFSTDomainεNFA (T : NormFST Q α β) : εNFA α Q where
  step q a := {q' | ∃ b : Option β, ⟨q, a, b, q'⟩ ∈ T.trans}
  start := {q | q ∈ T.init}
  accept := {q | q ∈ T.accept}

private theorem normFSTDomainεNFA_isPath_iff (T : NormFST Q α β) (q₁ q₂ : Q) (u : List α) :
    (∃ x' : List (Option α), x'.reduceOption = u ∧ (normFSTDomainεNFA T).IsPath q₁ q₂ x') ↔
      ∃ v : List β, T.Run q₁ q₂ u v := by
  constructor
  · rintro ⟨x', rfl, hp⟩
    induction hp with
    | nil s => exact ⟨[], NormFST.Run.nil s⟩
    | cons t s qf a xs hstep _ ih =>
        rcases hstep with ⟨b, hb⟩
        rcases ih with ⟨v, hrun⟩
        refine ⟨optToList b ++ v, ?_⟩
        cases a with
        | none => simpa [optToList] using NormFST.Run.step hb hrun
        | some x => simpa [optToList] using NormFST.Run.step hb hrun
  · rintro ⟨v, hrun⟩
    induction hrun with
    | nil q => exact ⟨[], rfl, εNFA.IsPath.nil q⟩
    | @step q₁ q₂ q₃ a b u' v' ht _ ih =>
        rcases ih with ⟨x', hx', hp⟩
        refine ⟨a :: x', ?_, εNFA.IsPath.cons q₂ q₁ q₃ a x' ⟨b, ht⟩ hp⟩
        cases a with
        | none => simpa [optToList] using hx'
        | some x => simp [optToList, hx']

/-- `normFSTDomainεNFA T` accepts the exact domain language `relDomain T.rel`. -/
theorem normFSTDomainεNFA_accepts (T : NormFST Q α β) :
    (normFSTDomainεNFA T).accepts = relDomain T.rel := by
  ext u
  rw [εNFA.mem_accepts_iff_exists_path]
  simp only [relDomain, NormFST.rel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, qf, x', hq₀, hqf, hx', hp⟩
    obtain ⟨v, hrun⟩ := (normFSTDomainεNFA_isPath_iff T q₀ qf u).mp ⟨x', hx', hp⟩
    exact ⟨v, q₀, hq₀, qf, hqf, hrun⟩
  · rintro ⟨v, q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨x', hx', hp⟩ := (normFSTDomainεNFA_isPath_iff T q₀ qf u).mpr ⟨v, hrun⟩
    exact ⟨q₀, qf, x', hq₀, hqf, hx', hp⟩

/-- **Domain Projection Regularity (`fstDomain_isRegular`):**
The domain of every rational word relation is a regular language. -/
theorem fstDomain_isRegular {R : Set (List α × List β)} (h : IsRationalRel R) :
    (relDomain R).IsRegular := by
  rw [isRationalRel_iff_normFST] at h
  rcases h with ⟨Q, hF, T, rfl⟩
  let _ := hF
  refine ⟨Set Q, inferInstance, (normFSTDomainεNFA T).toNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct, εNFA.toNFA_correct, normFSTDomainεNFA_accepts]

/-- **Range Projection Regularity (`fstRange_isRegular`):**
The range of every rational word relation is a regular language. -/
theorem fstRange_isRegular {R : Set (List α × List β)} (h : IsRationalRel R) :
    (relRange R).IsRegular := by
  have hEq : relRange R = relDomain (relInv R) := by
    ext v
    simp [relRange, relDomain, relInv]
  rw [hEq]
  exact fstDomain_isRegular (isRationalRel_inverse h)

/-- Product `εNFA` computing the image `T.rel(M.accepts)` of a DFA-recognized regular language
under a normalized transducer `T`. -/
def fstImageεNFA {S : Type} (T : NormFST Q α β) (M : DFA α S) : εNFA β (Q × S) where
  step qs b :=
    {qs' | ∃ a : Option α, ⟨qs.1, a, b, qs'.1⟩ ∈ T.trans ∧
      qs'.2 = match a with | none => qs.2 | some x => M.step qs.2 x}
  start := {qs | qs.1 ∈ T.init ∧ qs.2 = M.start}
  accept := {qs | qs.1 ∈ T.accept ∧ qs.2 ∈ M.accept}

private theorem fstImageεNFA_isPath_iff {S : Type} (T : NormFST Q α β) (M : DFA α S)
    (q₁ q₂ : Q) (s₁ s₂ : S) (v : List β) :
    (∃ y' : List (Option β), y'.reduceOption = v ∧
        (fstImageεNFA T M).IsPath (q₁, s₁) (q₂, s₂) y') ↔
      ∃ u : List α, T.Run q₁ q₂ u v ∧ M.evalFrom s₁ u = s₂ := by
  constructor
  · rintro ⟨y', rfl, hp⟩
    generalize h1 : (q₁, s₁) = p₁ at hp
    generalize h2 : (q₂, s₂) = p₂ at hp
    induction hp generalizing q₁ s₁ with
    | nil _ =>
        have hEq : (q₁, s₁) = (q₂, s₂) := h1.trans h2.symm
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨[], NormFST.Run.nil q₁, rfl⟩
    | cons t s qf b ys hstep _ ih =>
        subst h1 h2
        rcases t with ⟨qt, st⟩
        rcases hstep with ⟨a, htr, hst⟩
        rcases ih qt st rfl rfl with ⟨u, hrun, heval⟩
        refine ⟨optToList a ++ u, ?_, ?_⟩
        · cases b with
          | none => simpa [optToList] using NormFST.Run.step htr hrun
          | some y => simpa [optToList] using NormFST.Run.step htr hrun
        · cases a with
          | none =>
              dsimp only at hst
              simp only [optToList, List.nil_append]
              rw [← heval, hst]
          | some x =>
              dsimp only at hst
              simp only [optToList, List.cons_append, List.nil_append, DFA.evalFrom_cons]
              rw [← heval, hst]
  · rintro ⟨u, hrun, heval⟩
    induction hrun generalizing s₁ with
    | nil q =>
        simp only [DFA.evalFrom_nil] at heval
        subst heval
        exact ⟨[], rfl, εNFA.IsPath.nil (q, s₁)⟩
    | @step q₁ q₂ q₃ a b u' v' ht _ ih =>
        let smid : S := match a with | none => s₁ | some x => M.step s₁ x
        have heval' : M.evalFrom smid u' = s₂ := by
          cases a with
          | none => simpa [smid, optToList] using heval
          | some x => simpa [smid, optToList, DFA.evalFrom_cons] using heval
        rcases ih smid heval' with ⟨y', hy', hp⟩
        refine ⟨b :: y', ?_, εNFA.IsPath.cons (q₂, smid) (q₁, s₁) (q₃, s₂) b y'
          ⟨a, ht, by cases a <;> rfl⟩ hp⟩
        cases b with
        | none => simpa [optToList] using hy'
        | some y => simp [optToList, hy']

/-- `fstImageεNFA T M` accepts the exact image `relImage T.rel M.accepts`. -/
theorem fstImageεNFA_accepts {S : Type} (T : NormFST Q α β) (M : DFA α S) :
    (fstImageεNFA T M).accepts = relImage T.rel M.accepts := by
  ext v
  rw [εNFA.mem_accepts_iff_exists_path]
  simp only [relImage, NormFST.rel, Set.mem_ofPred_eq, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨⟨q₀, s₀⟩, ⟨qf, sf⟩, y', ⟨hq₀, rfl⟩, ⟨hqf, hsf⟩, hy', hp⟩
    obtain ⟨u, hrun, heval⟩ := (fstImageεNFA_isPath_iff T M q₀ qf M.start sf v).mp ⟨y', hy', hp⟩
    exact ⟨u, by rwa [heval], q₀, hq₀, qf, hqf, hrun⟩
  · rintro ⟨u, hu, q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨y', hy', hp⟩ :=
      (fstImageεNFA_isPath_iff T M q₀ qf M.start (M.evalFrom M.start u) v).mpr ⟨u, hrun, rfl⟩
    exact ⟨(q₀, M.start), (qf, M.evalFrom M.start u), y', ⟨hq₀, rfl⟩, ⟨hqf, hu⟩, hy', hp⟩

/-- **Elgot–Mezei Regular Image Preservation (`em65_rational_image_reg`):**
If `R` is a rational word relation and `L` is a regular language, then the relational image
`R(L)` is a regular language. -/
theorem em65_rational_image_reg {R : Set (List α × List β)} {L : Language α}
    (hR : IsRationalRel R) (hL : L.IsRegular) : (relImage R L).IsRegular := by
  rw [isRationalRel_iff_normFST] at hR
  rcases hR with ⟨Q, hFQ, T, rfl⟩
  rcases hL with ⟨S, hFS, M, rfl⟩
  let _ := hFQ
  let _ := hFS
  refine ⟨Set (Q × S), inferInstance, (fstImageεNFA T M).toNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct, εNFA.toNFA_correct, fstImageεNFA_accepts]

/-- **Elgot–Mezei Regular Preimage Preservation (`em65_rational_preimage_reg`):**
If `R` is a rational word relation and `L` is a regular language, then the relational preimage
`R⁻¹(L)` is a regular language. -/
theorem em65_rational_preimage_reg {R : Set (List α × List β)} {L : Language β}
    (hR : IsRationalRel R) (hL : L.IsRegular) : (relPreimage R L).IsRegular := by
  have hEq : relPreimage R L = relImage (relInv R) L := by
    ext u
    simp [relPreimage, relImage, relInv]
  rw [hEq]
  exact em65_rational_image_reg (isRationalRel_inverse hR) hL

/-- Identity relation on `List α`. -/
def idRel (α : Type) : Set (List α × List α) :=
  {p | p.1 = p.2}

/-- One-state homomorphism transducer realizing `u ↦ u.flatMap h` over a finite input
alphabet `[Fintype α]`. -/
noncomputable def fstHom [Fintype α] (h : α → List β) : FST Unit α β where
  init := [()]
  accept := [()]
  trans := (Finset.univ : Finset α).toList.map (fun a => ⟨(), [a], h a, ()⟩)

/-- `fstHom h` accepts the exact graph `{(u, u.flatMap h) | u : List α}`. -/
theorem fstHom_rel [Fintype α] (h : α → List β) :
    (fstHom h).rel = {p | p.2 = p.1.flatMap h} := by
  have hrun_out : ∀ q₁ q₂ u v, (fstHom h).Run q₁ q₂ u v → v = u.flatMap h := by
    intro q₁ q₂ u v hrun
    induction hrun with
    | nil _ => rfl
    | step ht _ ih =>
        simp only [fstHom, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ht
        rcases ht with ⟨a, hEq⟩
        cases hEq
        simp [ih]
  ext ⟨u, v⟩
  simp only [FST.rel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, _, qf, _, hrun⟩
    exact hrun_out q₀ qf u v hrun
  · intro hv
    subst hv
    refine ⟨(), by simp [fstHom], (), by simp [fstHom], ?_⟩
    induction u with
    | nil => exact FST.Run.nil ()
    | cons a u ih =>
        have hmem : ⟨(), [a], h a, ()⟩ ∈ (fstHom h).trans := by
          simp [fstHom]
        exact FST.Run.step hmem ih

/-- Every word homomorphism graph over a finite alphabet is a rational relation. -/
theorem isRationalRel_hom [Fintype α] (h : α → List β) :
    IsRationalRel {p : List α × List β | p.2 = p.1.flatMap h} :=
  ⟨Unit, inferInstance, fstHom h, fstHom_rel h⟩

/-- Inverse-homomorphism transducer realizing `{(u.flatMap h, u) | u : List α}`. -/
noncomputable def fstInvHom [Fintype α] (h : α → List β) : FST Unit β α :=
  fstInverse (fstHom h)

/-- `fstInvHom h` accepts the exact inverse homomorphism relation. -/
theorem fstInvHom_rel [Fintype α] (h : α → List β) :
    (fstInvHom h).rel = {p | p.1 = p.2.flatMap h} := by
  rw [fstInvHom, fstInverse_rel, fstHom_rel]
  rfl

/-- Every inverse word homomorphism over a finite alphabet is a rational relation. -/
theorem isRationalRel_invHom [Fintype α] (h : α → List β) :
    IsRationalRel {p : List β × List α | p.1 = p.2.flatMap h} :=
  ⟨Unit, inferInstance, fstInvHom h, fstInvHom_rel h⟩

/-- Identity transducer over a finite alphabet `[Fintype α]`. -/
noncomputable def fstId (α : Type) [Fintype α] : FST Unit α α :=
  fstHom (fun a => [a])

/-- `fstId α` accepts the exact diagonal relation `idRel α`. -/
theorem fstId_rel (α : Type) [Fintype α] : (fstId α).rel = idRel α := by
  rw [fstId, fstHom_rel]
  ext ⟨u, v⟩
  simp only [idRel, Set.mem_ofPred_eq]
  have hf : u.flatMap (fun a => [a]) = u := by
    induction u with
    | nil => rfl
    | cons a u ih => simp [ih]
  rw [hf, eq_comm]

/-- The identity relation on a finite alphabet is rational. -/
theorem isRationalRel_id (α : Type) [Fintype α] : IsRationalRel (idRel α) :=
  ⟨Unit, inferInstance, fstId α, fstId_rel α⟩

/-- Identity-filter transducer restricted to a DFA-recognized regular language `M.accepts`. -/
noncomputable def fstRegId {S : Type} [Fintype α] [Fintype S] (M : DFA α S) : FST S α α :=
  letI := Classical.decPred (· ∈ M.accept)
  { init := [M.start]
    accept := (Finset.univ.filter (· ∈ M.accept)).toList
    trans := ((Finset.univ : Finset S) ×ˢ (Finset.univ : Finset α)).toList.map
      (fun p => ⟨p.1, [p.2], [p.2], M.step p.1 p.2⟩) }

/-- `fstRegId M` accepts `{(u, u) | u ∈ M.accepts}`. -/
theorem fstRegId_rel {S : Type} [Fintype α] [Fintype S] (M : DFA α S) :
    (fstRegId M).rel = {p | p.1 = p.2 ∧ p.1 ∈ M.accepts} := by
  have hrun_iff : ∀ (s s' : S) (u v : List α),
      (fstRegId M).Run s s' u v ↔ u = v ∧ M.evalFrom s u = s' := by
    intro s s' u v
    constructor
    · intro h
      induction h with
      | nil q => exact ⟨rfl, rfl⟩
      | step ht _ ih =>
          simp only [fstRegId, List.mem_map, Finset.mem_toList, Finset.mem_product,
            Finset.mem_univ, and_self, true_and] at ht
          rcases ht with ⟨⟨s₁, a⟩, hEq⟩
          cases hEq
          rcases ih with ⟨rfl, he⟩
          exact ⟨rfl, by simpa [DFA.evalFrom_cons] using he⟩
    · rintro ⟨rfl, he⟩
      induction u generalizing s with
      | nil =>
          simp only [DFA.evalFrom_nil] at he
          subst he
          exact FST.Run.nil s
      | cons a u ih =>
          simp only [DFA.evalFrom_cons] at he
          have hmem : ⟨s, [a], [a], M.step s a⟩ ∈ (fstRegId M).trans := by
            simp only [fstRegId, List.mem_map, Finset.mem_toList, Finset.mem_product,
              Finset.mem_univ, and_self, true_and]
            exact ⟨(s, a), rfl⟩
          exact FST.Run.step hmem (ih (M.step s a) he)
  ext ⟨u, v⟩
  simp only [FST.rel, Set.mem_ofPred_eq, fstRegId, List.mem_singleton, exists_eq_left,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    obtain ⟨rfl, rfl⟩ := (hrun_iff M.start qf u v).mp hrun
    exact ⟨rfl, hqf⟩
  · rintro ⟨rfl, hacc⟩
    exact ⟨M.evalFrom M.start u, hacc, (hrun_iff M.start (M.evalFrom M.start u) u u).mpr ⟨rfl, rfl⟩⟩

/-- The diagonal identity relation restricted to any regular language is rational. -/
theorem isRationalRel_regId [Fintype α] {L : Language α} (hL : L.IsRegular) :
    IsRationalRel {p : List α × List α | p.1 = p.2 ∧ p.1 ∈ L} := by
  rcases hL with ⟨S, hFS, M, rfl⟩
  let _ := hFS
  exact ⟨S, inferInstance, fstRegId M, fstRegId_rel M⟩

end StructuralClosures

end PNP.EM65FiniteTransducerCore
