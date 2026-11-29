/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedS22AndT22Calculi
import PNP.RelativizedBoundedArithmeticSeparations

/-!
# Relativized `T¹₂(α)` vs. `T²₂(α)` Separation via Colored `PLS` & Five-Level Strict Hierarchy

Completes the Krajíček–Skelley–Thapen (*JSL* 72(2):649–672, 2007) bounded-arithmetic and `TFNP`
suite (`PNP.ColoredPLSAndT22Core` → `PNP.T22WitnessingCPLS` → `PNP.RelativizedS22AndT22Calculi` →
`PNP.RelativizedT12VsT22Separation`) by proving the unconditional black-box local-search separation
`CPLS^O ⊄ PLS^O`, deducing `T¹₂(α) ⊬ CPLS(α)` alongside `T²₂(α) ⊢ CPLS(α)`, and uniting with
`PNP.RelativizedBoundedArithmeticSeparations` into a five-level strict relativized
bounded-arithmetic hierarchy.

## Contents

1. **Section 1 — Partial-Forest Adversary (`CplsAdvState`):**
   - A partial `CPLS(α, N)` oracle is a finite forest fragment: committed step pointers
     `f(i, x) = z`, pinned node colors, committed bottom colors, and two "forbidden" lists
     recording every color and node already inspected by a color query.
   - `traceMaps` follows committed pointers from a node to the unique color it is forced to carry
     (if any); `reachMaps` tests whether a node already reaches a pinned node or the bottom level.
   - `cplsAdvStep` answers one oracle query (tag `0` = step `f`, tag `1` = color bit `G`,
     tag `2` = bottom color `u`), always sending fresh pointers to unused nodes and fresh bottom
     colors to colors never answered negatively.
   - `CplsSafe` is the invariant: colors propagate consistently along pointers, and no node
     strictly above a threshold level reaches a colored node or the bottom, so the root `(0, 0)`
     stays uncolored.
   - `pruneState` discards everything except the entries needed to justify a given query log,
     keeping the state polynomially small across exponentially long local-search runs.
2. **Section 2 — Black-Box Separations (`FP^O ⊊ PLS^O ⊊ CPLS^O`) & `T¹₂(α) ⊬ CPLS(α)`:**
   - `pls_cannot_reduce_cpls_blackbox`: for every relativized `PLS` instance there are an oracle,
     an input, and a local optimum whose projected output is not a `CPLS` solution.
   - `t12_cannot_prove_relativized_cpls`: `T¹₂(α)` does not prove `relCplsForm`.
   - `fp_cannot_reduce_pls_blackbox`: `RelIter(α, N)` is solved by a relativized `PLS` instance
     yet refuted for every relativized `PV₁(α)` polynomial-time oracle function.
   - `relativized_tfnp_fp_pls_cpls_strict_chain`: packages `FP^O ⊊ PLS^O ⊊ CPLS^O`.
3. **Section 3 — Five-Level Chain & Unrelativized Collapse Bridge:**
   - `t12Alpha_strictly_below_t22Alpha`: `T¹₂(α) ⊊ T²₂(α)` via `relCplsForm`.
   - `t12_eq_t22_sigma1b_implies_cpls_in_pls`: if `∀Σ₁ᵇ(T²₂) ⊆ ∀Σ₁ᵇ(T¹₂)`, every `CPLS`
     instance collapses to a pure `PLS` instance (`OraclePLSInstance 0`).
   - `five_level_relativized_ba_strict_chain`:
     `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊊ T²₂(α)` with `T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`.

## Scope Notes

- The separating principle `CPLS(α)` is provable in `T²₂(α)` (`Σ₂ᵇ(α)-IND`). Whether it is
  provable in `S²₂(α)` is *not* decided here: `S²₂(α)` is shown to lie between `T¹₂(α)` and
  `T²₂(α)`, and to prove the logarithmic-depth variant `LogCPLS(α)`, but neither of the two
  inclusions `T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)` is individually shown to be strict.

## Credits & References

- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) for reference `TFNP` conventions.
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
- P. Pudlák, *Consistency and games — in search of new combinatorial principles*, Logic Colloquium
  (2004); S. R. Buss and A. S. Johnson, *Propositional proofs and reductions between NP search
  problems*, Ann. Pure Appl. Logic 163(9), 1163–1182 (2012).
- S. R. Buss, *Axiomatizations and conservation results for fragments of bounded arithmetic*,
  Contemporary Mathematics 106, 57–84 (1990).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedT12VsT22Separation

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedT12PLSWitnessing
open PNP.RelativizedS22AndT22Calculi

/-! ## Section 1: Partial-Forest Adversary (`CplsAdvState`) -/

/-! ### Section 1A: Association Maps -/

/-- First-match lookup of a grid key `(i, x)` in an association list. -/
def assocGet2 : List ((Nat × Nat) × Nat) → Nat → Nat → Option Nat
  | [], _, _ => none
  | ((i₀, x₀), v) :: rest, i, x =>
      if i₀ = i ∧ x₀ = x then some v else assocGet2 rest i x

/-- First-match lookup of a key `x` in an association list. -/
def assocGet1 : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (x₀, v) :: rest, x =>
      if x₀ = x then some v else assocGet1 rest x

private theorem assocGet2_cons (m : List ((Nat × Nat) × Nat)) (i₀ x₀ v i x : Nat) :
    assocGet2 (((i₀, x₀), v) :: m) i x = if i₀ = i ∧ x₀ = x then some v else assocGet2 m i x :=
  rfl

private theorem assocGet1_cons (m : List (Nat × Nat)) (x₀ v x : Nat) :
    assocGet1 ((x₀, v) :: m) x = if x₀ = x then some v else assocGet1 m x :=
  rfl

private theorem assocGet2_cons_self (m : List ((Nat × Nat) × Nat)) (i x v : Nat) :
    assocGet2 (((i, x), v) :: m) i x = some v := by
  rw [assocGet2_cons, ite_eq_left ⟨rfl, rfl⟩]

private theorem assocGet1_cons_self (m : List (Nat × Nat)) (x v : Nat) :
    assocGet1 ((x, v) :: m) x = some v := by
  rw [assocGet1_cons, ite_eq_left rfl]

private theorem assocGet2_mem :
    ∀ {m : List ((Nat × Nat) × Nat)} {i x v : Nat},
      assocGet2 m i x = some v → ((i, x), v) ∈ m
  | [], _, _, _, h => by cases h
  | ((i₀, x₀), v₀) :: rest, i, x, v, h => by
      rw [assocGet2_cons] at h
      split_ifs at h with heq
      · obtain ⟨rfl, rfl⟩ := heq
        injection h with hv
        subst hv
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (assocGet2_mem h)

private theorem assocGet2_eq_none_of_not_mem :
    ∀ (m : List ((Nat × Nat) × Nat)) (i x : Nat),
      (∀ e ∈ m, e.1 ≠ (i, x)) → assocGet2 m i x = none
  | [], _, _, _ => rfl
  | ((i₀, x₀), v₀) :: rest, i, x, h => by
      rw [assocGet2_cons, ite_eq_right]
      · exact assocGet2_eq_none_of_not_mem rest i x (fun e he => h e (List.mem_cons_of_mem _ he))
      · rintro ⟨rfl, rfl⟩
        exact h _ List.mem_cons_self rfl

private theorem assocGet1_eq_none_of_not_mem :
    ∀ (m : List (Nat × Nat)) (x : Nat), (∀ e ∈ m, e.1 ≠ x) → assocGet1 m x = none
  | [], _, _ => rfl
  | (x₀, v₀) :: rest, x, h => by
      rw [assocGet1_cons, ite_eq_right]
      · exact assocGet1_eq_none_of_not_mem rest x (fun e he => h e (List.mem_cons_of_mem _ he))
      · rintro rfl
        exact h _ List.mem_cons_self rfl

/-- Restrict a grid lookup function `f` to an explicit key list, as an association list. -/
def buildMap2 (f : Nat → Nat → Option Nat) : List (Nat × Nat) → List ((Nat × Nat) × Nat)
  | [] => []
  | (i, x) :: rest =>
      match f i x with
      | some v => ((i, x), v) :: buildMap2 f rest
      | none => buildMap2 f rest

/-- Restrict a lookup function `f` to an explicit key list, as an association list. -/
def buildMap1 (f : Nat → Option Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | x :: rest =>
      match f x with
      | some v => (x, v) :: buildMap1 f rest
      | none => buildMap1 f rest

private theorem assocGet2_buildMap2 (f : Nat → Nat → Option Nat) :
    ∀ (ks : List (Nat × Nat)) (i x : Nat),
      assocGet2 (buildMap2 f ks) i x = if (i, x) ∈ ks then f i x else none
  | [], _, _ => rfl
  | (i₀, x₀) :: rest, i, x => by
      have ih := assocGet2_buildMap2 f rest i x
      by_cases hk : i₀ = i ∧ x₀ = x
      · obtain ⟨rfl, rfl⟩ := hk
        rw [ite_eq_left List.mem_cons_self]
        cases hf : f i₀ x₀ with
        | some v => simp only [buildMap2, hf, assocGet2_cons_self]
        | none =>
            simp only [buildMap2, hf]
            rw [ih]
            split_ifs
            · exact hf
            · rfl
      · have hne : (i, x) ≠ (i₀, x₀) := fun h =>
          hk ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        have hmem : (i, x) ∈ (i₀, x₀) :: rest ↔ (i, x) ∈ rest :=
          ⟨fun h => (List.mem_cons.mp h).resolve_left hne, List.mem_cons_of_mem _⟩
        rw [if_congr hmem rfl rfl, ← ih]
        cases hf : f i₀ x₀ with
        | some v => simp only [buildMap2, hf, assocGet2_cons, ite_eq_right hk]
        | none => simp only [buildMap2, hf]

private theorem assocGet1_buildMap1 (f : Nat → Option Nat) :
    ∀ (ks : List Nat) (x : Nat),
      assocGet1 (buildMap1 f ks) x = if x ∈ ks then f x else none
  | [], _ => rfl
  | x₀ :: rest, x => by
      have ih := assocGet1_buildMap1 f rest x
      by_cases hk : x₀ = x
      · subst hk
        rw [ite_eq_left List.mem_cons_self]
        cases hf : f x₀ with
        | some v => simp only [buildMap1, hf, assocGet1_cons_self]
        | none =>
            simp only [buildMap1, hf]
            rw [ih]
            split_ifs
            · exact hf
            · rfl
      · have hmem : x ∈ x₀ :: rest ↔ x ∈ rest :=
          ⟨fun h => (List.mem_cons.mp h).resolve_left (fun e => hk e.symm), List.mem_cons_of_mem _⟩
        rw [if_congr hmem rfl rfl, ← ih]
        cases hf : f x₀ with
        | some v => simp only [buildMap1, hf, assocGet1_cons, ite_eq_right hk]
        | none => simp only [buildMap1, hf]

private theorem length_buildMap2_le (f : Nat → Nat → Option Nat) :
    ∀ ks : List (Nat × Nat), (buildMap2 f ks).length ≤ ks.length
  | [] => le_rfl
  | (i, x) :: rest => by
      have ih := length_buildMap2_le f rest
      cases hf : f i x with
      | some v =>
          simp only [buildMap2, hf, List.length_cons]
          exact Nat.succ_le_succ ih
      | none =>
          simp only [buildMap2, hf, List.length_cons]
          exact Nat.le_succ_of_le ih

private theorem length_buildMap1_le (f : Nat → Option Nat) :
    ∀ ks : List Nat, (buildMap1 f ks).length ≤ ks.length
  | [] => le_rfl
  | x :: rest => by
      have ih := length_buildMap1_le f rest
      cases hf : f x with
      | some v =>
          simp only [buildMap1, hf, List.length_cons]
          exact Nat.succ_le_succ ih
      | none =>
          simp only [buildMap1, hf, List.length_cons]
          exact Nat.le_succ_of_le ih

private theorem mem_buildMap2 (f : Nat → Nat → Option Nat) :
    ∀ (ks : List (Nat × Nat)) {i x v : Nat},
      (i, x) ∈ ks → f i x = some v → ((i, x), v) ∈ buildMap2 f ks
  | [], _, _, _, h, _ => False.elim (List.not_mem_nil h)
  | (i₀, x₀) :: rest, i, x, v, h, hv => by
      rcases List.mem_cons.mp h with heq | hmem
      · injection heq with h1 h2
        subst h1 h2
        simp only [buildMap2, hv]
        exact List.mem_cons_self
      · have ih := mem_buildMap2 f rest hmem hv
        cases hf : f i₀ x₀ with
        | some v₀ =>
            simp only [buildMap2, hf]
            exact List.mem_cons_of_mem _ ih
        | none =>
            simp only [buildMap2, hf]
            exact ih

/-! ### Section 1B: Color Tracing, Reachability, & the Chain Induction Principle -/

/-- Follow committed pointers `steps` from node `(i, x)` and return the color it is forced to
carry: a pinned color in `pos` wins immediately, a pointer hands the question to the child one
level down, and at the bottom level `N` the committed bottom color in `bot` (if any) is returned. -/
def traceMaps (N : Nat) (steps pos : List ((Nat × Nat) × Nat)) (bot : List (Nat × Nat))
    (i x : Nat) : Option Nat :=
  if i < N then
    match assocGet2 pos i x with
    | some y => some y
    | none =>
        match assocGet2 steps i x with
        | some z => traceMaps N steps pos bot (i + 1) z
        | none => none
  else if i = N then assocGet1 bot x
  else none
termination_by N - i

/-- Test whether committed pointers `steps` lead from node `(i, x)` to a pinned node of `pos` or
all the way down to the bottom level `N` (where a color may still be committed later). -/
def reachMaps (N : Nat) (steps pos : List ((Nat × Nat) × Nat)) (i x : Nat) : Bool :=
  if i < N then
    match assocGet2 pos i x with
    | some _ => true
    | none =>
        match assocGet2 steps i x with
        | some z => reachMaps N steps pos (i + 1) z
        | none => false
  else decide (i = N)
termination_by N - i

section Unfold

variable {N : Nat} {steps pos : List ((Nat × Nat) × Nat)} {bot : List (Nat × Nat)} {i x : Nat}

private theorem traceMaps_pin {y : Nat} (hi : i < N) (hp : assocGet2 pos i x = some y) :
    traceMaps N steps pos bot i x = some y := by
  conv_lhs => rw [traceMaps]
  simp only [hi, ↓reduceIte, hp]

private theorem traceMaps_step {z : Nat} (hi : i < N) (hp : assocGet2 pos i x = none)
    (hs : assocGet2 steps i x = some z) :
    traceMaps N steps pos bot i x = traceMaps N steps pos bot (i + 1) z := by
  conv_lhs => rw [traceMaps]
  simp only [hi, ↓reduceIte, hp, hs]

private theorem traceMaps_dead (hi : i < N) (hp : assocGet2 pos i x = none)
    (hs : assocGet2 steps i x = none) :
    traceMaps N steps pos bot i x = none := by
  conv_lhs => rw [traceMaps]
  simp only [hi, ↓reduceIte, hp, hs]

private theorem traceMaps_bot : traceMaps N steps pos bot N x = assocGet1 bot x := by
  conv_lhs => rw [traceMaps]
  simp only [Nat.lt_irrefl, ↓reduceIte]

private theorem traceMaps_gt (hi : N < i) : traceMaps N steps pos bot i x = none := by
  conv_lhs => rw [traceMaps]
  have h1 : ¬ i < N := by omega
  have h2 : ¬ i = N := by omega
  simp only [h1, h2, ↓reduceIte]

private theorem reachMaps_pin {y : Nat} (hi : i < N) (hp : assocGet2 pos i x = some y) :
    reachMaps N steps pos i x = true := by
  conv_lhs => rw [reachMaps]
  simp only [hi, ↓reduceIte, hp]

private theorem reachMaps_step {z : Nat} (hi : i < N) (hp : assocGet2 pos i x = none)
    (hs : assocGet2 steps i x = some z) :
    reachMaps N steps pos i x = reachMaps N steps pos (i + 1) z := by
  conv_lhs => rw [reachMaps]
  simp only [hi, ↓reduceIte, hp, hs]

private theorem reachMaps_dead (hi : i < N) (hp : assocGet2 pos i x = none)
    (hs : assocGet2 steps i x = none) :
    reachMaps N steps pos i x = false := by
  conv_lhs => rw [reachMaps]
  simp only [hi, ↓reduceIte, hp, hs]

private theorem reachMaps_ge (hi : N ≤ i) : reachMaps N steps pos i x = decide (i = N) := by
  conv_lhs => rw [reachMaps]
  have h1 : ¬ i < N := by omega
  simp only [h1, ↓reduceIte]

end Unfold

/-- Induction along committed pointer chains: to prove `C k w` for every node it suffices to treat
nodes at or below the bottom level, pinned nodes, nodes with a pointer (assuming `C` for the
child), and dead ends. -/
private theorem chain_induction {N : Nat} {steps pos : List ((Nat × Nat) × Nat)}
    {C : Nat → Nat → Prop}
    (hge : ∀ k w, N ≤ k → C k w)
    (hpin : ∀ k w y, k < N → assocGet2 pos k w = some y → C k w)
    (hstep : ∀ k w z, k < N → assocGet2 pos k w = none → assocGet2 steps k w = some z →
      C (k + 1) z → C k w)
    (hdead : ∀ k w, k < N → assocGet2 pos k w = none → assocGet2 steps k w = none → C k w) :
    ∀ k w, C k w := by
  have h : ∀ d k w, N - k ≤ d → C k w := by
    intro d
    induction d with
    | zero =>
        intro k w hd
        exact hge k w (by omega)
    | succ d ih =>
        intro k w hd
        by_cases hk : k < N
        · cases hp : assocGet2 pos k w with
          | some y => exact hpin k w y hk hp
          | none =>
              cases hs : assocGet2 steps k w with
              | some z => exact hstep k w z hk hp hs (ih (k + 1) z (by omega))
              | none => exact hdead k w hk hp hs
        · exact hge k w (by omega)
  exact fun k w => h (N - k) k w le_rfl

private theorem trace_some_reach {N : Nat} {steps pos : List ((Nat × Nat) × Nat)}
    {bot : List (Nat × Nat)} :
    ∀ k w y, traceMaps N steps pos bot k w = some y → reachMaps N steps pos k w = true := by
  refine chain_induction (N := N) (steps := steps) (pos := pos)
    (C := fun k w => ∀ y, traceMaps N steps pos bot k w = some y →
      reachMaps N steps pos k w = true) ?_ ?_ ?_ ?_
  · intro k w hk y h
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · rw [reachMaps_ge hk, ← heq]
      exact decide_eq_true rfl
    · rw [traceMaps_gt hlt] at h
      cases h
  · intro k w y hk hp _ _
    exact reachMaps_pin hk hp
  · intro k w z hk hp hs ih y h
    rw [traceMaps_step hk hp hs] at h
    rw [reachMaps_step hk hp hs]
    exact ih y h
  · intro k w hk hp hs y h
    rw [traceMaps_dead hk hp hs] at h
    cases h

/-- Number of committed pointers leaving levels `≥ k`. -/
private def stepsCountGe (steps : List ((Nat × Nat) × Nat)) (k : Nat) : Nat :=
  (steps.filter (fun e => decide (k ≤ e.1.1))).length

private theorem filter_length_le_of_imp {α : Type} (p q : α → Bool)
    (himp : ∀ x, q x = true → p x = true) :
    ∀ xs : List α, (xs.filter q).length ≤ (xs.filter p).length
  | [] => le_rfl
  | y :: ys => by
      have ih := filter_length_le_of_imp p q himp ys
      cases hqy : q y with
      | false =>
          cases hpy : p y with
          | false =>
              simp only [List.filter_cons, hqy, hpy, Bool.false_eq_true, ite_false]
              exact ih
          | true =>
              simp only [List.filter_cons, hqy, hpy, Bool.false_eq_true, ite_false, ite_true,
                List.length_cons]
              exact Nat.le_succ_of_le ih
      | true =>
          simp only [List.filter_cons, hqy, himp y hqy, ite_true, List.length_cons]
          exact Nat.succ_le_succ ih

private theorem filter_length_strict_step {α : Type} (p q : α → Bool)
    (himp : ∀ x, q x = true → p x = true) :
    ∀ (l : List α) {a : α}, a ∈ l → p a = true → q a = false →
      (l.filter q).length + 1 ≤ (l.filter p).length
  | [], _, hm, _, _ => False.elim (List.not_mem_nil hm)
  | x :: xs, a, hm, hpa, hqa => by
      rcases List.mem_cons.mp hm with rfl | hmem
      · have hle := filter_length_le_of_imp p q himp xs
        simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, ite_true, ite_false,
          List.length_cons]
        exact Nat.succ_le_succ hle
      · have ih := filter_length_strict_step p q himp xs hmem hpa hqa
        cases hqx : q x with
        | false =>
            cases hpx : p x with
            | false =>
                simp only [List.filter_cons, hqx, hpx, Bool.false_eq_true, ite_false]
                exact ih
            | true =>
                simp only [List.filter_cons, hqx, hpx, Bool.false_eq_true, ite_false, ite_true,
                  List.length_cons]
                exact Nat.le_succ_of_le ih
        | true =>
            simp only [List.filter_cons, hqx, himp x hqx, ite_true, List.length_cons]
            exact Nat.succ_le_succ ih

private theorem stepsCountGe_step {steps : List ((Nat × Nat) × Nat)} {k w z : Nat}
    (h : assocGet2 steps k w = some z) :
    stepsCountGe steps (k + 1) + 1 ≤ stepsCountGe steps k :=
  filter_length_strict_step
    (fun e : (Nat × Nat) × Nat => decide (k ≤ e.1.1))
    (fun e : (Nat × Nat) × Nat => decide (k + 1 ≤ e.1.1))
    (fun e hq => by
      simp only [decide_eq_true_eq] at hq ⊢
      omega)
    steps (assocGet2_mem h) (by simp) (by simp)

private theorem stepsCountGe_le_length (steps : List ((Nat × Nat) × Nat)) (k : Nat) :
    stepsCountGe steps k ≤ steps.length :=
  List.length_filter_le _ _

/-- Away from a node `z` that no committed pointer targets, tracing and reachability are unchanged
by any modification of the maps that only touches `z`, or that adds pointers at pinned nodes. -/
private theorem maps_agree_away {N : Nat} {steps pos steps' pos' : List ((Nat × Nat) × Nat)}
    {bot bot' : List (Nat × Nat)} (z : Nat)
    (hpos : ∀ k w, w ≠ z → assocGet2 pos' k w = assocGet2 pos k w)
    (hsteps : ∀ k w, w ≠ z → assocGet2 pos k w = none →
      assocGet2 steps' k w = assocGet2 steps k w)
    (hbot : ∀ w, w ≠ z → assocGet1 bot' w = assocGet1 bot w)
    (htgt : ∀ k w, assocGet2 steps k w ≠ some z) :
    ∀ k w, w ≠ z →
      traceMaps N steps' pos' bot' k w = traceMaps N steps pos bot k w ∧
      reachMaps N steps' pos' k w = reachMaps N steps pos k w := by
  refine chain_induction (N := N) (steps := steps) (pos := pos)
    (C := fun k w => w ≠ z →
      traceMaps N steps' pos' bot' k w = traceMaps N steps pos bot k w ∧
      reachMaps N steps' pos' k w = reachMaps N steps pos k w) ?_ ?_ ?_ ?_
  · intro k w hk hw
    refine ⟨?_, by rw [reachMaps_ge hk, reachMaps_ge hk]⟩
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · rw [← heq, traceMaps_bot, traceMaps_bot, hbot w hw]
    · rw [traceMaps_gt hlt, traceMaps_gt hlt]
  · intro k w y hk hp hw
    have hp' : assocGet2 pos' k w = some y := by
      rw [hpos k w hw]
      exact hp
    exact ⟨by rw [traceMaps_pin hk hp', traceMaps_pin hk hp],
      by rw [reachMaps_pin hk hp', reachMaps_pin hk hp]⟩
  · intro k w z' hk hp hs ih hw
    have hp' : assocGet2 pos' k w = none := by
      rw [hpos k w hw]
      exact hp
    have hs' : assocGet2 steps' k w = some z' := by
      rw [hsteps k w hw hp]
      exact hs
    have hz' : z' ≠ z := fun h => htgt k w (h ▸ hs)
    rw [traceMaps_step hk hp' hs', traceMaps_step hk hp hs, reachMaps_step hk hp' hs',
      reachMaps_step hk hp hs]
    exact ih hz'
  · intro k w hk hp hs hw
    have hp' : assocGet2 pos' k w = none := by
      rw [hpos k w hw]
      exact hp
    have hs' : assocGet2 steps' k w = none := by
      rw [hsteps k w hw hp]
      exact hs
    exact ⟨by rw [traceMaps_dead hk hp' hs', traceMaps_dead hk hp hs],
      by rw [reachMaps_dead hk hp' hs', reachMaps_dead hk hp hs]⟩

/-- Adding a pointer `(i, x) ↦ z` at an unpinned pointer-free node towards a node `z` carrying no
entries leaves every traced color unchanged; reachability changes only when the new pointer lands
on the bottom level, and then only for nodes within a short pointer path above `(i, x)`. -/
private theorem uncol_step_trace {N : Nat} {steps pos : List ((Nat × Nat) × Nat)}
    {bot : List (Nat × Nat)} {i x z : Nat} (hi : i < N)
    (hst : assocGet2 steps i x = none)
    (hzst : ∀ k, assocGet2 steps k z = none) (hzpos : ∀ k, assocGet2 pos k z = none)
    (hzbot : assocGet1 bot z = none) :
    ∀ k w,
      traceMaps N (((i, x), z) :: steps) pos bot k w = traceMaps N steps pos bot k w ∧
      (reachMaps N (((i, x), z) :: steps) pos k w = reachMaps N steps pos k w ∨
        (i + 1 = N ∧ k ≤ i ∧ i - k ≤ stepsCountGe steps k)) := by
  have hs1 : assocGet2 (((i, x), z) :: steps) (i + 1) z = none := by
    rw [assocGet2_cons, ite_eq_right (fun h => by omega)]
    exact hzst (i + 1)
  have hT0 : traceMaps N (((i, x), z) :: steps) pos bot (i + 1) z = none := by
    rcases Nat.lt_or_ge (i + 1) N with h | h
    · exact traceMaps_dead h (hzpos _) hs1
    · have hN : i + 1 = N := by omega
      rw [hN, traceMaps_bot]
      exact hzbot
  refine chain_induction (N := N) (steps := steps) (pos := pos)
    (C := fun k w =>
      traceMaps N (((i, x), z) :: steps) pos bot k w = traceMaps N steps pos bot k w ∧
      (reachMaps N (((i, x), z) :: steps) pos k w = reachMaps N steps pos k w ∨
        (i + 1 = N ∧ k ≤ i ∧ i - k ≤ stepsCountGe steps k))) ?_ ?_ ?_ ?_
  · intro k w hk
    refine ⟨?_, Or.inl (by rw [reachMaps_ge hk, reachMaps_ge hk])⟩
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · rw [← heq, traceMaps_bot, traceMaps_bot]
    · rw [traceMaps_gt hlt, traceMaps_gt hlt]
  · intro k w y hk hp
    exact ⟨by rw [traceMaps_pin hk hp, traceMaps_pin hk hp],
      Or.inl (by rw [reachMaps_pin hk hp, reachMaps_pin hk hp])⟩
  · intro k w z' hk hp hs ih
    have hne : ¬ (i = k ∧ x = w) := fun h => by
      rw [← h.1, ← h.2, hst] at hs
      cases hs
    have hs' : assocGet2 (((i, x), z) :: steps) k w = some z' := by
      rw [assocGet2_cons, ite_eq_right hne]
      exact hs
    refine ⟨?_, ?_⟩
    · rw [traceMaps_step hk hp hs', traceMaps_step hk hp hs]
      exact ih.1
    · rw [reachMaps_step hk hp hs', reachMaps_step hk hp hs]
      rcases ih.2 with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · have hcnt := stepsCountGe_step hs
        exact Or.inr ⟨h1, by omega, by omega⟩
  · intro k w hk hp hs
    by_cases hkw : i = k ∧ x = w
    · obtain ⟨rfl, rfl⟩ := hkw
      have hs' : assocGet2 (((i, x), z) :: steps) i x = some z := assocGet2_cons_self _ _ _ _
      refine ⟨by rw [traceMaps_step hk hp hs', hT0, traceMaps_dead hk hp hs], ?_⟩
      rw [reachMaps_step hk hp hs', reachMaps_dead hk hp hs]
      rcases Nat.lt_or_ge (i + 1) N with h | h
      · exact Or.inl (reachMaps_dead h (hzpos _) hs1)
      · exact Or.inr ⟨by omega, le_rfl, by omega⟩
    · have hs' : assocGet2 (((i, x), z) :: steps) k w = none := by
        rw [assocGet2_cons, ite_eq_right hkw]
        exact hs
      exact ⟨by rw [traceMaps_dead hk hp hs', traceMaps_dead hk hp hs],
        Or.inl (by rw [reachMaps_dead hk hp hs', reachMaps_dead hk hp hs])⟩

/-- Committing a bottom color `y` at a previously uncolored bottom node `x` either leaves a traced
color unchanged or turns a previously untraced node into one carrying exactly `y`. -/
private theorem bot_ext_trace {N : Nat} {steps pos : List ((Nat × Nat) × Nat)}
    {bot : List (Nat × Nat)} {x y : Nat} (hb : assocGet1 bot x = none) :
    ∀ k w,
      traceMaps N steps pos ((x, y) :: bot) k w = traceMaps N steps pos bot k w ∨
      (traceMaps N steps pos bot k w = none ∧
        traceMaps N steps pos ((x, y) :: bot) k w = some y) := by
  refine chain_induction (N := N) (steps := steps) (pos := pos)
    (C := fun k w =>
      traceMaps N steps pos ((x, y) :: bot) k w = traceMaps N steps pos bot k w ∨
      (traceMaps N steps pos bot k w = none ∧
        traceMaps N steps pos ((x, y) :: bot) k w = some y)) ?_ ?_ ?_ ?_
  · intro k w hk
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · rw [← heq, traceMaps_bot, traceMaps_bot, assocGet1_cons]
      by_cases hxw : x = w
      · rw [ite_eq_left hxw, ← hxw]
        exact Or.inr ⟨hb, rfl⟩
      · rw [ite_eq_right hxw]
        exact Or.inl rfl
    · rw [traceMaps_gt hlt, traceMaps_gt hlt]
      exact Or.inl rfl
  · intro k w y' hk hp
    rw [traceMaps_pin hk hp, traceMaps_pin hk hp]
    exact Or.inl rfl
  · intro k w z' hk hp hs ih
    rw [traceMaps_step hk hp hs, traceMaps_step hk hp hs]
    exact ih
  · intro k w hk hp hs
    rw [traceMaps_dead hk hp hs, traceMaps_dead hk hp hs]
    exact Or.inl rfl


/-! ### Section 1C: Adversary State, Safety Invariant, & Query Logs -/

/-- Partial `CPLS(α, N)` oracle maintained by the adversary:
- `steps`: committed pointers `((i, x), z)`, meaning `f(i, x) = z`,
- `posCols`: pinned colors `((i, x), y)`, meaning node `(i, x)` carries color `y`,
- `botCols`: committed bottom colors `(x, y)`, meaning `u(x) = y`,
- `forbidCols`: colors that appeared in some answered color query,
- `forbidNodes`: nodes that appeared in some answered color query. -/
structure CplsAdvState where
  -- Committed step pointers `((i, x), z)`.
  steps : List ((Nat × Nat) × Nat)
  -- Pinned node colors `((i, x), y)`.
  posCols : List ((Nat × Nat) × Nat)
  -- Committed bottom colors `(x, y)`.
  botCols : List (Nat × Nat)
  -- Colors excluded from future fresh bottom-color choices.
  forbidCols : List Nat
  -- Nodes excluded from future fresh pointer targets.
  forbidNodes : List Nat

/-- The empty adversary state before any query. -/
def cplsEmptyState : CplsAdvState :=
  ⟨[], [], [], [], []⟩

/-- Total number of entries stored in a state. -/
def stSize (st : CplsAdvState) : Nat :=
  st.steps.length + st.posCols.length + st.botCols.length + st.forbidCols.length +
    st.forbidNodes.length

/-- Every node mentioned anywhere in a state; fresh pointer targets avoid this list. -/
def usedNodes (st : CplsAdvState) : List Nat :=
  st.forbidNodes ++ st.steps.map (fun e => e.1.2) ++ st.steps.map Prod.snd ++
    st.posCols.map (fun e => e.1.2) ++ st.botCols.map Prod.fst

private theorem usedNodes_length_le (st : CplsAdvState) :
    (usedNodes st).length ≤ 2 * stSize st := by
  simp only [usedNodes, stSize, List.length_append, List.length_map]
  omega

private theorem fresh_node_facts {st : CplsAdvState} {z : Nat} (hz : z ∉ usedNodes st) :
    z ∉ st.forbidNodes ∧ (∀ k, assocGet2 st.steps k z = none) ∧
    (∀ k w, assocGet2 st.steps k w ≠ some z) ∧
    (∀ k, assocGet2 st.posCols k z = none) ∧ assocGet1 st.botCols z = none := by
  simp only [usedNodes, List.mem_append, not_or] at hz
  obtain ⟨⟨⟨⟨hfn, hst1⟩, hst2⟩, hpos1⟩, hbot1⟩ := hz
  refine ⟨hfn, ?_, ?_, ?_, ?_⟩
  · intro k
    refine assocGet2_eq_none_of_not_mem _ _ _ (fun e he heq => hst1 ?_)
    exact List.mem_map.mpr ⟨e, he, by rw [heq]⟩
  · intro k w hsome
    exact hst2 (List.mem_map.mpr ⟨_, assocGet2_mem hsome, rfl⟩)
  · intro k
    refine assocGet2_eq_none_of_not_mem _ _ _ (fun e he heq => hpos1 ?_)
    exact List.mem_map.mpr ⟨e, he, by rw [heq]⟩
  · refine assocGet1_eq_none_of_not_mem _ _ (fun e he heq => hbot1 ?_)
    exact List.mem_map.mpr ⟨e, he, heq⟩

/-- Safety invariant of the adversary relative to a level threshold `L₀`: entries stay in range,
pinned colors agree with the colors traced through their pointers, and no node strictly above
level `L₀` reaches a pinned node or the bottom level. In particular the root `(0, 0)` carries no
color. -/
structure CplsSafe (N L₀ : Nat) (st : CplsAdvState) : Prop where
  -- The threshold is positive, so the root level `0` lies strictly above it.
  l0Pos : 1 ≤ L₀
  -- The threshold does not exceed the bottom level.
  l0LeN : L₀ ≤ N
  -- Pointers leave levels `< N` and target nodes `≤ N`.
  stepsBounds : ∀ i x z, assocGet2 st.steps i x = some z → i < N ∧ z ≤ N
  -- Pinned colors are `≤ N`.
  posBounds : ∀ i x y, assocGet2 st.posCols i x = some y → y ≤ N
  -- Bottom colors are `≤ N`.
  botBounds : ∀ x y, assocGet1 st.botCols x = some y → y ≤ N
  -- A pinned node with a pointer hands exactly its pinned color to its child.
  colorConsistent : ∀ i x y z, assocGet2 st.posCols i x = some y →
    assocGet2 st.steps i x = some z →
    traceMaps N st.steps st.posCols st.botCols (i + 1) z = some y
  -- Only nodes at levels `≥ L₀` reach a pinned node or the bottom level.
  levelSafe : ∀ i x, reachMaps N st.steps st.posCols i x = true → L₀ ≤ i

private theorem cplsSafe_empty {N L₀ : Nat} (h1 : 1 ≤ L₀) (hN : L₀ ≤ N) :
    CplsSafe N L₀ cplsEmptyState where
  l0Pos := h1
  l0LeN := hN
  stepsBounds := fun _ _ _ h => by cases h
  posBounds := fun _ _ _ h => by cases h
  botBounds := fun _ _ h => by cases h
  colorConsistent := fun _ _ _ _ h => by cases h
  levelSafe := fun i x hr => by
    by_cases hi : i < N
    · have hd : reachMaps N cplsEmptyState.steps cplsEmptyState.posCols i x = false :=
        reachMaps_dead hi rfl rfl
      rw [hd] at hr
      cases hr
    · omega

private theorem trace_step_eq {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st)
    {i x z : Nat} (hst : assocGet2 st.steps i x = some z) :
    traceMaps N st.steps st.posCols st.botCols i x =
      traceMaps N st.steps st.posCols st.botCols (i + 1) z := by
  have hi := (hs.stepsBounds i x z hst).1
  cases hp : assocGet2 st.posCols i x with
  | some y => rw [traceMaps_pin hi hp, hs.colorConsistent i x y z hp hst]
  | none => exact traceMaps_step hi hp hst

private theorem trace_le_N {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st) :
    ∀ k w y, traceMaps N st.steps st.posCols st.botCols k w = some y → y ≤ N := by
  refine chain_induction (N := N) (steps := st.steps) (pos := st.posCols)
    (C := fun k w => ∀ y, traceMaps N st.steps st.posCols st.botCols k w = some y → y ≤ N)
    ?_ ?_ ?_ ?_
  · intro k w hk y h
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · rw [← heq, traceMaps_bot] at h
      exact hs.botBounds w y h
    · rw [traceMaps_gt hlt] at h
      cases h
  · intro k w y' hk hp y h
    rw [traceMaps_pin hk hp] at h
    injection h with h
    subst h
    exact hs.posBounds k w _ hp
  · intro k w z hk hp hst ih y h
    rw [traceMaps_step hk hp hst] at h
    exact ih y h
  · intro k w hk hp hst y h
    rw [traceMaps_dead hk hp hst] at h
    cases h

private theorem trace_root_none {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st) :
    traceMaps N st.steps st.posCols st.botCols 0 0 = none := by
  cases h : traceMaps N st.steps st.posCols st.botCols 0 0 with
  | none => rfl
  | some y =>
      have hl := hs.levelSafe 0 0 (trace_some_reach 0 0 y h)
      have hp := hs.l0Pos
      omega

private theorem trace_fresh_none {N : Nat} {st : CplsAdvState} {z : Nat}
    (hzst : ∀ k, assocGet2 st.steps k z = none) (hzpos : ∀ k, assocGet2 st.posCols k z = none)
    (hzbot : assocGet1 st.botCols z = none) (k : Nat) :
    traceMaps N st.steps st.posCols st.botCols k z = none := by
  rcases Nat.lt_trichotomy k N with h | h | h
  · exact traceMaps_dead h (hzpos k) (hzst k)
  · rw [h, traceMaps_bot]
    exact hzbot
  · exact traceMaps_gt h

/-- Justification of one logged `(query, answer)` pair by a state. Queries are decoded as
`pairNat tag payload` with tag `0` (step `f(i, x)`, payload `pairNat i x`), tag `1` (color bit
`G(i, x, y)`, payload `pairNat i (pairNat x y)`), and tag `2` (bottom color `u(x)`, payload `x`). -/
structure LogEntryOk (N : Nat) (st : CplsAdvState) (q ans : Nat) : Prop where
  -- An in-range step query is answered by a committed pointer.
  stepOk : fstNat q = 0 → fstNat (sndNat q) < N →
    assocGet2 st.steps (fstNat (sndNat q)) (sndNat (sndNat q)) = some ans
  -- An out-of-range step query is answered `0`.
  stepOut : fstNat q = 0 → ¬ fstNat (sndNat q) < N → ans = 0
  -- A color query has its node and color recorded, and its answer matches the traced color.
  colOk : fstNat q = 1 →
    fstNat (sndNat (sndNat q)) ∈ st.forbidNodes ∧
    sndNat (sndNat (sndNat q)) ∈ st.forbidCols ∧
    ans = if traceMaps N st.steps st.posCols st.botCols (fstNat (sndNat q))
      (fstNat (sndNat (sndNat q))) = some (sndNat (sndNat (sndNat q))) then 1 else 0
  -- A bottom-color query is answered by a committed bottom color.
  botOk : fstNat q = 2 → assocGet1 st.botCols (sndNat q) = some ans
  -- Any other query is answered `0`.
  otherOk : fstNat q ≠ 0 → fstNat q ≠ 1 → fstNat q ≠ 2 → ans = 0

/-- Every entry of a `(query, answer)` log is justified by the state. -/
def LogConsistent (N : Nat) (st : CplsAdvState) (log : List (Nat × Nat)) : Prop :=
  ∀ p ∈ log, LogEntryOk N st p.1 p.2

/-- `st'` conservatively extends `st`: committed pointers and bottom colors persist, recorded
nodes and colors persist, and no recorded (node, color) pair changes its traced status. -/
private structure LogExt (N : Nat) (st st' : CplsAdvState) : Prop where
  steps : ∀ i x z, assocGet2 st.steps i x = some z → assocGet2 st'.steps i x = some z
  bot : ∀ x y, assocGet1 st.botCols x = some y → assocGet1 st'.botCols x = some y
  fnodes : ∀ x ∈ st.forbidNodes, x ∈ st'.forbidNodes
  fcols : ∀ y ∈ st.forbidCols, y ∈ st'.forbidCols
  trace : ∀ i x y, x ∈ st.forbidNodes → y ∈ st.forbidCols →
    (traceMaps N st'.steps st'.posCols st'.botCols i x = some y ↔
      traceMaps N st.steps st.posCols st.botCols i x = some y)

private theorem LogExt.entry {N : Nat} {st st' : CplsAdvState} {q ans : Nat}
    (h : LogExt N st st') (he : LogEntryOk N st q ans) : LogEntryOk N st' q ans :=
  ⟨fun h0 hi => h.steps _ _ _ (he.stepOk h0 hi), he.stepOut,
    fun h1 => by
      obtain ⟨hx, hy, ha⟩ := he.colOk h1
      refine ⟨h.fnodes _ hx, h.fcols _ hy, ?_⟩
      have hiff := h.trace (fstNat (sndNat q)) _ _ hx hy
      rw [ha]
      by_cases hc : traceMaps N st.steps st.posCols st.botCols (fstNat (sndNat q))
          (fstNat (sndNat (sndNat q))) = some (sndNat (sndNat (sndNat q)))
      · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mp h'))],
    fun h2 => h.bot _ _ (he.botOk h2), he.otherOk⟩

/-- Outcome of one adversary transition `st ↦ st'`: safety is preserved, the state grows by at
most two entries, and every previously justified log entry stays justified. -/
private structure StepOk (N L₀ : Nat) (st st' : CplsAdvState) : Prop where
  safe : CplsSafe N L₀ st'
  size : stSize st' ≤ stSize st + 2
  ext : LogExt N st st'

private theorem StepOk.refl {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st) :
    StepOk N L₀ st st :=
  ⟨hs, Nat.le_add_right _ _,
    ⟨fun _ _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ _ _ => Iff.rfl⟩⟩

/-! ### Section 1D: The Five State Transitions Preserve Safety -/

/-- Pinned node `(i, x)` one level above the bottom receives a fresh pointer `z`; the pinned color
is committed as the bottom color of `z`. -/
private theorem stepOk_pos_bot {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st)
    {i x y z : Nat} (hi : i < N) (hiN : i + 1 = N) (hzN : z ≤ N)
    (hst : assocGet2 st.steps i x = none) (hpc : assocGet2 st.posCols i x = some y)
    (hz : z ∉ usedNodes st) :
    StepOk N L₀ st
      { st with steps := ((i, x), z) :: st.steps, botCols := (z, y) :: st.botCols } := by
  obtain ⟨hzfn, hzst, hztgt, hzpos, hzbot⟩ := fresh_node_facts hz
  have hxz : x ≠ z := fun h => by
    rw [h, hzpos i] at hpc
    cases hpc
  have hAway := maps_agree_away (N := N) (steps := st.steps) (pos := st.posCols)
    (steps' := ((i, x), z) :: st.steps) (pos' := st.posCols) (bot := st.botCols)
    (bot' := (z, y) :: st.botCols) z
    (fun _ _ _ => rfl)
    (fun k w _ hp => by
      rw [assocGet2_cons, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      rw [hpc] at hp
      cases hp)
    (fun w hw => by rw [assocGet1_cons, ite_eq_right (Ne.symm hw)])
    hztgt
  have hzTr : traceMaps N (((i, x), z) :: st.steps) st.posCols ((z, y) :: st.botCols) N z =
      some y := by
    rw [traceMaps_bot, assocGet1_cons_self]
  have hzReach : ∀ k, k < N → reachMaps N (((i, x), z) :: st.steps) st.posCols k z = false :=
    fun k hk => reachMaps_dead hk (hzpos k) (by
      rw [assocGet2_cons, ite_eq_right (fun h => hxz h.2)]
      exact hzst k)
  have hSB : ∀ k w z', assocGet2 (((i, x), z) :: st.steps) k w = some z' → k < N ∧ z' ≤ N := by
    intro k w z' h
    rw [assocGet2_cons] at h
    split_ifs at h with hkw
    · obtain ⟨rfl, rfl⟩ := hkw
      injection h with h
      subst h
      exact ⟨hi, hzN⟩
    · exact hs.stepsBounds k w z' h
  have hBB : ∀ w y', assocGet1 ((z, y) :: st.botCols) w = some y' → y' ≤ N := by
    intro w y' h
    rw [assocGet1_cons] at h
    split_ifs at h with hw
    · injection h with h
      subst h
      exact hs.posBounds i x _ hpc
    · exact hs.botBounds w y' h
  have hCC : ∀ k w y' z', assocGet2 st.posCols k w = some y' →
      assocGet2 (((i, x), z) :: st.steps) k w = some z' →
      traceMaps N (((i, x), z) :: st.steps) st.posCols ((z, y) :: st.botCols) (k + 1) z' =
        some y' := by
    intro k w y' z' hp h
    rw [assocGet2_cons] at h
    split_ifs at h with hkw
    · obtain ⟨rfl, rfl⟩ := hkw
      injection h with h
      subst h
      rw [hpc] at hp
      injection hp with hp
      subst hp
      rw [hiN]
      exact hzTr
    · have hz' : z' ≠ z := fun e => hztgt k w (e ▸ h)
      rw [(hAway (k + 1) z' hz').1]
      exact hs.colorConsistent k w y' z' hp h
  have hLS : ∀ k w, reachMaps N (((i, x), z) :: st.steps) st.posCols k w = true → L₀ ≤ k := by
    intro k w hr
    by_cases hw : w = z
    · by_cases hk : k < N
      · rw [hw, hzReach k hk] at hr
        cases hr
      · have hl := hs.l0LeN
        omega
    · rw [(hAway k w hw).2] at hr
      exact hs.levelSafe k w hr
  have hE1 : ∀ k w z', assocGet2 st.steps k w = some z' →
      assocGet2 (((i, x), z) :: st.steps) k w = some z' := by
    intro k w z' h
    rw [assocGet2_cons, ite_eq_right]
    · exact h
    · rintro ⟨rfl, rfl⟩
      rw [hst] at h
      cases h
  have hE2 : ∀ w y', assocGet1 st.botCols w = some y' →
      assocGet1 ((z, y) :: st.botCols) w = some y' := by
    intro w y' h
    rw [assocGet1_cons, ite_eq_right]
    · exact h
    · rintro rfl
      rw [hzbot] at h
      cases h
  have hE5 : ∀ k w y', w ∈ st.forbidNodes → y' ∈ st.forbidCols →
      (traceMaps N (((i, x), z) :: st.steps) st.posCols ((z, y) :: st.botCols) k w = some y' ↔
        traceMaps N st.steps st.posCols st.botCols k w = some y') := by
    intro k w y' hw _
    have hwz : w ≠ z := fun e => hzfn (e ▸ hw)
    rw [(hAway k w hwz).1]
  exact ⟨⟨hs.l0Pos, hs.l0LeN, hSB, hs.posBounds, hBB, hCC, hLS⟩,
    by simp only [stSize, List.length_cons]; omega,
    ⟨hE1, hE2, fun _ h => h, fun _ h => h, hE5⟩⟩

/-- Pinned node `(i, x)` at least two levels above the bottom receives a fresh pointer `z`; the
pinned color is propagated as a new pin on the child `(i + 1, z)`. -/
private theorem stepOk_pos_mid {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st)
    {i x y z : Nat} (hi : i < N) (hiN : i + 1 ≠ N) (hzN : z ≤ N)
    (hst : assocGet2 st.steps i x = none) (hpc : assocGet2 st.posCols i x = some y)
    (hz : z ∉ usedNodes st) :
    StepOk N L₀ st
      { st with steps := ((i, x), z) :: st.steps, posCols := ((i + 1, z), y) :: st.posCols } := by
  obtain ⟨hzfn, hzst, hztgt, hzpos, hzbot⟩ := fresh_node_facts hz
  have hi1 : i + 1 < N := by omega
  have hxz : x ≠ z := fun h => by
    rw [h, hzpos i] at hpc
    cases hpc
  have hAway := maps_agree_away (N := N) (steps := st.steps) (pos := st.posCols)
    (steps' := ((i, x), z) :: st.steps) (pos' := ((i + 1, z), y) :: st.posCols)
    (bot := st.botCols) (bot' := st.botCols) z
    (fun k w hw => by rw [assocGet2_cons, ite_eq_right (fun h => hw h.2.symm)])
    (fun k w _ hp => by
      rw [assocGet2_cons, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      rw [hpc] at hp
      cases hp)
    (fun _ _ => rfl)
    hztgt
  have hzTr : traceMaps N (((i, x), z) :: st.steps) (((i + 1, z), y) :: st.posCols) st.botCols
      (i + 1) z = some y :=
    traceMaps_pin hi1 (assocGet2_cons_self _ _ _ _)
  have hzReach : ∀ k, k < N → k ≠ i + 1 →
      reachMaps N (((i, x), z) :: st.steps) (((i + 1, z), y) :: st.posCols) k z = false :=
    fun k hk hne => reachMaps_dead hk
      (by
        rw [assocGet2_cons, ite_eq_right (fun h => hne h.1.symm)]
        exact hzpos k)
      (by
        rw [assocGet2_cons, ite_eq_right (fun h => hxz h.2)]
        exact hzst k)
  have hLi : L₀ ≤ i := hs.levelSafe i x (reachMaps_pin hi hpc)
  have hSB : ∀ k w z', assocGet2 (((i, x), z) :: st.steps) k w = some z' → k < N ∧ z' ≤ N := by
    intro k w z' h
    rw [assocGet2_cons] at h
    split_ifs at h with hkw
    · obtain ⟨rfl, rfl⟩ := hkw
      injection h with h
      subst h
      exact ⟨hi, hzN⟩
    · exact hs.stepsBounds k w z' h
  have hPB : ∀ k w y', assocGet2 (((i + 1, z), y) :: st.posCols) k w = some y' → y' ≤ N := by
    intro k w y' h
    rw [assocGet2_cons] at h
    split_ifs at h with hkw
    · injection h with h
      subst h
      exact hs.posBounds i x _ hpc
    · exact hs.posBounds k w y' h
  have hCC : ∀ k w y' z', assocGet2 (((i + 1, z), y) :: st.posCols) k w = some y' →
      assocGet2 (((i, x), z) :: st.steps) k w = some z' →
      traceMaps N (((i, x), z) :: st.steps) (((i + 1, z), y) :: st.posCols) st.botCols
        (k + 1) z' = some y' := by
    intro k w y' z' hp h
    rw [assocGet2_cons] at h
    split_ifs at h with hkw
    · obtain ⟨rfl, rfl⟩ := hkw
      injection h with h
      subst h
      rw [assocGet2_cons, ite_eq_right (fun e => by omega), hpc] at hp
      injection hp with hp
      subst hp
      exact hzTr
    · have hwz : w ≠ z := fun e => by
        rw [e, hzst k] at h
        cases h
      rw [assocGet2_cons, ite_eq_right (fun e => hwz e.2.symm)] at hp
      have hz' : z' ≠ z := fun e => hztgt k w (e ▸ h)
      rw [(hAway (k + 1) z' hz').1]
      exact hs.colorConsistent k w y' z' hp h
  have hLS : ∀ k w,
      reachMaps N (((i, x), z) :: st.steps) (((i + 1, z), y) :: st.posCols) k w = true →
      L₀ ≤ k := by
    intro k w hr
    by_cases hw : w = z
    · by_cases hk : k < N
      · by_cases hk1 : k = i + 1
        · omega
        · rw [hw, hzReach k hk hk1] at hr
          cases hr
      · have hl := hs.l0LeN
        omega
    · rw [(hAway k w hw).2] at hr
      exact hs.levelSafe k w hr
  have hE1 : ∀ k w z', assocGet2 st.steps k w = some z' →
      assocGet2 (((i, x), z) :: st.steps) k w = some z' := by
    intro k w z' h
    rw [assocGet2_cons, ite_eq_right]
    · exact h
    · rintro ⟨rfl, rfl⟩
      rw [hst] at h
      cases h
  have hE5 : ∀ k w y', w ∈ st.forbidNodes → y' ∈ st.forbidCols →
      (traceMaps N (((i, x), z) :: st.steps) (((i + 1, z), y) :: st.posCols) st.botCols k w =
          some y' ↔
        traceMaps N st.steps st.posCols st.botCols k w = some y') := by
    intro k w y' hw _
    have hwz : w ≠ z := fun e => hzfn (e ▸ hw)
    rw [(hAway k w hwz).1]
  exact ⟨⟨hs.l0Pos, hs.l0LeN, hSB, hPB, hs.botBounds, hCC, hLS⟩,
    by simp only [stSize, List.length_cons]; omega,
    ⟨hE1, fun _ _ h => h, fun _ h => h, fun _ h => h, hE5⟩⟩

/-- Unpinned node `(i, x)` receives a fresh pointer `z`. No traced color changes; if the pointer
lands on the bottom level, only nodes within a short pointer path above `(i, x)` newly reach the
bottom, and the size budget `S` keeps all of them at levels `≥ L₀`. -/
private theorem stepOk_uncol {N L₀ S : Nat} (hL : L₀ + S + 1 ≤ N) {st : CplsAdvState}
    (hs : CplsSafe N L₀ st) (hsz : stSize st ≤ S)
    {i x z : Nat} (hi : i < N) (hzN : z ≤ N)
    (hst : assocGet2 st.steps i x = none) (hpc : assocGet2 st.posCols i x = none)
    (hz : z ∉ usedNodes st) :
    StepOk N L₀ st { st with steps := ((i, x), z) :: st.steps } := by
  obtain ⟨_, hzst, _, hzpos, hzbot⟩ := fresh_node_facts hz
  have hU := uncol_step_trace (N := N) (bot := st.botCols) hi hst hzst hzpos hzbot
  have hSB : ∀ k w z', assocGet2 (((i, x), z) :: st.steps) k w = some z' → k < N ∧ z' ≤ N := by
    intro k w z' h
    rw [assocGet2_cons] at h
    split_ifs at h with hkw
    · obtain ⟨rfl, rfl⟩ := hkw
      injection h with h
      subst h
      exact ⟨hi, hzN⟩
    · exact hs.stepsBounds k w z' h
  have hCC : ∀ k w y' z', assocGet2 st.posCols k w = some y' →
      assocGet2 (((i, x), z) :: st.steps) k w = some z' →
      traceMaps N (((i, x), z) :: st.steps) st.posCols st.botCols (k + 1) z' = some y' := by
    intro k w y' z' hp h
    rw [assocGet2_cons] at h
    split_ifs at h with hkw
    · obtain ⟨rfl, rfl⟩ := hkw
      rw [hpc] at hp
      cases hp
    · rw [(hU (k + 1) z').1]
      exact hs.colorConsistent k w y' z' hp h
  have hLS : ∀ k w, reachMaps N (((i, x), z) :: st.steps) st.posCols k w = true → L₀ ≤ k := by
    intro k w hr
    rcases (hU k w).2 with h | ⟨h1, h2, h3⟩
    · rw [h] at hr
      exact hs.levelSafe k w hr
    · have hc := stepsCountGe_le_length st.steps k
      have hlen : st.steps.length ≤ stSize st := by
        simp only [stSize]
        omega
      omega
  have hE1 : ∀ k w z', assocGet2 st.steps k w = some z' →
      assocGet2 (((i, x), z) :: st.steps) k w = some z' := by
    intro k w z' h
    rw [assocGet2_cons, ite_eq_right]
    · exact h
    · rintro ⟨rfl, rfl⟩
      rw [hst] at h
      cases h
  have hE5 : ∀ k w y', w ∈ st.forbidNodes → y' ∈ st.forbidCols →
      (traceMaps N (((i, x), z) :: st.steps) st.posCols st.botCols k w = some y' ↔
        traceMaps N st.steps st.posCols st.botCols k w = some y') := by
    intro k w y' _ _
    rw [(hU k w).1]
  exact ⟨⟨hs.l0Pos, hs.l0LeN, hSB, hs.posBounds, hs.botBounds, hCC, hLS⟩,
    by simp only [stSize, List.length_cons]; omega,
    ⟨hE1, fun _ _ h => h, fun _ h => h, fun _ h => h, hE5⟩⟩

/-- A previously uncolored bottom node `x` receives a color `y` that no color query was ever
answered about. -/
private theorem stepOk_bot_fresh {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st)
    {x y : Nat} (hyN : y ≤ N) (hb : assocGet1 st.botCols x = none) (hy : y ∉ st.forbidCols) :
    StepOk N L₀ st { st with botCols := (x, y) :: st.botCols } := by
  have hD := bot_ext_trace (N := N) (steps := st.steps) (pos := st.posCols) (y := y) hb
  have hBB : ∀ w y', assocGet1 ((x, y) :: st.botCols) w = some y' → y' ≤ N := by
    intro w y' h
    rw [assocGet1_cons] at h
    split_ifs at h with hw
    · injection h with h
      subst h
      exact hyN
    · exact hs.botBounds w y' h
  have hCC : ∀ k w y' z', assocGet2 st.posCols k w = some y' →
      assocGet2 st.steps k w = some z' →
      traceMaps N st.steps st.posCols ((x, y) :: st.botCols) (k + 1) z' = some y' := by
    intro k w y' z' hp h
    have h0 := hs.colorConsistent k w y' z' hp h
    rcases hD (k + 1) z' with e | ⟨e, _⟩
    · rw [e]
      exact h0
    · rw [e] at h0
      cases h0
  have hE2 : ∀ w y', assocGet1 st.botCols w = some y' →
      assocGet1 ((x, y) :: st.botCols) w = some y' := by
    intro w y' h
    rw [assocGet1_cons, ite_eq_right]
    · exact h
    · rintro rfl
      rw [hb] at h
      cases h
  have hE5 : ∀ k w y', w ∈ st.forbidNodes → y' ∈ st.forbidCols →
      (traceMaps N st.steps st.posCols ((x, y) :: st.botCols) k w = some y' ↔
        traceMaps N st.steps st.posCols st.botCols k w = some y') := by
    intro k w y' _ hy'
    rcases hD k w with e | ⟨e1, e2⟩
    · rw [e]
    · rw [e1, e2]
      constructor
      · intro h
        injection h with h
        exact absurd hy' (h ▸ hy)
      · intro h
        cases h
  exact ⟨⟨hs.l0Pos, hs.l0LeN, hs.stepsBounds, hs.posBounds, hBB, hCC, hs.levelSafe⟩,
    by simp only [stSize, List.length_cons]; omega,
    ⟨fun _ _ _ h => h, hE2, fun _ h => h, fun _ h => h, hE5⟩⟩

/-- Recording a node and a color as inspected changes nothing else. -/
private theorem stepOk_forbid {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st)
    (x y : Nat) :
    StepOk N L₀ st
      { st with forbidCols := y :: st.forbidCols, forbidNodes := x :: st.forbidNodes } :=
  ⟨⟨hs.l0Pos, hs.l0LeN, hs.stepsBounds, hs.posBounds, hs.botBounds, hs.colorConsistent,
      hs.levelSafe⟩,
    by simp only [stSize, List.length_cons]; omega,
    ⟨fun _ _ _ h => h, fun _ _ h => h, fun _ h => List.mem_cons_of_mem _ h,
      fun _ h => List.mem_cons_of_mem _ h, fun _ _ _ _ _ => Iff.rfl⟩⟩

/-! ### Section 1E: The Adversary Transition `cplsAdvStep` -/

/-- Answer a step query `f(i, x)` (`i < N`): return the committed pointer if there is one;
otherwise commit a pointer to a node mentioned nowhere in the state, and hand a pinned color of
`(i, x)` (if any) down to that node. -/
def advStepF (N : Nat) (st : CplsAdvState) (i x : Nat) : Nat × CplsAdvState :=
  match assocGet2 st.steps i x with
  | some z => (z, st)
  | none =>
      let z := findFreshIn (usedNodes st) 0 (N + 1)
      match assocGet2 st.posCols i x with
      | some y =>
          if i + 1 = N then
            (z, { st with steps := ((i, x), z) :: st.steps, botCols := (z, y) :: st.botCols })
          else
            (z, { st with steps := ((i, x), z) :: st.steps,
                          posCols := ((i + 1, z), y) :: st.posCols })
      | none => (z, { st with steps := ((i, x), z) :: st.steps })

/-- Answer a color query `G(i, x, y)`: `1` exactly when node `(i, x)` is already forced to carry
color `y`; in all cases record `x` and `y` as inspected. -/
def advColor (N : Nat) (st : CplsAdvState) (i x y : Nat) : Nat × CplsAdvState :=
  (if traceMaps N st.steps st.posCols st.botCols i x = some y then 1 else 0,
    { st with forbidCols := y :: st.forbidCols, forbidNodes := x :: st.forbidNodes })

/-- Answer a bottom-color query `u(x)`: return the committed color if there is one; otherwise
commit a color that no earlier color query mentioned. -/
def advBot (N : Nat) (st : CplsAdvState) (x : Nat) : Nat × CplsAdvState :=
  match assocGet1 st.botCols x with
  | some y => (y, st)
  | none =>
      let y := findFreshIn st.forbidCols 0 (N + 1)
      (y, { st with botCols := (x, y) :: st.botCols })

/-- One-query transition of the partial-forest adversary on `CPLS(α, N)`. A query `q` is decoded
as `pairNat tag payload`: tag `0` is a step query `f(i, x)` with payload `pairNat i x`, tag `1` is
a color query `G(i, x, y)` with payload `pairNat i (pairNat x y)`, tag `2` is a bottom-color query
`u(x)` with payload `x`. Everything else is answered `0` without changing the state. -/
def cplsAdvStep (N : Nat) (st : CplsAdvState) (q : Nat) : Nat × CplsAdvState :=
  if fstNat q = 0 then
    if fstNat (sndNat q) < N then advStepF N st (fstNat (sndNat q)) (sndNat (sndNat q))
    else (0, st)
  else if fstNat q = 1 then
    advColor N st (fstNat (sndNat q)) (fstNat (sndNat (sndNat q))) (sndNat (sndNat (sndNat q)))
  else if fstNat q = 2 then advBot N st (sndNat q)
  else (0, st)

private theorem advStepF_hit {N : Nat} {st : CplsAdvState} {i x z : Nat}
    (h : assocGet2 st.steps i x = some z) : advStepF N st i x = (z, st) := by
  simp only [advStepF, h]

private theorem advStepF_fst_miss {N : Nat} {st : CplsAdvState} {i x : Nat}
    (h : assocGet2 st.steps i x = none) :
    (advStepF N st i x).1 = findFreshIn (usedNodes st) 0 (N + 1) := by
  cases hpc : assocGet2 st.posCols i x with
  | none => simp only [advStepF, h, hpc]
  | some y =>
      simp only [advStepF, h, hpc]
      split_ifs <;> rfl

private theorem advBot_hit {N : Nat} {st : CplsAdvState} {x y : Nat}
    (h : assocGet1 st.botCols x = some y) : advBot N st x = (y, st) := by
  simp only [advBot, h]

private theorem cplsAdvStep_tag0 {N : Nat} {st : CplsAdvState} {q : Nat} (h0 : fstNat q = 0)
    (hi : fstNat (sndNat q) < N) :
    cplsAdvStep N st q = advStepF N st (fstNat (sndNat q)) (sndNat (sndNat q)) := by
  unfold cplsAdvStep
  rw [ite_eq_left h0, ite_eq_left hi]

private theorem cplsAdvStep_tag0_out {N : Nat} {st : CplsAdvState} {q : Nat} (h0 : fstNat q = 0)
    (hi : ¬ fstNat (sndNat q) < N) : cplsAdvStep N st q = (0, st) := by
  unfold cplsAdvStep
  rw [ite_eq_left h0, ite_eq_right hi]

private theorem cplsAdvStep_tag1 {N : Nat} {st : CplsAdvState} {q : Nat} (h1 : fstNat q = 1) :
    cplsAdvStep N st q =
      advColor N st (fstNat (sndNat q)) (fstNat (sndNat (sndNat q)))
        (sndNat (sndNat (sndNat q))) := by
  unfold cplsAdvStep
  rw [ite_eq_right (by omega), ite_eq_left h1]

private theorem cplsAdvStep_tag2 {N : Nat} {st : CplsAdvState} {q : Nat} (h2 : fstNat q = 2) :
    cplsAdvStep N st q = advBot N st (sndNat q) := by
  unfold cplsAdvStep
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

private theorem cplsAdvStep_other {N : Nat} {st : CplsAdvState} {q : Nat} (h0 : fstNat q ≠ 0)
    (h1 : fstNat q ≠ 1) (h2 : fstNat q ≠ 2) : cplsAdvStep N st q = (0, st) := by
  unfold cplsAdvStep
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

private theorem advStepF_spec {N L₀ S : Nat} (hN : 2 * S + 1 ≤ N) (hL : L₀ + S + 1 ≤ N)
    {st : CplsAdvState} (hs : CplsSafe N L₀ st) (hsz : stSize st ≤ S) {i : Nat} (hi : i < N)
    (x : Nat) :
    StepOk N L₀ st (advStepF N st i x).2 ∧
    assocGet2 (advStepF N st i x).2.steps i x = some (advStepF N st i x).1 := by
  have hlen : (usedNodes st).length < N + 1 - 0 := by
    have h2 := usedNodes_length_le st
    omega
  obtain ⟨_, hzlt, hzfresh⟩ := findFreshIn_spec (usedNodes st) 0 (N + 1) hlen
  have hzN : findFreshIn (usedNodes st) 0 (N + 1) ≤ N := by omega
  cases hst : assocGet2 st.steps i x with
  | some z =>
      rw [advStepF_hit hst]
      exact ⟨StepOk.refl hs, hst⟩
  | none =>
      cases hpc : assocGet2 st.posCols i x with
      | some y =>
          by_cases hiN : i + 1 = N
          · have heq : advStepF N st i x = (findFreshIn (usedNodes st) 0 (N + 1),
                { st with
                  steps := ((i, x), findFreshIn (usedNodes st) 0 (N + 1)) :: st.steps,
                  botCols := (findFreshIn (usedNodes st) 0 (N + 1), y) :: st.botCols }) := by
              simp only [advStepF, hst, hpc, ite_eq_left hiN]
            rw [heq]
            exact ⟨stepOk_pos_bot hs hi hiN hzN hst hpc hzfresh, assocGet2_cons_self _ _ _ _⟩
          · have heq : advStepF N st i x = (findFreshIn (usedNodes st) 0 (N + 1),
                { st with
                  steps := ((i, x), findFreshIn (usedNodes st) 0 (N + 1)) :: st.steps,
                  posCols := ((i + 1, findFreshIn (usedNodes st) 0 (N + 1)), y) :: st.posCols }) := by
              simp only [advStepF, hst, hpc, ite_eq_right hiN]
            rw [heq]
            exact ⟨stepOk_pos_mid hs hi hiN hzN hst hpc hzfresh, assocGet2_cons_self _ _ _ _⟩
      | none =>
          have heq : advStepF N st i x = (findFreshIn (usedNodes st) 0 (N + 1),
              { st with
                steps := ((i, x), findFreshIn (usedNodes st) 0 (N + 1)) :: st.steps }) := by
            simp only [advStepF, hst, hpc]
          rw [heq]
          exact ⟨stepOk_uncol hL hs hsz hi hzN hst hpc hzfresh, assocGet2_cons_self _ _ _ _⟩

private theorem advBot_spec {N L₀ S : Nat} (hN : 2 * S + 1 ≤ N) {st : CplsAdvState}
    (hs : CplsSafe N L₀ st) (hsz : stSize st ≤ S) (x : Nat) :
    StepOk N L₀ st (advBot N st x).2 ∧
    assocGet1 (advBot N st x).2.botCols x = some (advBot N st x).1 := by
  cases hb : assocGet1 st.botCols x with
  | some y =>
      rw [advBot_hit hb]
      exact ⟨StepOk.refl hs, hb⟩
  | none =>
      have hlen : st.forbidCols.length < N + 1 - 0 := by
        have h2 : st.forbidCols.length ≤ stSize st := by
          simp only [stSize]
          omega
        omega
      obtain ⟨_, hylt, hyfresh⟩ := findFreshIn_spec st.forbidCols 0 (N + 1) hlen
      have heq : advBot N st x = (findFreshIn st.forbidCols 0 (N + 1),
          { st with botCols := (x, findFreshIn st.forbidCols 0 (N + 1)) :: st.botCols }) := by
        simp only [advBot, hb]
      rw [heq]
      exact ⟨stepOk_bot_fresh hs (by omega) hb hyfresh, assocGet1_cons_self _ _ _⟩

/-- Every adversary transition preserves safety, grows the state by at most two entries, keeps all
earlier log entries justified, and justifies its own answer. -/
private theorem cplsAdvStep_spec {N L₀ S : Nat} (hN : 2 * S + 1 ≤ N) (hL : L₀ + S + 1 ≤ N)
    {st : CplsAdvState} (hs : CplsSafe N L₀ st) (hsz : stSize st ≤ S) (q : Nat) :
    StepOk N L₀ st (cplsAdvStep N st q).2 ∧
    LogEntryOk N (cplsAdvStep N st q).2 q (cplsAdvStep N st q).1 := by
  by_cases h0 : fstNat q = 0
  · by_cases hi : fstNat (sndNat q) < N
    · rw [cplsAdvStep_tag0 h0 hi]
      obtain ⟨hok, hent⟩ := advStepF_spec hN hL hs hsz hi (sndNat (sndNat q))
      exact ⟨hok, ⟨fun _ _ => hent, fun _ hni => absurd hi hni, fun h1 => absurd h1 (by omega),
        fun h2 => absurd h2 (by omega), fun hne => absurd h0 hne⟩⟩
    · rw [cplsAdvStep_tag0_out h0 hi]
      exact ⟨StepOk.refl hs, ⟨fun _ h => absurd h hi, fun _ _ => rfl,
        fun h1 => absurd h1 (by omega), fun h2 => absurd h2 (by omega),
        fun hne => absurd h0 hne⟩⟩
  · by_cases h1 : fstNat q = 1
    · rw [cplsAdvStep_tag1 h1]
      exact ⟨stepOk_forbid hs _ _, ⟨fun h => absurd h h0, fun h => absurd h h0,
        fun _ => ⟨List.mem_cons_self, List.mem_cons_self, rfl⟩, fun h2 => absurd h2 (by omega),
        fun _ hne _ => absurd h1 hne⟩⟩
    · by_cases h2 : fstNat q = 2
      · rw [cplsAdvStep_tag2 h2]
        obtain ⟨hok, hent⟩ := advBot_spec hN hs hsz (sndNat q)
        exact ⟨hok, ⟨fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h1,
          fun _ => hent, fun _ _ hne => absurd h2 hne⟩⟩
      · rw [cplsAdvStep_other h0 h1 h2]
        exact ⟨StepOk.refl hs, ⟨fun h => absurd h h0, fun h => absurd h h0,
          fun h => absurd h h1, fun h => absurd h h2, fun _ _ _ => rfl⟩⟩

/-! ### Section 1F: Query Traces of Stateful Oracle Evaluation -/

/-- `AdvTrace step st st' log`: starting from state `st`, answering the queries of `log` one after
another with the stateful oracle `step` produces exactly the logged answers and ends in `st'`. -/
inductive AdvTrace {S : Type} (step : S → Nat → Nat × S) : S → S → List (Nat × Nat) → Prop
  | nil (st : S) : AdvTrace step st st []
  | cons (st : S) (q : Nat) {st' : S} {log : List (Nat × Nat)} :
      AdvTrace step (step st q).2 st' log → AdvTrace step st st' ((q, (step st q).1) :: log)

/-- Query traces concatenate. -/
theorem AdvTrace.append {S : Type} {step : S → Nat → Nat × S} {st₁ st₂ st₃ : S}
    {l₁ l₂ : List (Nat × Nat)} (h₁ : AdvTrace step st₁ st₂ l₁)
    (h₂ : AdvTrace step st₂ st₃ l₂) : AdvTrace step st₁ st₃ (l₁ ++ l₂) := by
  induction h₁ with
  | nil st => exact h₂
  | cons st q _ ih => exact AdvTrace.cons st q (ih h₂)

private theorem seqRelAdv_trace {S : Type} (step : S → Nat → Nat × S) :
    ∀ {m : Nat} (fs : Fin m → S → Nat × S × List (Nat × Nat)) (st : S),
      (∀ j s, AdvTrace step s (fs j s).2.1 (fs j s).2.2) →
      AdvTrace step st (seqRelAdv fs st).2.1 (seqRelAdv fs st).2.2
  | 0, _, st, _ => AdvTrace.nil st
  | _ + 1, fs, st, h =>
      (h 0 st).append (seqRelAdv_trace step (fun i => fs i.succ) _ (fun i s => h i.succ s))

private theorem evalRelLRNAdv_trace {S : Type} (step : S → Nat → Nat × S)
    (base : S → Nat × S × List (Nat × Nat))
    (step0 step1 : Nat → Nat → S → Nat × S × List (Nat × Nat))
    (bound : Nat → S → Nat × S × List (Nat × Nat))
    (hb : ∀ s, AdvTrace step s (base s).2.1 (base s).2.2)
    (h0 : ∀ c p s, AdvTrace step s (step0 c p s).2.1 (step0 c p s).2.2)
    (h1 : ∀ c p s, AdvTrace step s (step1 c p s).2.1 (step1 c p s).2.2)
    (hbd : ∀ c s, AdvTrace step s (bound c s).2.1 (bound c s).2.2) (st : S) :
    ∀ cur : Nat, AdvTrace step st (evalRelLRNAdv base step0 step1 bound st cur).2.1
      (evalRelLRNAdv base step0 step1 bound st cur).2.2 := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          rw [evalRelLRNAdv]
          exact hb st
      | succ m =>
          have hprev := ih ((m + 1) / 2) (by omega)
          rw [evalRelLRNAdv]
          by_cases hpar : (m + 1) % 2 = 0
          · simp only [hpar, ↓reduceIte]
            exact (hprev.append (h0 _ _ _)).append (hbd _ _)
          · simp only [hpar, ↓reduceIte]
            exact (hprev.append (h1 _ _ _)).append (hbd _ _)

/-- **Query-Trace Decomposition (`evalRelPV1Adv_trace`):** the final state and answer log of
`evalRelPV1Adv step f xs st` arise by answering its logged queries one at a time with `step`.
Invariants of a stateful oracle can therefore be proved by plain induction on the query log. -/
theorem evalRelPV1Adv_trace {S : Type} (step : S → Nat → Nat × S) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (st : S),
      AdvTrace step st (evalRelPV1Adv step f xs st).2.1 (evalRelPV1Adv step f xs st).2.2
  | _, .zero _, _, st | _, .proj _, _, st | _, .s0, _, st | _, .s1, _, st | _, .half, _, st
  | _, .smash, _, st | _, .cond, _, st | _, .eqB, _, st | _, .leB, _, st => AdvTrace.nil st
  | _, .oracle, xs, st => AdvTrace.cons st (xs 1) (AdvTrace.nil _)
  | _, .comp g hs, xs, st => by
      simp only [evalRelPV1Adv]
      exact (seqRelAdv_trace step _ st (fun j s => evalRelPV1Adv_trace step (hs j) xs s)).append
        (evalRelPV1Adv_trace step g _ _)
  | _, .lrn base step0 step1 bound, xs, st => by
      simp only [evalRelPV1Adv]
      exact evalRelLRNAdv_trace step _ _ _ _
        (fun s => evalRelPV1Adv_trace step base _ s)
        (fun c p s => evalRelPV1Adv_trace step step0 _ s)
        (fun c p s => evalRelPV1Adv_trace step step1 _ s)
        (fun c s => evalRelPV1Adv_trace step bound _ s) st (xs 0)

private theorem cplsAdv_trace_spec {N L₀ S : Nat} (hN : 2 * S + 1 ≤ N) (hL : L₀ + S + 1 ≤ N)
    {st st' : CplsAdvState} {log : List (Nat × Nat)}
    (htr : AdvTrace (cplsAdvStep N) st st' log) :
    ∀ L : List (Nat × Nat), CplsSafe N L₀ st → LogConsistent N st L →
      stSize st + 2 * log.length ≤ S →
      CplsSafe N L₀ st' ∧ LogConsistent N st' (L ++ log) ∧
      stSize st' ≤ stSize st + 2 * log.length := by
  induction htr with
  | nil st =>
      intro L hs hl _
      exact ⟨hs, by rw [List.append_nil]; exact hl, Nat.le_add_right _ _⟩
  | cons st q _ ih =>
      intro L hs hl hbud
      rw [List.length_cons] at hbud
      obtain ⟨hok, hent⟩ := cplsAdvStep_spec hN hL hs (by omega) q
      have hl' : LogConsistent N (cplsAdvStep N st q).2 (L ++ [(q, (cplsAdvStep N st q).1)]) := by
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact hok.ext.entry (hl p h)
        · rw [List.mem_singleton] at h
          rw [h]
          exact hent
      have hsize := hok.size
      obtain ⟨h1, h2, h3⟩ := ih (L ++ [(q, (cplsAdvStep N st q).1)]) hok.safe hl' (by omega)
      refine ⟨h1, ?_, ?_⟩
      · rw [List.append_assoc, List.singleton_append] at h2
        exact h2
      · rw [List.length_cons]
        omega

/-- Running any relativized `PV₁` function against the adversary within the size budget `S`
preserves safety, keeps the supplied log justified, justifies the newly produced log, and grows
the state by at most two entries per query. -/
private theorem cplsAdv_run_spec {N L₀ S : Nat} (hN : 2 * S + 1 ≤ N) (hL : L₀ + S + 1 ≤ N)
    {k : Nat} (f : RelPV1Func k) (ys : Fin k → Nat) (st : CplsAdvState) (L : List (Nat × Nat))
    (hs : CplsSafe N L₀ st) (hl : LogConsistent N st L)
    (hbud : stSize st + 2 * (evalRelPV1Adv (cplsAdvStep N) f ys st).2.2.length ≤ S) :
    CplsSafe N L₀ (evalRelPV1Adv (cplsAdvStep N) f ys st).2.1 ∧
    LogConsistent N (evalRelPV1Adv (cplsAdvStep N) f ys st).2.1
      (L ++ (evalRelPV1Adv (cplsAdvStep N) f ys st).2.2) ∧
    stSize (evalRelPV1Adv (cplsAdvStep N) f ys st).2.1 ≤
      stSize st + 2 * (evalRelPV1Adv (cplsAdvStep N) f ys st).2.2.length :=
  cplsAdv_trace_spec hN hL (evalRelPV1Adv_trace (cplsAdvStep N) f ys st) L hs hl hbud

/-! ### Section 1G: One-Shot Pruning -/

/-- Sources `(i, x)` of the step queries (tag `0`) in a query list. -/
def stepKeysOf (Q : List Nat) : List (Nat × Nat) :=
  Q.filterMap (fun q =>
    if fstNat q = 0 then some (fstNat (sndNat q), sndNat (sndNat q)) else none)

/-- Nodes `(i, x)` inspected by the color queries (tag `1`) in a query list. -/
def colNodesOf (Q : List Nat) : List (Nat × Nat) :=
  Q.filterMap (fun q =>
    if fstNat q = 1 then some (fstNat (sndNat q), fstNat (sndNat (sndNat q))) else none)

/-- Colors inspected by the color queries (tag `1`) in a query list. -/
def colColsOf (Q : List Nat) : List Nat :=
  Q.filterMap (fun q => if fstNat q = 1 then some (sndNat (sndNat (sndNat q))) else none)

/-- Bottom nodes of the bottom-color queries (tag `2`) in a query list. -/
def botKeysOf (Q : List Nat) : List Nat :=
  Q.filterMap (fun q => if fstNat q = 2 then some (sndNat q) else none)

/-- Pointers of `st` whose source is a step query of `Q`. -/
def pruneSteps (st : CplsAdvState) (Q : List Nat) : List ((Nat × Nat) × Nat) :=
  buildMap2 (assocGet2 st.steps) (stepKeysOf Q)

/-- Nodes whose traced color must survive pruning: every node inspected by a color query of `Q`,
and the child of every kept pointer. -/
def prunePins (st : CplsAdvState) (Q : List Nat) : List (Nat × Nat) :=
  colNodesOf Q ++ (pruneSteps st Q).map (fun e => (e.1.1 + 1, e.2))

/-- Prune `st` down to what justifies the answers to the queries `Q`: keep the queried pointers,
pin the traced color of every node in `prunePins`, keep the bottom colors that were queried or
that belong to such a node, and record exactly the nodes and colors of the color queries of `Q`.
The result has at most `8 * Q.length` entries, however large `st` was. -/
def pruneState (N : Nat) (st : CplsAdvState) (Q : List Nat) : CplsAdvState where
  steps := pruneSteps st Q
  posCols := buildMap2
    (fun i x => if i < N then traceMaps N st.steps st.posCols st.botCols i x else none)
    (prunePins st Q)
  botCols := buildMap1 (assocGet1 st.botCols) (botKeysOf Q ++ (prunePins st Q).map Prod.snd)
  forbidCols := colColsOf Q
  forbidNodes := (colNodesOf Q).map Prod.snd

/-- A sub-forest whose pointers, pins, and bottom colors all agree with a safe state traces only
colors that the safe state traces, and reaches only what the safe state reaches. -/
private theorem prune_le {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st)
    {steps' pos' : List ((Nat × Nat) × Nat)} {bot' : List (Nat × Nat)}
    (h1 : ∀ k w z, assocGet2 steps' k w = some z → assocGet2 st.steps k w = some z)
    (h2 : ∀ k w y, assocGet2 pos' k w = some y →
      traceMaps N st.steps st.posCols st.botCols k w = some y)
    (h3 : ∀ w y, assocGet1 bot' w = some y → assocGet1 st.botCols w = some y) :
    ∀ k w,
      (∀ y, traceMaps N steps' pos' bot' k w = some y →
        traceMaps N st.steps st.posCols st.botCols k w = some y) ∧
      (reachMaps N steps' pos' k w = true → reachMaps N st.steps st.posCols k w = true) := by
  refine chain_induction (N := N) (steps := steps') (pos := pos')
    (C := fun k w =>
      (∀ y, traceMaps N steps' pos' bot' k w = some y →
        traceMaps N st.steps st.posCols st.botCols k w = some y) ∧
      (reachMaps N steps' pos' k w = true → reachMaps N st.steps st.posCols k w = true))
    ?_ ?_ ?_ ?_
  · intro k w hk
    constructor
    · intro y h
      rcases Nat.eq_or_lt_of_le hk with heq | hlt
      · rw [← heq, traceMaps_bot] at h
        rw [← heq, traceMaps_bot]
        exact h3 w y h
      · rw [traceMaps_gt hlt] at h
        cases h
    · intro h
      rw [reachMaps_ge hk] at h
      rw [reachMaps_ge hk]
      exact h
  · intro k w y hk hp
    have ht := h2 k w y hp
    constructor
    · intro y' h
      rw [traceMaps_pin hk hp] at h
      rw [← h]
      exact ht
    · intro _
      exact trace_some_reach k w y ht
  · intro k w z hk hp hst ih
    have hst0 := h1 k w z hst
    constructor
    · intro y h
      rw [traceMaps_step hk hp hst] at h
      rw [trace_step_eq hs hst0]
      exact ih.1 y h
    · intro h
      rw [reachMaps_step hk hp hst] at h
      have hr := ih.2 h
      cases hp0 : assocGet2 st.posCols k w with
      | some y0 => exact reachMaps_pin hk hp0
      | none =>
          rw [reachMaps_step hk hp0 hst0]
          exact hr
  · intro k w hk hp hst
    constructor
    · intro y h
      rw [traceMaps_dead hk hp hst] at h
      cases h
    · intro h
      rw [reachMaps_dead hk hp hst] at h
      cases h

/-- **Pruning Lemma (`pruneState_spec`):** pruning a safe state to the queries of a justified log
yields a safe state of at most `8 * L.length` entries that still justifies the whole log. -/
private theorem pruneState_spec {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st)
    (L : List (Nat × Nat)) (hlog : LogConsistent N st L) :
    CplsSafe N L₀ (pruneState N st (L.map Prod.fst)) ∧
    stSize (pruneState N st (L.map Prod.fst)) ≤ 8 * L.length ∧
    LogConsistent N (pruneState N st (L.map Prod.fst)) L := by
  have hQlen : (L.map Prod.fst).length = L.length := List.length_map _
  have hQmem : ∀ p ∈ L, p.1 ∈ L.map Prod.fst := fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩
  generalize L.map Prod.fst = Q at hQlen hQmem ⊢
  have hS : ∀ k w, assocGet2 (pruneState N st Q).steps k w =
      if (k, w) ∈ stepKeysOf Q then assocGet2 st.steps k w else none :=
    fun k w => assocGet2_buildMap2 _ _ k w
  have hP : ∀ k w, assocGet2 (pruneState N st Q).posCols k w =
      if (k, w) ∈ prunePins st Q then
        (if k < N then traceMaps N st.steps st.posCols st.botCols k w else none)
      else none :=
    fun k w => assocGet2_buildMap2 _ _ k w
  have hB : ∀ w, assocGet1 (pruneState N st Q).botCols w =
      if w ∈ botKeysOf Q ++ (prunePins st Q).map Prod.snd then assocGet1 st.botCols w
      else none :=
    fun w => assocGet1_buildMap1 _ _ w
  have hS1 : ∀ k w z, assocGet2 (pruneState N st Q).steps k w = some z →
      assocGet2 st.steps k w = some z := by
    intro k w z h
    rw [hS] at h
    split_ifs at h
    exact h
  have hP1 : ∀ k w y, assocGet2 (pruneState N st Q).posCols k w = some y →
      traceMaps N st.steps st.posCols st.botCols k w = some y := by
    intro k w y h
    rw [hP] at h
    split_ifs at h
    exact h
  have hB1 : ∀ w y, assocGet1 (pruneState N st Q).botCols w = some y →
      assocGet1 st.botCols w = some y := by
    intro w y h
    rw [hB] at h
    split_ifs at h
    exact h
  have hle := prune_le hs (steps' := (pruneState N st Q).steps)
    (pos' := (pruneState N st Q).posCols) (bot' := (pruneState N st Q).botCols) hS1 hP1 hB1
  have hpin : ∀ k w y, (k, w) ∈ prunePins st Q →
      traceMaps N st.steps st.posCols st.botCols k w = some y →
      traceMaps N (pruneState N st Q).steps (pruneState N st Q).posCols
        (pruneState N st Q).botCols k w = some y := by
    intro k w y hmem ht
    rcases Nat.lt_trichotomy k N with hk | hk | hk
    · refine traceMaps_pin hk ?_
      rw [hP, ite_eq_left hmem, ite_eq_left hk]
      exact ht
    · have hsnd : w ∈ botKeysOf Q ++ (prunePins st Q).map Prod.snd :=
        List.mem_append_right _ (List.mem_map.mpr ⟨(k, w), hmem, rfl⟩)
      rw [hk, traceMaps_bot] at ht
      rw [hk, traceMaps_bot, hB, ite_eq_left hsnd]
      exact ht
    · rw [traceMaps_gt hk] at ht
      cases ht
  refine ⟨⟨hs.l0Pos, hs.l0LeN, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k w z h
    exact hs.stepsBounds k w z (hS1 k w z h)
  · intro k w y h
    exact trace_le_N hs k w y (hP1 k w y h)
  · intro w y h
    exact hs.botBounds w y (hB1 w y h)
  · intro k w y z hp hst
    have hst0 := hS1 k w z hst
    have ht : traceMaps N st.steps st.posCols st.botCols (k + 1) z = some y := by
      rw [← trace_step_eq hs hst0]
      exact hP1 k w y hp
    have hkey : (k, w) ∈ stepKeysOf Q := by
      rw [hS] at hst
      split_ifs at hst with hmem
      exact hmem
    have hmemS : ((k, w), z) ∈ pruneSteps st Q := mem_buildMap2 _ _ hkey hst0
    exact hpin (k + 1) z y
      (List.mem_append_right _ (List.mem_map.mpr ⟨((k, w), z), hmemS, rfl⟩)) ht
  · intro k w hr
    exact hs.levelSafe k w ((hle k w).2 hr)
  · have e1 : (pruneSteps st Q).length ≤ Q.length :=
      (length_buildMap2_le _ _).trans (List.length_filterMap_le _ _)
    have e2 : (colNodesOf Q).length ≤ Q.length := List.length_filterMap_le _ _
    have e3 : (colColsOf Q).length ≤ Q.length := List.length_filterMap_le _ _
    have e4 : (botKeysOf Q).length ≤ Q.length := List.length_filterMap_le _ _
    have e5 : (prunePins st Q).length = (colNodesOf Q).length + (pruneSteps st Q).length := by
      simp only [prunePins, List.length_append, List.length_map]
    have e6 : (pruneState N st Q).posCols.length ≤ (prunePins st Q).length :=
      length_buildMap2_le _ _
    have e7 : (pruneState N st Q).botCols.length ≤
        (botKeysOf Q).length + (prunePins st Q).length := by
      refine (length_buildMap1_le _ _).trans ?_
      rw [List.length_append, List.length_map]
    have e8 : (pruneState N st Q).forbidNodes.length = (colNodesOf Q).length :=
      List.length_map _
    have e9 : stSize (pruneState N st Q) =
        (pruneSteps st Q).length + (pruneState N st Q).posCols.length +
          (pruneState N st Q).botCols.length + (colColsOf Q).length +
          (pruneState N st Q).forbidNodes.length := rfl
    omega
  · intro p hp
    have he := hlog p hp
    have hq := hQmem p hp
    refine ⟨?_, he.stepOut, ?_, ?_, he.otherOk⟩
    · intro h0 hi
      have hmem : (fstNat (sndNat p.1), sndNat (sndNat p.1)) ∈ stepKeysOf Q :=
        List.mem_filterMap.mpr ⟨p.1, hq, ite_eq_left h0⟩
      rw [hS, ite_eq_left hmem]
      exact he.stepOk h0 hi
    · intro h1
      obtain ⟨_, _, ha⟩ := he.colOk h1
      have hnode : (fstNat (sndNat p.1), fstNat (sndNat (sndNat p.1))) ∈ colNodesOf Q :=
        List.mem_filterMap.mpr ⟨p.1, hq, ite_eq_left h1⟩
      refine ⟨List.mem_map.mpr ⟨_, hnode, rfl⟩,
        List.mem_filterMap.mpr ⟨p.1, hq, ite_eq_left h1⟩, ?_⟩
      rw [ha]
      by_cases hc : traceMaps N st.steps st.posCols st.botCols (fstNat (sndNat p.1))
          (fstNat (sndNat (sndNat p.1))) = some (sndNat (sndNat (sndNat p.1)))
      · rw [ite_eq_left hc, ite_eq_left (hpin _ _ _ (List.mem_append_left _ hnode) hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ((hle _ _).1 _ h'))]
    · intro h2
      have hkey : sndNat p.1 ∈ botKeysOf Q :=
        List.mem_filterMap.mpr ⟨p.1, hq, ite_eq_left h2⟩
      rw [hB, ite_eq_left (List.mem_append_left _ hkey)]
      exact he.botOk h2

/-! ## Section 2: Black-Box Separation `CPLS^O ⊄ PLS^O` & `T¹₂(α) ⊬ CPLS(α)` -/

/-! ### Section 2A: Reading `CPLS(α, N)` Witnesses Off an Oracle -/

/-- Color bit `G^α(i, x, y) = min(α(pairNat 1 (pairNat i (pairNat x y))), 1)` of an oracle. -/
def oracleColorBit (α : Oracle) (i x y : Nat) : Nat :=
  Nat.min (α (pairNat 1 (pairNat i (pairNat x y)))) 1

/-- Step pointer `f^α(i, x) = min(α(pairNat 0 (pairNat i x)), N)` of an oracle. -/
def oracleStep (α : Oracle) (N i x : Nat) : Nat :=
  Nat.min (α (pairNat 0 (pairNat i x))) N

/-- Bottom color `u^α(x) = min(α(pairNat 2 x), N)` of an oracle. -/
def oracleBotCol (α : Oracle) (N x : Nat) : Nat :=
  Nat.min (α (pairNat 2 x)) N

/-- Root witness: `fstNat w` is a color `≤ N` carried by the root `(0, 0)`. -/
def CplsRootWitness (α : Oracle) (N w : Nat) : Prop :=
  fstNat w ≤ N ∧ oracleColorBit α 0 0 (fstNat w) = 1

/-- Color-drop witness: `w` encodes `(i, x, y)` with `i + 1 ≤ N` such that the child
`(i + 1, f^α(i, x))` carries color `y` but its parent `(i, x)` does not. -/
def CplsDropWitness (α : Oracle) (N w : Nat) : Prop :=
  fstNat w ≤ N ∧ fstNat (sndNat w) ≤ N ∧ fstNat (sndNat (sndNat w)) ≤ N ∧
    fstNat w + 1 ≤ N ∧
    oracleColorBit α (fstNat w + 1) (oracleStep α N (fstNat w) (fstNat (sndNat w)))
      (fstNat (sndNat (sndNat w))) = 1 ∧
    oracleColorBit α (fstNat w) (fstNat (sndNat w)) (fstNat (sndNat (sndNat w))) = 0

/-- Bottom witness: `fstNat w` is a bottom node `x ≤ N` that does not carry its own bottom color
`u^α(x)`. -/
def CplsBotWitness (α : Oracle) (N w : Nat) : Prop :=
  fstNat w ≤ N ∧ oracleColorBit α N (fstNat w) (oracleBotCol α N (fstNat w)) = 0

private theorem consEnv_at_one {k : Nat} (a b : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b ρ) 1 = b := rfl

private theorem consEnv_at_two {k : Nat} (a b c : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b (consEnv c ρ)) 2 = c := rfl

private theorem relWitnessSat_disj_strict (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {ψ₁ ψ₂ : RelBussForm ctx} (w : Nat) (h : IsRelSigma0b (RelBussForm.disj ψ₁ ψ₂) = false) :
    RelWitnessSat α ρ (.disj ψ₁ ψ₂) w ↔
      RelWitnessSat α ρ ψ₁ (fstNat w) ∨ RelWitnessSat α ρ ψ₂ (sndNat w) := by
  simp only [RelWitnessSat, h, Bool.false_eq_true, ↓reduceIte]

private theorem witness_root_iff (α : Oracle) (N w : Nat) :
    RelWitnessSat α (fun _ : Fin 1 => N) (relCplsRootClause (.var 0)) w ↔
      CplsRootWitness α N w := by
  simp only [relCplsRootClause, CplsRootWitness, RelWitnessSat, RelSat, relCplsColorBit,
    oracleColorBit, evalRelTerm_oracle, evalRelTerm_pair, evalRelTerm_one, evalRelTerm_zero,
    evalRelTerm, consEnv_zero]

private theorem witness_bot_iff (α : Oracle) (N w : Nat) :
    RelWitnessSat α (fun _ : Fin 1 => N)
        (relCplsBotClause (.var 0) (.var 0) (.var 0)) w ↔
      CplsBotWitness α N w := by
  simp only [relCplsBotClause, CplsBotWitness, RelWitnessSat, RelSat, relCplsColorBit,
    relCplsBotCol, oracleColorBit, oracleBotCol, weakenRelTerm, RelPV1Term.rename,
    evalRelTerm_oracle, evalRelTerm_pair, evalRelTerm_one, evalRelTerm_zero, evalRelTerm_s0,
    evalRelTerm, consEnv_zero, PV1BoundedArithmetic.consEnv_succ, Nat.mul_one]

private theorem witness_drop_iff (α : Oracle) (N w : Nat) :
    RelWitnessSat α (fun _ : Fin 1 => N)
        (relCplsDropClause (.var 0) (.var 0) (.var 0)) w ↔
      CplsDropWitness α N w := by
  simp only [relCplsDropClause, CplsDropWitness, RelWitnessSat, IsRelSigma0b, Bool.and_self,
    ↓reduceIte, RelSat, relCplsColorBit, relCplsStep, oracleColorBit, oracleStep, weakenRelTerm,
    RelPV1Term.rename, evalRelTerm_oracle, evalRelTerm_pair, evalRelTerm_one, evalRelTerm_zero,
    evalRelTerm_succ, evalRelTerm, consEnv_zero, PV1BoundedArithmetic.consEnv_succ,
    consEnv_at_one, consEnv_at_two]

/-- **Meaning of a `CPLS(α, N)` witness (`relCplsSolution_iff`):** a number `w` witnesses the
`Σ₁ᵇ(α)` sentence `relCplsForm` at input `N` exactly when one of its three components is a root
witness, a color-drop witness, or a bottom witness for the oracle `α`. -/
theorem relCplsSolution_iff (α : Oracle) (N w : Nat) :
    RelCplsSolution α N w ↔
      CplsRootWitness α N (fstNat w) ∨ CplsDropWitness α N (fstNat (sndNat w)) ∨
        CplsBotWitness α N (sndNat (sndNat w)) := by
  unfold RelCplsSolution relCplsForm relCplsPrinciple
  rw [relWitnessSat_disj_strict α _ w rfl, relWitnessSat_disj_strict α _ (sndNat w) rfl,
    witness_root_iff, witness_drop_iff, witness_bot_iff]

/-! ### Section 2B: Freezing the Adversary into a Total Oracle -/

/-- The total oracle that answers every query as the adversary would from the fixed state `st`,
without ever updating `st`. -/
def frozenOracle (N : Nat) (st : CplsAdvState) : Oracle :=
  fun q => (cplsAdvStep N st q).1

/-- The frozen oracle reproduces every answer justified by its state. -/
private theorem frozenOracle_agree {N : Nat} {st : CplsAdvState} {q ans : Nat}
    (h : LogEntryOk N st q ans) : frozenOracle N st q = ans := by
  unfold frozenOracle
  by_cases h0 : fstNat q = 0
  · by_cases hi : fstNat (sndNat q) < N
    · rw [cplsAdvStep_tag0 h0 hi, advStepF_hit (h.stepOk h0 hi)]
    · rw [cplsAdvStep_tag0_out h0 hi]
      exact (h.stepOut h0 hi).symm
  · by_cases h1 : fstNat q = 1
    · rw [cplsAdvStep_tag1 h1]
      exact (h.colOk h1).2.2.symm
    · by_cases h2 : fstNat q = 2
      · rw [cplsAdvStep_tag2 h2, advBot_hit (h.botOk h2)]
      · rw [cplsAdvStep_other h0 h1 h2]
        exact (h.otherOk h0 h1 h2).symm

private theorem natMin_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a :=
  Nat.min_eq_left h

private theorem ite_one_zero_eq_one {c : Prop} [Decidable c]
    (h : (if c then 1 else 0) = 1) : c := by
  by_contra hc
  rw [ite_eq_right hc] at h
  omega

private theorem ite_one_zero_eq_zero {c : Prop} [Decidable c]
    (h : (if c then 1 else 0) = 0) : ¬ c := by
  intro hc
  rw [ite_eq_left hc] at h
  omega

private theorem colorBit_frozen (N : Nat) (st : CplsAdvState) (i x y : Nat) :
    oracleColorBit (frozenOracle N st) i x y =
      if traceMaps N st.steps st.posCols st.botCols i x = some y then 1 else 0 := by
  have h1 : fstNat (pairNat 1 (pairNat i (pairNat x y))) = 1 := fstNat_pairNat 1 _
  unfold oracleColorBit frozenOracle
  rw [cplsAdvStep_tag1 h1]
  simp only [advColor, fstNat_pairNat, sndNat_pairNat]
  split_ifs <;> rfl

private theorem step_frozen_hit {N : Nat} {st : CplsAdvState} {i x z : Nat} (hi : i < N)
    (hz : z ≤ N) (h : assocGet2 st.steps i x = some z) :
    oracleStep (frozenOracle N st) N i x = z := by
  have h0 : fstNat (pairNat 0 (pairNat i x)) = 0 := fstNat_pairNat 0 _
  have hi' : fstNat (sndNat (pairNat 0 (pairNat i x))) < N := by
    rw [sndNat_pairNat, fstNat_pairNat]
    exact hi
  unfold oracleStep frozenOracle
  rw [cplsAdvStep_tag0 h0 hi']
  simp only [sndNat_pairNat, fstNat_pairNat]
  rw [advStepF_hit h]
  exact natMin_eq_left hz

private theorem step_frozen_miss {N : Nat} {st : CplsAdvState} {i x : Nat} (hi : i < N)
    (hz : findFreshIn (usedNodes st) 0 (N + 1) ≤ N) (h : assocGet2 st.steps i x = none) :
    oracleStep (frozenOracle N st) N i x = findFreshIn (usedNodes st) 0 (N + 1) := by
  have h0 : fstNat (pairNat 0 (pairNat i x)) = 0 := fstNat_pairNat 0 _
  have hi' : fstNat (sndNat (pairNat 0 (pairNat i x))) < N := by
    rw [sndNat_pairNat, fstNat_pairNat]
    exact hi
  unfold oracleStep frozenOracle
  rw [cplsAdvStep_tag0 h0 hi']
  simp only [sndNat_pairNat, fstNat_pairNat]
  rw [advStepF_fst_miss h]
  exact natMin_eq_left hz

private theorem botCol_frozen_hit {N : Nat} {st : CplsAdvState} {x y : Nat} (hy : y ≤ N)
    (h : assocGet1 st.botCols x = some y) : oracleBotCol (frozenOracle N st) N x = y := by
  have h2 : fstNat (pairNat 2 x) = 2 := fstNat_pairNat 2 _
  unfold oracleBotCol frozenOracle
  rw [cplsAdvStep_tag2 h2, sndNat_pairNat, advBot_hit h]
  exact natMin_eq_left hy

/-- **Frozen-Oracle Refutation (`frozen_refutes`):** freeze a safe state, with room for one more
fresh node, into a total oracle. Then no number `w` whose bottom-witness node already has a
committed bottom color is a `CPLS` witness: the root is uncolored, colors never drop along a
pointer (committed or fresh), and that bottom node carries its own color. -/
private theorem frozen_refutes {N L₀ : Nat} {st : CplsAdvState} (hs : CplsSafe N L₀ st)
    (hsz : (usedNodes st).length ≤ N) (w : Nat)
    (hprobe : ∃ y, assocGet1 st.botCols (fstNat (sndNat (sndNat w))) = some y) :
    ¬ RelCplsSolution (frozenOracle N st) N w := by
  rw [relCplsSolution_iff]
  rintro (⟨_, hG⟩ | ⟨_, _, _, hi1, hG1, hG0⟩ | ⟨_, hG⟩)
  · rw [colorBit_frozen] at hG
    have ht := ite_one_zero_eq_one hG
    rw [trace_root_none hs] at ht
    cases ht
  · rw [colorBit_frozen] at hG1 hG0
    have hT0 := ite_one_zero_eq_zero hG0
    have hiN : fstNat (fstNat (sndNat w)) < N := by omega
    cases hst : assocGet2 st.steps (fstNat (fstNat (sndNat w)))
        (fstNat (sndNat (fstNat (sndNat w)))) with
    | some z =>
        rw [step_frozen_hit hiN (hs.stepsBounds _ _ z hst).2 hst] at hG1
        have hT1 := ite_one_zero_eq_one hG1
        rw [← trace_step_eq hs hst] at hT1
        exact hT0 hT1
    | none =>
        have hlen : (usedNodes st).length < N + 1 - 0 := by omega
        obtain ⟨_, hzlt, hzfresh⟩ := findFreshIn_spec (usedNodes st) 0 (N + 1) hlen
        obtain ⟨_, hzst, _, hzpos, hzbot⟩ := fresh_node_facts hzfresh
        rw [step_frozen_miss hiN (by omega) hst] at hG1
        have hT1 := ite_one_zero_eq_one hG1
        rw [trace_fresh_none hzst hzpos hzbot] at hT1
        cases hT1
  · obtain ⟨y, hy⟩ := hprobe
    rw [botCol_frozen_hit (hs.botBounds _ y hy) hy, colorBit_frozen, traceMaps_bot, hy] at hG
    exact ite_one_zero_eq_zero hG rfl

/-! ### Section 2C: Cost Descent Against the Adversary -/

private def sumPoly6 (a b c d e f : PolyBound) : PolyBound :=
  a.add (b.add (c.add (d.add (e.add f))))

private theorem sumPoly6_spec (a b c d e f : PolyBound) (m : Nat) :
    a.eval m ≤ (sumPoly6 a b c d e f).eval m ∧ b.eval m ≤ (sumPoly6 a b c d e f).eval m ∧
    c.eval m ≤ (sumPoly6 a b c d e f).eval m ∧ d.eval m ≤ (sumPoly6 a b c d e f).eval m ∧
    e.eval m ≤ (sumPoly6 a b c d e f).eval m ∧ f.eval m ≤ (sumPoly6 a b c d e f).eval m := by
  have h1 := PolyBound.le_eval_add a (b.add (c.add (d.add (e.add f)))) m
  have h2 := PolyBound.le_eval_add b (c.add (d.add (e.add f))) m
  have h3 := PolyBound.le_eval_add c (d.add (e.add f)) m
  have h4 := PolyBound.le_eval_add d (e.add f) m
  have h5 := PolyBound.le_eval_add e f m
  unfold sumPoly6
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Polynomial bounding the bit-length of every input on which the cost, neighbor, and projection
functions of a `PLS` instance are evaluated (states are bounded by `solBound`). -/
private def plsArgPoly (P : RelPV1PLSInstance 1) : PolyBound :=
  (relLenPoly P.solBound).max PolyBound.id

/-- Polynomial bounding the number of oracle queries of each of the six component functions of a
`PLS` instance. -/
private def plsQueryBudget (P : RelPV1PLSInstance 1) : PolyBound :=
  sumPoly6 (relQueryPoly P.solBound) (relQueryPoly P.costBound) (relQueryPoly P.init)
    ((relQueryPoly P.cost).comp (plsArgPoly P)) ((relQueryPoly P.next).comp (plsArgPoly P))
    ((relQueryPoly P.proj).comp (plsArgPoly P))

/-- **Cost Descent (`cpls_descent`):** fix the adversary's answers for `solBound` and `costBound`
(logs `Lsb`, `Lcb` with values `Bs`, `Bc`). From any state `s ≤ Bs` whose cost `c` is certified by
a short log `Lc` justified by a small safe adversary state, either `s` is a local optimum under
the frozen oracle (and its output is refuted), or the neighbor has strictly smaller cost and,
after pruning, is certified by an equally small safe state. Strong induction on `c` terminates. -/
private theorem cpls_descent {N L₀ S t : Nat} (P : RelPV1PLSInstance 1)
    (hN : 2 * S + 1 ≤ N) (hL : L₀ + S + 1 ≤ N) (hS : S = 30 * t + 2)
    (Bs Bc : Nat) (Lsb Lcb : List (Nat × Nat))
    (hLsb : ∀ α : Oracle, (∀ p ∈ Lsb, α p.1 = p.2) →
      evalRelPV1 α P.solBound (fun _ => N) = Bs)
    (hLcb : ∀ α : Oracle, (∀ p ∈ Lcb, α p.1 = p.2) →
      evalRelPV1 α P.costBound (fun _ => N) = Bc)
    (hlenB : Lsb.length + Lcb.length ≤ 2 * t)
    (hqc : ∀ s st, s ≤ Bs →
      (evalRelPV1Adv (cplsAdvStep N) P.cost (consEnv s (fun _ => N)) st).2.2.length ≤ t)
    (hqn : ∀ s st, s ≤ Bs →
      (evalRelPV1Adv (cplsAdvStep N) P.next (consEnv s (fun _ => N)) st).2.2.length ≤ t)
    (hqp : ∀ s st, s ≤ Bs →
      (evalRelPV1Adv (cplsAdvStep N) P.proj (consEnv s (fun _ => N)) st).2.2.length ≤ t) :
    ∀ (c s : Nat) (st : CplsAdvState) (Lc : List (Nat × Nat)) (craw : Nat),
      CplsSafe N L₀ st → stSize st ≤ 24 * t → LogConsistent N st (Lsb ++ Lcb ++ Lc) →
      Lc.length ≤ t →
      (∀ α : Oracle, (∀ p ∈ Lc, α p.1 = p.2) →
        evalRelPV1 α P.cost (consEnv s (fun _ => N)) = craw) →
      s ≤ Bs → c = min craw Bc →
      ∃ (α : Oracle) (s' : Nat), P.IsLocalOpt α (fun _ => N) s' ∧
        ¬ RelCplsSolution α N (P.evalProj α (fun _ => N) s') := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      intro s st Lc craw hs hsz hlog hLcLen hLc hsB hc
      -- Evaluate the neighbor `next(s)` against the adversary.
      obtain ⟨rn, hrn⟩ : ∃ r, r =
          evalRelPV1Adv (cplsAdvStep N) P.next (consEnv s (fun _ => N)) st := ⟨_, rfl⟩
      have hqn' := hqn s st hsB
      have hRn := cplsAdv_run_spec hN hL P.next (consEnv s (fun _ => N)) st (Lsb ++ Lcb ++ Lc)
        hs hlog (by omega)
      have hEn : ∀ α : Oracle, (∀ p ∈ rn.2.2, α p.1 = p.2) →
          evalRelPV1 α P.next (consEnv s (fun _ => N)) = rn.1 := by
        intro α h
        rw [hrn] at h ⊢
        exact (evalRelPV1Adv_eq_of_agree (cplsAdvStep N) α P.next _ st h).1
      rw [← hrn] at hqn' hRn
      obtain ⟨hsn, hlogn, hszn⟩ := hRn
      have hs'B : min rn.1 Bs ≤ Bs := Nat.min_le_right _ _
      -- Evaluate the cost of the (clamped) neighbor.
      obtain ⟨rc, hrc⟩ : ∃ r, r =
          evalRelPV1Adv (cplsAdvStep N) P.cost (consEnv (min rn.1 Bs) (fun _ => N)) rn.2.1 :=
        ⟨_, rfl⟩
      have hqc' := hqc (min rn.1 Bs) rn.2.1 hs'B
      have hRc := cplsAdv_run_spec hN hL P.cost (consEnv (min rn.1 Bs) (fun _ => N)) rn.2.1
        (Lsb ++ Lcb ++ Lc ++ rn.2.2) hsn hlogn (by omega)
      have hEc : ∀ α : Oracle, (∀ p ∈ rc.2.2, α p.1 = p.2) →
          evalRelPV1 α P.cost (consEnv (min rn.1 Bs) (fun _ => N)) = rc.1 := by
        intro α h
        rw [hrc] at h ⊢
        exact (evalRelPV1Adv_eq_of_agree (cplsAdvStep N) α P.cost _ rn.2.1 h).1
      rw [← hrc] at hqc' hRc
      obtain ⟨hsc, hlogc, hszc⟩ := hRc
      -- Evaluate the output projection of the current state.
      obtain ⟨rp, hrp⟩ : ∃ r, r =
          evalRelPV1Adv (cplsAdvStep N) P.proj (consEnv s (fun _ => N)) rc.2.1 := ⟨_, rfl⟩
      have hqp' := hqp s rc.2.1 hsB
      have hRp := cplsAdv_run_spec hN hL P.proj (consEnv s (fun _ => N)) rc.2.1
        (Lsb ++ Lcb ++ Lc ++ rn.2.2 ++ rc.2.2) hsc hlogc (by omega)
      have hEp : ∀ α : Oracle, (∀ p ∈ rp.2.2, α p.1 = p.2) →
          evalRelPV1 α P.proj (consEnv s (fun _ => N)) = rp.1 := by
        intro α h
        rw [hrp] at h ⊢
        exact (evalRelPV1Adv_eq_of_agree (cplsAdvStep N) α P.proj _ rc.2.1 h).1
      rw [← hrp] at hqp' hRp
      obtain ⟨hsp, hlogp, hszp⟩ := hRp
      by_cases hcc : c ≤ min rc.1 Bc
      · -- Local optimum: commit the bottom color named by the output, then freeze.
        obtain ⟨hokF, hentF⟩ := cplsAdvStep_spec hN hL hsp (by omega)
          (pairNat 2 (fstNat (sndNat (sndNat rp.1))))
        obtain ⟨stF, hstF⟩ : ∃ s', s' =
            (cplsAdvStep N rp.2.1 (pairNat 2 (fstNat (sndNat (sndNat rp.1))))).2 := ⟨_, rfl⟩
        rw [← hstF] at hokF hentF
        have hag : ∀ p ∈ Lsb ++ Lcb ++ Lc ++ rn.2.2 ++ rc.2.2 ++ rp.2.2,
            frozenOracle N stF p.1 = p.2 :=
          fun p hp => frozenOracle_agree (hokF.ext.entry (hlogp p hp))
        have hsb : evalRelPV1 (frozenOracle N stF) P.solBound (fun _ => N) = Bs :=
          hLsb _ (fun p hp => hag p (by simp [hp]))
        have hcb : evalRelPV1 (frozenOracle N stF) P.costBound (fun _ => N) = Bc :=
          hLcb _ (fun p hp => hag p (by simp [hp]))
        have hcs : evalRelPV1 (frozenOracle N stF) P.cost (consEnv s (fun _ => N)) = craw :=
          hLc _ (fun p hp => hag p (by simp [hp]))
        have hnx : evalRelPV1 (frozenOracle N stF) P.next (consEnv s (fun _ => N)) = rn.1 :=
          hEn _ (fun p hp => hag p (by simp [hp]))
        have hcs' : evalRelPV1 (frozenOracle N stF) P.cost
            (consEnv (min rn.1 Bs) (fun _ => N)) = rc.1 :=
          hEc _ (fun p hp => hag p (by simp [hp]))
        have hpj : evalRelPV1 (frozenOracle N stF) P.proj (consEnv s (fun _ => N)) = rp.1 :=
          hEp _ (fun p hp => hag p (by simp [hp]))
        have h1 : P.evalCost (frozenOracle N stF) (fun _ => N) s = c := by
          unfold RelPV1PLSInstance.evalCost
          rw [hcs, hcb, hc]
        have h2 : P.evalNext (frozenOracle N stF) (fun _ => N) s = min rn.1 Bs := by
          unfold RelPV1PLSInstance.evalNext
          rw [hnx, hsb]
        have h3 : P.evalCost (frozenOracle N stF) (fun _ => N) (min rn.1 Bs) = min rc.1 Bc := by
          unfold RelPV1PLSInstance.evalCost
          rw [hcs', hcb]
        have h4 : P.evalProj (frozenOracle N stF) (fun _ => N) s = rp.1 := hpj
        refine ⟨frozenOracle N stF, s, And.intro ?_ ?_, ?_⟩
        · rw [hsb]
          exact hsB
        · rw [h2, h1, h3]
          exact hcc
        · rw [h4]
          have hb := hentF.botOk (fstNat_pairNat 2 _)
          rw [sndNat_pairNat] at hb
          have hu := usedNodes_length_le stF
          have hsF := hokF.size
          exact frozen_refutes hokF.safe (by omega) rp.1 ⟨_, hb⟩
      · -- Strict descent: prune to the certificate of the neighbor's cost and recurse.
        have hlogNew : LogConsistent N rp.2.1 (Lsb ++ Lcb ++ rc.2.2) := by
          intro p hp
          refine hlogp p ?_
          rcases List.mem_append.mp hp with h | h
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ h)))
          · exact List.mem_append_left _ (List.mem_append_right _ h)
        obtain ⟨hsP, hszP, hlogP⟩ := pruneState_spec hsp (Lsb ++ Lcb ++ rc.2.2) hlogNew
        rw [List.length_append, List.length_append] at hszP
        exact ih (min rc.1 Bc) (by omega) (min rn.1 Bs) _ rc.2.2 rc.1 hsP (by omega) hlogP hqc'
          hEc hs'B rfl

/-- **Black-Box Separation `CPLS^O ⊄ PLS^O` (`pls_cannot_reduce_cpls_blackbox`):**
for every relativized polynomial local search instance `P` (six oracle `PV₁` programs) there are
an oracle `α`, an input `N`, and a local optimum `s` of `P` under `α` whose projected output is
not a witness of `CPLS(α, N)`. Hence no `PLS^α` instance solves relativized Colored `PLS`. -/
theorem pls_cannot_reduce_cpls_blackbox (P : RelPV1PLSInstance 1) :
    ∃ (α : Oracle) (N s : Nat), P.IsLocalOpt α (fun _ => N) s ∧
      ¬ RelCplsSolution α N (P.evalProj α (fun _ => N) s) := by
  -- Choose `N = 2 ^ m - 1` exponentially larger than the polynomial query budget `t`.
  obtain ⟨m, _, hdom⟩ := exists_poly_lt_two_pow ((PolyBound.const 59).mul (plsQueryBudget P)) 0
  rw [PolyBound.eval_mul, PolyBound.eval_const] at hdom
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := sumPoly6_spec (relQueryPoly P.solBound)
    (relQueryPoly P.costBound) (relQueryPoly P.init) ((relQueryPoly P.cost).comp (plsArgPoly P))
    ((relQueryPoly P.next).comp (plsArgPoly P)) ((relQueryPoly P.proj).comp (plsArgPoly P)) m
  obtain ⟨t, ht⟩ : ∃ t, t = (plsQueryBudget P).eval m := ⟨_, rfl⟩
  have ht' : t = (sumPoly6 (relQueryPoly P.solBound) (relQueryPoly P.costBound)
      (relQueryPoly P.init) ((relQueryPoly P.cost).comp (plsArgPoly P))
      ((relQueryPoly P.next).comp (plsArgPoly P))
      ((relQueryPoly P.proj).comp (plsArgPoly P))).eval m := ht
  rw [← ht] at hdom
  rw [← ht'] at hb1 hb2 hb3 hb4 hb5 hb6
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2 ^ m - 1 := ⟨_, rfl⟩
  have hbitN : bitLen N = m := by
    rw [hNdef]
    exact bitLen_two_pow_sub_one m
  obtain ⟨S, hS⟩ : ∃ S, S = 30 * t + 2 := ⟨_, rfl⟩
  have hN : 2 * S + 1 ≤ N := by omega
  have hL : (N - (S + 1)) + S + 1 ≤ N := by omega
  have hL0 : 1 ≤ N - (S + 1) := by omega
  have hmax : maxBitLen (fun _ : Fin 1 => N) ≤ m := by
    apply maxBitLen_le
    intro i
    exact le_of_eq hbitN
  have hsz0 : stSize cplsEmptyState = 0 := rfl
  -- Evaluate `solBound`.
  obtain ⟨rsb, hrsb⟩ : ∃ r, r =
      evalRelPV1Adv (cplsAdvStep N) P.solBound (fun _ => N) cplsEmptyState := ⟨_, rfl⟩
  have hpsb := evalRelPV1Adv_poly_bitLen (cplsAdvStep N) P.solBound (fun _ => N) cplsEmptyState
  have hRsb := cplsAdv_run_spec hN hL P.solBound (fun _ => N) cplsEmptyState []
    (cplsSafe_empty hL0 (Nat.sub_le _ _)) (fun _ h => absurd h List.not_mem_nil)
    (by
      have h1 := hpsb.2.trans ((relQueryPoly P.solBound).eval_mono hmax)
      omega)
  have hLsb : ∀ α : Oracle, (∀ p ∈ rsb.2.2, α p.1 = p.2) →
      evalRelPV1 α P.solBound (fun _ => N) = rsb.1 := by
    intro α h
    rw [hrsb] at h ⊢
    exact (evalRelPV1Adv_eq_of_agree (cplsAdvStep N) α P.solBound _ cplsEmptyState h).1
  rw [← hrsb] at hpsb hRsb
  have hqsb : rsb.2.2.length ≤ t :=
    (hpsb.2.trans ((relQueryPoly P.solBound).eval_mono hmax)).trans hb1
  have hBsLen : bitLen rsb.1 ≤ (relLenPoly P.solBound).eval m :=
    hpsb.1.trans ((relLenPoly P.solBound).eval_mono hmax)
  obtain ⟨hs1, hlog1, hsz1⟩ := hRsb
  -- Evaluate `costBound`.
  obtain ⟨rcb, hrcb⟩ : ∃ r, r =
      evalRelPV1Adv (cplsAdvStep N) P.costBound (fun _ => N) rsb.2.1 := ⟨_, rfl⟩
  have hpcb := evalRelPV1Adv_poly_bitLen (cplsAdvStep N) P.costBound (fun _ => N) rsb.2.1
  have hRcb := cplsAdv_run_spec hN hL P.costBound (fun _ => N) rsb.2.1 ([] ++ rsb.2.2) hs1 hlog1
    (by
      have h1 := hpcb.2.trans ((relQueryPoly P.costBound).eval_mono hmax)
      omega)
  have hLcb : ∀ α : Oracle, (∀ p ∈ rcb.2.2, α p.1 = p.2) →
      evalRelPV1 α P.costBound (fun _ => N) = rcb.1 := by
    intro α h
    rw [hrcb] at h ⊢
    exact (evalRelPV1Adv_eq_of_agree (cplsAdvStep N) α P.costBound _ rsb.2.1 h).1
  rw [← hrcb] at hpcb hRcb
  have hqcb : rcb.2.2.length ≤ t :=
    (hpcb.2.trans ((relQueryPoly P.costBound).eval_mono hmax)).trans hb2
  obtain ⟨hs2, hlog2, hsz2⟩ := hRcb
  -- Evaluate `init`.
  obtain ⟨ri, hri⟩ : ∃ r, r =
      evalRelPV1Adv (cplsAdvStep N) P.init (fun _ => N) rcb.2.1 := ⟨_, rfl⟩
  have hpi := evalRelPV1Adv_poly_bitLen (cplsAdvStep N) P.init (fun _ => N) rcb.2.1
  have hRi := cplsAdv_run_spec hN hL P.init (fun _ => N) rcb.2.1 ([] ++ rsb.2.2 ++ rcb.2.2)
    hs2 hlog2
    (by
      have h1 := hpi.2.trans ((relQueryPoly P.init).eval_mono hmax)
      omega)
  rw [← hri] at hpi hRi
  have hqi : ri.2.2.length ≤ t :=
    (hpi.2.trans ((relQueryPoly P.init).eval_mono hmax)).trans hb3
  obtain ⟨hs3, hlog3, hsz3⟩ := hRi
  -- Query bounds for the binary component functions on states bounded by `solBound`.
  have hmaxS : ∀ s, s ≤ rsb.1 →
      maxBitLen (consEnv s (fun _ : Fin 1 => N)) ≤ (plsArgPoly P).eval m := by
    intro s hsle
    rw [maxBitLen_consEnv]
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · exact ((bitLen_mono hsle).trans hBsLen).trans (PolyBound.le_eval_max_left _ _ m)
    · refine (hmax.trans ?_).trans (PolyBound.le_eval_max_right _ _ m)
      rw [PolyBound.eval_id]
      exact Nat.le_succ m
  have hqgen : ∀ f : RelPV1Func 2, ((relQueryPoly f).comp (plsArgPoly P)).eval m ≤ t →
      ∀ s st, s ≤ rsb.1 →
        (evalRelPV1Adv (cplsAdvStep N) f (consEnv s (fun _ => N)) st).2.2.length ≤ t :=
    fun f hf s st hsle =>
      (((evalRelPV1Adv_poly_bitLen (cplsAdvStep N) f _ st).2.trans
        ((relQueryPoly f).eval_mono (hmaxS s hsle))).trans (PolyBound.le_eval_comp _ _ m)).trans hf
  -- Evaluate the cost of the (clamped) initial state.
  obtain ⟨rc0, hrc0⟩ : ∃ r, r =
      evalRelPV1Adv (cplsAdvStep N) P.cost (consEnv (min ri.1 rsb.1) (fun _ => N)) ri.2.1 :=
    ⟨_, rfl⟩
  have hq0 := hqgen P.cost hb4 (min ri.1 rsb.1) ri.2.1 (Nat.min_le_right _ _)
  have hRc0 := cplsAdv_run_spec hN hL P.cost (consEnv (min ri.1 rsb.1) (fun _ => N)) ri.2.1
    ([] ++ rsb.2.2 ++ rcb.2.2 ++ ri.2.2) hs3 hlog3 (by omega)
  have hEc0 : ∀ α : Oracle, (∀ p ∈ rc0.2.2, α p.1 = p.2) →
      evalRelPV1 α P.cost (consEnv (min ri.1 rsb.1) (fun _ => N)) = rc0.1 := by
    intro α h
    rw [hrc0] at h ⊢
    exact (evalRelPV1Adv_eq_of_agree (cplsAdvStep N) α P.cost _ ri.2.1 h).1
  rw [← hrc0] at hq0 hRc0
  obtain ⟨hs4, hlog4, hsz4⟩ := hRc0
  have hlog4' : LogConsistent N rc0.2.1 (rsb.2.2 ++ rcb.2.2 ++ rc0.2.2) := by
    intro p hp
    refine hlog4 p ?_
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ h')))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h'))
    · exact List.mem_append_right _ h
  obtain ⟨α, s, h1, h2⟩ := cpls_descent P hN hL hS rsb.1 rcb.1 rsb.2.2 rcb.2.2 hLsb hLcb
    (by omega) (hqgen P.cost hb4) (hqgen P.next hb5) (hqgen P.proj hb6)
    (min rc0.1 rcb.1) (min ri.1 rsb.1) rc0.2.1 rc0.2.2 rc0.1 hs4 (by omega) hlog4' hq0 hEc0
    (Nat.min_le_right _ _) rfl
  exact ⟨α, N, s, h1, h2⟩

/-- **`T¹₂(α) ⊬ CPLS(α)` (`t12_cannot_prove_relativized_cpls`):** relativized `T¹₂(α)` does not
prove the Colored `PLS` totality sentence `relCplsForm`. Otherwise `PLS^α` witnessing for
`T¹₂(α)` would turn the proof into a `PLS^α` instance solving `CPLS(α)`, contradicting
`pls_cannot_reduce_cpls_blackbox`. -/
theorem t12_cannot_prove_relativized_cpls : ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm]) := by
  rintro ⟨π⟩
  obtain ⟨P, hP⟩ := t12Alpha_general_sigma1b_witnessing_relPLS relCplsForm
    relCpls_and_logCpls_isRelSigma1b.1 π
  obtain ⟨α, N, s, hopt, hns⟩ := pls_cannot_reduce_cpls_blackbox P
  exact hns (hP α (fun _ => N) s hopt).1

/-! ### Section 2D: Black-Box `FP^O ⊊ PLS^O` (`RelIter`) & `FP^O ⊊ PLS^O ⊊ CPLS^O` -/

/-- Solution specification for `RelIter(α, N)` (`relIterForm`): `w` witnesses a fixed-size root or
non-monotone step in the `N`-bounded iteration graph induced by oracle `α`. -/
def RelIterSolution (α : Oracle) (N w : Nat) : Prop :=
  RelWitnessSat α (fun _ => N) relIterForm w

/-- Every `T¹₂(α)`-provable witness search problem is solved by a relativized `PLS` instance;
in particular `RelIter(α, N)` lies in `PLS^α`. -/
theorem relIter_in_pls_blackbox :
    ∃ P : RelPV1PLSInstance 1, ∀ (α : Oracle) (N s : Nat),
      P.IsLocalOpt α (fun _ => N) s →
      RelIterSolution α N (P.evalProj α (fun _ => N) s) := by
  rcases relIter_provable_in_t12Alpha with ⟨π⟩
  obtain ⟨P, hP⟩ := t12Alpha_general_sigma1b_witnessing_relPLS relIterForm rfl π
  exact ⟨P, fun α N s hopt => (hP α (fun _ => N) s hopt).1⟩

/-- Block-ladder pointer-chain adversary state `(table, liveTip, blockIndex)` for `RelIter`. -/
private structure IterSepState where
  -- Query-response table `(x, α(x))` committed so far.
  tbl : List (Nat × Nat)
  -- Current active tip at the end of the growing strictly increasing pointer chain.
  tip : Nat
  -- Number of tip advances made so far (indexes blocks of width `B`).
  stepIdx : Nat

private def iterSepStep (B : Nat) (st : IterSepState) (x : Nat) : Nat × IterSepState :=
  match st.tbl.find? (fun p => p.1 == x) with
  | some p => (p.2, st)
  | none =>
      if x = st.tip then
        let nxt := findFreshIn (st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B)
        (nxt, ⟨st.tbl ++ [(x, nxt)], nxt, st.stepIdx + 1⟩)
      else
        (0, ⟨st.tbl ++ [(x, 0)], st.tip, st.stepIdx⟩)

private def IterSepInv (N B : Nat) (st : IterSepState) : Prop :=
  (st.tbl.map Prod.fst).Nodup ∧
  (∀ p ∈ st.tbl, p.1 ≠ st.tip) ∧
  st.stepIdx * B ≤ st.tip ∧ st.tip < (st.stepIdx + 1) * B ∧
  st.stepIdx ≤ st.tbl.length ∧
  (st.stepIdx = 0 → st.tip = 0) ∧
  (0 < st.stepIdx → ∃ y, (0, y) ∈ st.tbl ∧ 0 < y ∧ y ≤ N) ∧
  (∀ p ∈ st.tbl, p.2 = 0 ∨
    (p.1 < p.2 ∧ p.2 ≤ N ∧ (p.2 = st.tip ∨ ∃ z, (p.2, z) ∈ st.tbl ∧ p.2 < z ∧ z ≤ N)))

private theorem iterSepStep_spec (N B : Nat) (hB : 2 ≤ B) (hNB : (B + 2) * B ≤ N)
    (st : IterSepState) (x : Nat) (hinv : IterSepInv N B st) (hbud : st.tbl.length + 1 < B) :
    let res := iterSepStep B st x
    IterSepInv N B res.2 ∧
    (∀ p ∈ st.tbl, p ∈ res.2.tbl) ∧
    (x, res.1) ∈ res.2.tbl ∧
    res.2.tbl.length ≤ st.tbl.length + 1 := by
  rcases hinv with ⟨hnd, hntip, hlo, hhi, hsi, h0tip, h0pos, hedge⟩
  dsimp only [iterSepStep]
  cases hf : st.tbl.find? (fun p => p.1 == x) with
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpq : p.1 = x := eq_of_beq (by simpa using List.find?_some hf)
      have hp : (x, p.2) ∈ st.tbl := by cases p; dsimp only at hpq; subst hpq; exact hmem
      exact ⟨⟨hnd, hntip, hlo, hhi, hsi, h0tip, h0pos, hedge⟩, fun _ h => h, hp, Nat.le_succ _⟩
  | none =>
      have hfresh : ∀ p ∈ st.tbl, p.1 ≠ x := fun p hp heq => by
        have hbf := List.find?_eq_none.mp hf p hp
        simp [heq] at hbf
      by_cases hxt : x = st.tip
      · simp only [hxt, ↓reduceIte]
        have hlenF : (st.tbl.map Prod.fst).length < (st.stepIdx + 2) * B - (st.stepIdx + 1) * B := by
          rw [List.length_map]
          have hsub : (st.stepIdx + 2) * B - (st.stepIdx + 1) * B = B := by
            have : (st.stepIdx + 2) * B = (st.stepIdx + 1) * B + B := by ring
            omega
          omega
        let nxt := findFreshIn (st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B)
        have hnxt : (st.stepIdx + 1) * B ≤ nxt ∧ nxt < (st.stepIdx + 2) * B ∧
            nxt ∉ st.tbl.map Prod.fst :=
          findFreshIn_spec (st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B) hlenF
        have hnxtPos : 0 < nxt := by
          have : 0 < (st.stepIdx + 1) * B := Nat.mul_pos (Nat.succ_pos _) (by omega)
          omega
        have hnxtN : nxt ≤ N := by
          have h1 : st.stepIdx + 2 ≤ B + 2 := by omega
          have h2 : (st.stepIdx + 2) * B ≤ (B + 2) * B := Nat.mul_le_mul_right B h1
          omega
        have hnxtGt : st.tip < nxt := by omega
        have hnd' : ((st.tbl ++ [(st.tip, nxt)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
          subst hb
          exact hntip p hp
        have hntip' : ∀ p ∈ st.tbl ++ [(st.tip, nxt)], p.1 ≠ nxt := fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · intro heq
            exact hnxt.2.2 (heq ▸ List.mem_map_of_mem (f := Prod.fst) hp1)
          · simp only [List.mem_singleton] at hp2
            subst hp2
            omega
        have h0pos' : 0 < st.stepIdx + 1 →
            ∃ y, (0, y) ∈ st.tbl ++ [(st.tip, nxt)] ∧ 0 < y ∧ y ≤ N := by
          intro _
          by_cases hs0 : st.stepIdx = 0
          · refine ⟨nxt, ?_, hnxtPos, hnxtN⟩
            rw [← h0tip hs0]
            exact List.mem_append_right _ List.mem_cons_self
          · obtain ⟨y, hy, hy0, hyN⟩ := h0pos (by omega)
            exact ⟨y, List.mem_append_left _ hy, hy0, hyN⟩
        have hedge' : ∀ p ∈ st.tbl ++ [(st.tip, nxt)], p.2 = 0 ∨
            (p.1 < p.2 ∧ p.2 ≤ N ∧
              (p.2 = nxt ∨ ∃ z, (p.2, z) ∈ st.tbl ++ [(st.tip, nxt)] ∧ p.2 < z ∧ z ≤ N)) := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rcases hedge p hp1 with h0 | ⟨hlt, hleN, htip | ⟨z, hz, hzlt, hzN⟩⟩
            · exact Or.inl h0
            · exact Or.inr ⟨hlt, hleN, Or.inr ⟨nxt,
                by rw [htip]; exact List.mem_append_right _ List.mem_cons_self,
                by omega, hnxtN⟩⟩
            · exact Or.inr ⟨hlt, hleN, Or.inr ⟨z, List.mem_append_left _ hz, hzlt, hzN⟩⟩
          · simp only [List.mem_singleton] at hp2
            subst hp2
            exact Or.inr ⟨hnxtGt, hnxtN, Or.inl rfl⟩
        refine ⟨⟨hnd', hntip', hnxt.1, hnxt.2.1,
          by simp only [List.length_append, List.length_singleton]; omega,
          (fun h => by cases h), h0pos', hedge'⟩,
          fun p hp => List.mem_append_left _ hp,
          List.mem_append_right _ List.mem_cons_self, by simp⟩
      · simp only [hxt, ↓reduceIte]
        have hnd' : ((st.tbl ++ [(x, 0)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
          subst hb
          exact hfresh p hp
        have hntip' : ∀ p ∈ st.tbl ++ [(x, 0)], p.1 ≠ st.tip := fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hntip p hp1
          · simp only [List.mem_singleton] at hp2
            subst hp2
            exact hxt
        have h0pos' : 0 < st.stepIdx →
            ∃ y, (0, y) ∈ st.tbl ++ [(x, 0)] ∧ 0 < y ∧ y ≤ N := fun h => by
          obtain ⟨y, hy, hy0, hyN⟩ := h0pos h
          exact ⟨y, List.mem_append_left _ hy, hy0, hyN⟩
        have hedge' : ∀ p ∈ st.tbl ++ [(x, 0)], p.2 = 0 ∨
            (p.1 < p.2 ∧ p.2 ≤ N ∧
              (p.2 = st.tip ∨ ∃ z, (p.2, z) ∈ st.tbl ++ [(x, 0)] ∧ p.2 < z ∧ z ≤ N)) := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rcases hedge p hp1 with h0 | ⟨hlt, hleN, htip | ⟨z, hz, hzlt, hzN⟩⟩
            · exact Or.inl h0
            · exact Or.inr ⟨hlt, hleN, Or.inl htip⟩
            · exact Or.inr ⟨hlt, hleN, Or.inr ⟨z, List.mem_append_left _ hz, hzlt, hzN⟩⟩
          · simp only [List.mem_singleton] at hp2
            subst hp2
            exact Or.inl rfl
        refine ⟨⟨hnd', hntip', hlo, hhi, by simp; omega, h0tip, h0pos', hedge'⟩,
          fun p hp => List.mem_append_left _ hp, List.mem_append_right _ List.mem_cons_self, by simp⟩

private theorem evalRelPV1Adv_iterSep_spec (N B : Nat) (hB : 2 ≤ B) (hNB : (B + 2) * B ≤ N) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (st : IterSepState),
      IterSepInv N B st →
      st.tbl.length + (evalRelPV1Adv (iterSepStep B) f xs st).2.2.length + 1 < B →
      let res := evalRelPV1Adv (iterSepStep B) f xs st
      IterSepInv N B res.2.1 ∧
      (∀ p ∈ st.tbl, p ∈ res.2.1.tbl) ∧
      (∀ p ∈ res.2.2, p ∈ res.2.1.tbl) ∧
      res.2.1.tbl.length ≤ st.tbl.length + res.2.2.length := by
  have hSeq : ∀ {m : Nat} (fs : Fin m → IterSepState → Nat × IterSepState × List (Nat × Nat)),
      (∀ j s, IterSepInv N B s → s.tbl.length + (fs j s).2.2.length + 1 < B →
        let r := fs j s
        IterSepInv N B r.2.1 ∧ (∀ p ∈ s.tbl, p ∈ r.2.1.tbl) ∧
        (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ s.tbl.length + r.2.2.length) →
      ∀ s, IterSepInv N B s → s.tbl.length + (seqRelAdv fs s).2.2.length + 1 < B →
        let r := seqRelAdv fs s
        IterSepInv N B r.2.1 ∧ (∀ p ∈ s.tbl, p ∈ r.2.1.tbl) ∧
        (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ s.tbl.length + r.2.2.length := by
    intro m
    induction m with
    | zero =>
        intro _ _ s hinv _
        exact ⟨hinv, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
          by simp only [seqRelAdv, List.length_nil, Nat.add_zero, Nat.le_refl]⟩
    | succ m' ih =>
        intro fs hfs s hinv hbud
        simp only [seqRelAdv, List.length_append] at hbud ⊢
        have h0 := hfs 0 s hinv (by omega)
        have hR := ih (fun j => fs j.succ) (fun j => hfs j.succ) (fs 0 s).2.1 h0.1 (by omega)
        refine ⟨hR.1, fun p hp => hR.2.1 p (h0.2.1 p hp), fun p hp => ?_, by omega⟩
        rcases List.mem_append.mp hp with hp0 | hpR
        · exact hR.2.1 p (h0.2.2.1 p hp0)
        · exact hR.2.2.1 p hpR
  intro k f
  induction f with
  | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB =>
      intro xs st hinv _
      exact ⟨hinv, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [evalRelPV1Adv, List.length_nil, Nat.add_zero, Nat.le_refl]⟩
  | oracle =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv, List.length_singleton] at hbud ⊢
      have h := iterSepStep_spec N B hB hNB st (xs 1) hinv (by omega)
      exact ⟨h.1, h.2.1,
        fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h.2.2.1, h.2.2.2⟩
  | comp g hs ihg ihs =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv, List.length_append] at hbud ⊢
      let r1 := seqRelAdv (fun j s => evalRelPV1Adv (iterSepStep B) (hs j) xs s) st
      have h1 := hSeq (fun j s => evalRelPV1Adv (iterSepStep B) (hs j) xs s)
        (fun j s => ihs j xs s) st hinv (by omega)
      have h2 := ihg r1.1 r1.2.1 h1.1 (by have := h1.2.2.2; dsimp only [r1] at *; omega)
      refine ⟨h2.1, fun p hp => h2.2.1 p (h1.2.1 p hp), fun p hp => ?_,
        by have := h1.2.2.2; have := h2.2.2.2; dsimp only [r1] at *; omega⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h2.2.1 p (h1.2.2.1 p hp1)
      · exact h2.2.2.1 p hp2
  | lrn base step0 step1 bound ihB ih0 ih1 ihBd =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv] at hbud ⊢
      have hgen : ∀ cur : Nat,
          st.tbl.length + (evalRelLRNAdv
            (fun s => evalRelPV1Adv (iterSepStep B) base (tailEnv xs) s)
            (fun c pr s =>
              evalRelPV1Adv (iterSepStep B) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s =>
              evalRelPV1Adv (iterSepStep B) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s =>
              evalRelPV1Adv (iterSepStep B) bound (consEnv c (tailEnv xs)) s) st cur).2.2.length +
            1 < B →
          let r := evalRelLRNAdv
            (fun s => evalRelPV1Adv (iterSepStep B) base (tailEnv xs) s)
            (fun c pr s =>
              evalRelPV1Adv (iterSepStep B) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s =>
              evalRelPV1Adv (iterSepStep B) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s =>
              evalRelPV1Adv (iterSepStep B) bound (consEnv c (tailEnv xs)) s) st cur
          IterSepInv N B r.2.1 ∧ (∀ p ∈ st.tbl, p ∈ r.2.1.tbl) ∧
          (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ st.tbl.length + r.2.2.length := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur
            cases cur with
            | zero =>
                simp only [evalRelLRNAdv] at hcur ⊢
                exact ihB (tailEnv xs) st hinv hcur
            | succ c' =>
                let prev := evalRelLRNAdv
                  (fun s => evalRelPV1Adv (iterSepStep B) base (tailEnv xs) s)
                  (fun c pr s =>
                    evalRelPV1Adv (iterSepStep B) step0
                      (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c pr s =>
                    evalRelPV1Adv (iterSepStep B) step1
                      (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c s =>
                    evalRelPV1Adv (iterSepStep B) bound (consEnv c (tailEnv xs)) s)
                  st ((c' + 1) / 2)
                simp only [evalRelLRNAdv, List.length_append] at hcur ⊢
                by_cases hmod : (c' + 1) % 2 = 0
                · simp only [hmod, ↓reduceIte] at hcur ⊢
                  have hP := ih ((c' + 1) / 2) (by omega) (by omega)
                  let s0 := evalRelPV1Adv (iterSepStep B) step0
                    (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih0 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1
                    (by have := hP.2.2.2; dsimp only [prev] at *; omega)
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) s0.2.1 hS.1
                    (by have := hP.2.2.2; have := hS.2.2.2; dsimp only [prev, s0] at *; omega)
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by
                      have := hP.2.2.2
                      have := hS.2.2.2
                      have := hBd.2.2.2
                      dsimp only [prev, s0] at *
                      omega⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
                · simp only [hmod, ↓reduceIte] at hcur ⊢
                  have hP := ih ((c' + 1) / 2) (by omega) (by omega)
                  let s1 := evalRelPV1Adv (iterSepStep B) step1
                    (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih1 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1
                    (by have := hP.2.2.2; dsimp only [prev] at *; omega)
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) s1.2.1 hS.1
                    (by have := hP.2.2.2; have := hS.2.2.2; dsimp only [prev, s1] at *; omega)
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by
                      have := hP.2.2.2
                      have := hS.2.2.2
                      have := hBd.2.2.2
                      dsimp only [prev, s1] at *
                      omega⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
      exact hgen (xs 0) hbud

/-- **Black-Box Separation `FP^O ⊊ PLS^O` (`fp_cannot_reduce_pls_blackbox`):**
`RelIter(α, N)` is solved by an explicit relativized `PLS` instance, yet no single relativized
`PV₁(α)` polynomial-time oracle function solves `RelIter(α, N)` across all `(α, N)`. -/
theorem fp_cannot_reduce_pls_blackbox :
    (∃ P : RelPV1PLSInstance 1, ∀ (α : Oracle) (N s : Nat),
      P.IsLocalOpt α (fun _ => N) s → RelIterSolution α N (P.evalProj α (fun _ => N) s)) ∧
    (∀ w : RelPV1Func 1, ∃ (α : Oracle) (N : Nat),
      ¬ RelIterSolution α N (evalRelPV1 α w (fun _ => N))) := by
  refine ⟨relIter_in_pls_blackbox, fun w => ?_⟩
  let P := relQueryPoly w
  let Q : PolyBound := (P.add (PolyBound.const 6)).mul (P.add (PolyBound.const 6))
  obtain ⟨m, _, hdom⟩ := exists_poly_lt_two_pow Q 4
  let N := 2 ^ m - 1
  have hbitN : bitLen N = m := bitLen_two_pow_sub_one m
  let B := P.eval m + 4
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hNB : (B + 2) * B ≤ N := by
    have hadd := PolyBound.le_eval_add P (PolyBound.const 6) m
    simp only [PolyBound.eval_const] at hadd
    have hmul : (B + 2) * (B + 2) ≤ Q.eval m := by
      dsimp only [Q, B]
      rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h1 : (B + 2) * B ≤ (B + 2) * (B + 2) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [N]
    omega
  let initSt : IterSepState := ⟨[], 0, 0⟩
  have hinit : IterSepInv N B initSt :=
    ⟨by simp [initSt], fun _ h => False.elim (List.not_mem_nil h), by simp [initSt],
      by simp [initSt]; omega, by simp [initSt], fun _ => rfl, fun h => by simp [initSt] at h,
      fun _ h => False.elim (List.not_mem_nil h)⟩
  let xs : Fin 1 → Nat := fun _ => N
  have hmax : maxBitLen xs ≤ m := by
    apply maxBitLen_le
    intro i
    fin_cases i
    exact le_of_eq hbitN
  let sim := evalRelPV1Adv (iterSepStep B) w xs initSt
  have hpoly := evalRelPV1Adv_poly_bitLen (iterSepStep B) w xs initSt
  have hQlen : sim.2.2.length ≤ P.eval m := Nat.le_trans hpoly.2 (P.eval_mono hmax)
  have hsim := evalRelPV1Adv_iterSep_spec N B hB2 hNB w xs initSt hinit
    (by
      have : sim.2.2.length ≤ P.eval m := hQlen
      dsimp only [sim, initSt, B] at this ⊢
      simp only [List.length_nil, Nat.zero_add]
      omega)
  let st := sim.2.1
  let u := fstNat sim.1
  rcases hsim.1 with ⟨hnd, hntip, hlo, hhi, hsi, h0tip, h0pos, hedge⟩
  have hstLen : st.tbl.length ≤ P.eval m := by
    have h1 := hsim.2.2.2
    have h2 : sim.2.2.length ≤ P.eval m := hQlen
    dsimp only [st, sim, initSt] at h1 h2 ⊢
    simp only [List.length_nil, Nat.zero_add] at h1
    omega
  have hlen1 : (u :: st.tbl.map Prod.fst).length < (st.stepIdx + 2) * B - (st.stepIdx + 1) * B := by
    simp only [List.length_cons, List.length_map]
    have hsub : (st.stepIdx + 2) * B - (st.stepIdx + 1) * B = B := by
      have : (st.stepIdx + 2) * B = (st.stepIdx + 1) * B + B := by ring
      omega
    rw [hsub]
    dsimp only [B]
    omega
  let v1 := findFreshIn (u :: st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B)
  have hv1 : (st.stepIdx + 1) * B ≤ v1 ∧ v1 < (st.stepIdx + 2) * B ∧
      v1 ∉ u :: st.tbl.map Prod.fst :=
    findFreshIn_spec (u :: st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B) hlen1
  have hv1NeU : v1 ≠ u := fun h => hv1.2.2 (by rw [h]; exact List.mem_cons_self)
  have hv1Fresh : ∀ p ∈ st.tbl, p.1 ≠ v1 := fun p hp heq =>
    hv1.2.2 (List.mem_cons_of_mem _ (by rw [← heq]; exact List.mem_map_of_mem (f := Prod.fst) hp))
  have hv1Pos : 0 < v1 := by
    have : 0 < (st.stepIdx + 1) * B := Nat.mul_pos (Nat.succ_pos _) (by omega)
    omega
  have hv1Gt : st.tip < v1 := by
    have hhi' : st.tip < (st.stepIdx + 1) * B := hhi
    omega
  have hv1N : v1 ≤ N := by
    have hsi' : st.stepIdx ≤ st.tbl.length := hsi
    have h1 : st.stepIdx + 2 ≤ B + 2 := by dsimp only [B]; omega
    have h2 : (st.stepIdx + 2) * B ≤ (B + 2) * B := Nat.mul_le_mul_right B h1
    omega
  let tbl1 := st.tbl ++ [(st.tip, v1)]
  have hnd1 : (tbl1.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    subst hb
    exact hntip p hp
  have hlen2 : (tbl1.map Prod.fst).length < (st.stepIdx + 3) * B - (st.stepIdx + 2) * B := by
    simp only [tbl1, List.length_map, List.length_append, List.length_singleton]
    have hsub : (st.stepIdx + 3) * B - (st.stepIdx + 2) * B = B := by
      have : (st.stepIdx + 3) * B = (st.stepIdx + 2) * B + B := by ring
      omega
    rw [hsub]
    dsimp only [B]
    omega
  let v2 := findFreshIn (tbl1.map Prod.fst) ((st.stepIdx + 2) * B) ((st.stepIdx + 3) * B)
  have hv2 : (st.stepIdx + 2) * B ≤ v2 ∧ v2 < (st.stepIdx + 3) * B ∧
      v2 ∉ tbl1.map Prod.fst :=
    findFreshIn_spec (tbl1.map Prod.fst) ((st.stepIdx + 2) * B) ((st.stepIdx + 3) * B) hlen2
  have hv2Gt : v1 < v2 := by omega
  have hv2N : v2 ≤ N := by
    have hsi' : st.stepIdx ≤ st.tbl.length := hsi
    have h1 : st.stepIdx + 3 ≤ B + 2 := by dsimp only [B]; omega
    have h2 : (st.stepIdx + 3) * B ≤ (B + 2) * B := Nat.mul_le_mul_right B h1
    omega
  let tblF := tbl1 ++ [(v1, v2)]
  have hndF : (tblF.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd1, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    subst hb
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact hv1Fresh p hp1
    · simp only [List.mem_singleton] at hp2
      subst hp2
      omega
  have hsubF : ∀ p ∈ st.tbl, p ∈ tblF := fun p hp =>
    List.mem_append_left _ (List.mem_append_left _ hp)
  have hag : ∀ p ∈ sim.2.2, assocOracle tblF p.1 = p.2 := fun p hp =>
    assocOracle_eq_of_mem_nodup tblF hndF (hsubF p (hsim.2.2.1 p hp))
  have heval : evalRelPV1 (assocOracle tblF) w xs = sim.1 :=
    (evalRelPV1Adv_eq_of_agree (iterSepStep B) (assocOracle tblF) w xs initSt hag).1
  refine ⟨assocOracle tblF, N, fun hsol => ?_⟩
  unfold RelIterSolution relIterForm relIterFormAt at hsol
  dsimp only [RelWitnessSat] at hsol
  have hsat := hsol.2
  change RelWitnessSat (assocOracle tblF)
    (consEnv (fstNat (evalRelPV1 (assocOracle tblF) w xs)) xs) relIterBody _ at hsat
  rw [heval] at hsat
  unfold relIterBody relIterBodyAt at hsat
  simp only [RelWitnessSat, IsRelSigma0b, Bool.and_self, ite_true] at hsat
  change RelSat (assocOracle tblF) (consEnv u xs) (relIterBodyAt (.var 1) (.var 0)) at hsat
  have h0e : consEnv u xs 0 = u := consEnv_zero u xs
  have h1e : consEnv u xs 1 = N := by
    show consEnv u xs (Fin.succ 0) = N
    rw [PV1BoundedArithmetic.consEnv_succ]
  simp only [RelSat, relIterBodyAt, relIterPtr, evalRelTerm_oracle, evalRelTerm_zero,
    evalRelTerm_succ, evalRelTerm, h0e, h1e] at hsat
  rcases hsat with h0z | ⟨hstep, hdrop⟩
  · by_cases hs0 : st.stepIdx = 0
    · have h0v1 : (0, v1) ∈ tblF := by
        rw [← h0tip hs0]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      have ha0 : assocOracle tblF 0 = v1 := assocOracle_eq_of_mem_nodup tblF hndF h0v1
      rw [ha0, natMin_eq_left hv1N] at h0z
      omega
    · obtain ⟨y, hy, hy0, hyN⟩ := h0pos (by dsimp only [st, sim] at hs0; omega)
      have ha0 : assocOracle tblF 0 = y := assocOracle_eq_of_mem_nodup tblF hndF (hsubF _ hy)
      rw [ha0, natMin_eq_left hyN] at h0z
      omega
  · cases hf : tblF.find? (fun p => p.1 == u) with
    | none =>
        have hau : assocOracle tblF u = 0 := by simp [assocOracle, hf]
        rw [hau] at hstep
        simp at hstep
    | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpq : p.1 = u := eq_of_beq (by simpa using List.find?_some hf)
        have hau : assocOracle tblF u = p.2 := by
          have : (u, p.2) ∈ tblF := by cases p; dsimp only at hpq; subst hpq; exact hmem
          exact assocOracle_eq_of_mem_nodup tblF hndF this
        rw [hau] at hstep hdrop
        rcases List.mem_append.mp hmem with h1 | h2
        · rcases List.mem_append.mp h1 with hst | htipM
          · rcases hedge p hst with hp0 | ⟨_, hpN, hptip | ⟨z, hz, hzlt, hzN⟩⟩
            · rw [hp0] at hstep
              simp at hstep
            · have hav : assocOracle tblF p.2 = v1 := by
                rw [hptip]
                exact assocOracle_eq_of_mem_nodup tblF hndF
                  (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
              rw [natMin_eq_left hpN, hav, natMin_eq_left hv1N] at hdrop
              dsimp only [st, sim] at hv1Gt
              omega
            · have haz : assocOracle tblF p.2 = z :=
                assocOracle_eq_of_mem_nodup tblF hndF (hsubF _ hz)
              rw [natMin_eq_left hpN, haz, natMin_eq_left hzN] at hdrop
              omega
          · simp only [List.mem_singleton] at htipM
            subst htipM
            have hav2 : assocOracle tblF v1 = v2 :=
              assocOracle_eq_of_mem_nodup tblF hndF (List.mem_append_right _ List.mem_cons_self)
            rw [natMin_eq_left hv1N, hav2, natMin_eq_left hv2N] at hdrop
            omega
        · simp only [List.mem_singleton] at h2
          subst h2
          exact hv1NeU hpq

/-- **Relativized `TFNP` Strict Separation Chain `FP^O ⊊ PLS^O ⊊ CPLS^O`
(`relativized_tfnp_fp_pls_cpls_strict_chain`):**
1. Every `FP^α` function `f : RelPV1Func 1` lifts to a `0`-step `PLS^α` instance (`relPlsOfFunc f`),
   and every `PLS^α` instance admits a local optimum (`relPls_has_local_opt`).
2. `FP^O ⊊ PLS^O`: `RelIter(α, N)` is solved by a `RelPV1PLSInstance 1`, yet refuted for every
   `RelPV1Func 1`.
3. `PLS^O ⊊ CPLS^O`: `CPLS(α, N)` is provable in `T²₂(α)` (hence in `CPLS^O`), yet refuted for
   every `RelPV1PLSInstance 1` (and hence unprovable in `T¹₂(α)`). -/
theorem relativized_tfnp_fp_pls_cpls_strict_chain :
    ((∀ (f : RelPV1Func 1) (α : Oracle) (xs : Fin 1 → Nat) (s : Nat),
        (relPlsOfFunc f).evalProj α xs s = evalRelPV1 α f xs) ∧
      (∀ (P : RelPV1PLSInstance 1) (α : Oracle) (xs : Fin 1 → Nat),
        ∃ s : Nat, P.IsLocalOpt α xs s)) ∧
    ((∃ P : RelPV1PLSInstance 1, ∀ (α : Oracle) (N s : Nat),
        P.IsLocalOpt α (fun _ => N) s → RelIterSolution α N (P.evalProj α (fun _ => N) s)) ∧
      (∀ w : RelPV1Func 1, ∃ (α : Oracle) (N : Nat),
        ¬ RelIterSolution α N (evalRelPV1 α w (fun _ => N)))) ∧
    (Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
      (∀ P : RelPV1PLSInstance 1, ∃ (α : Oracle) (N s : Nat),
        P.IsLocalOpt α (fun _ => N) s ∧ ¬ RelCplsSolution α N (P.evalProj α (fun _ => N) s)) ∧
      ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm])) :=
  ⟨⟨eval_relPlsOfFunc_proj, fun P α xs => relPls_has_local_opt P α xs⟩,
   fp_cannot_reduce_pls_blackbox,
   ⟨t22_proves_relativized_cpls, pls_cannot_reduce_cpls_blackbox, t12_cannot_prove_relativized_cpls⟩⟩

/-! ## Section 3: Five-Level Relativized Bounded-Arithmetic Chain & Collapse Bridge -/

/-- **Relativized Second-Level Strict Separation `T¹₂(α) ⊊ T²₂(α)` (`t12Alpha_strictly_below_t22Alpha`):**
`T¹₂(α)` embeds into `T²₂(α)` via `S²₂(α)`, while `T²₂(α)` proves `CPLS(α)` and `T¹₂(α)` does not. -/
theorem t12Alpha_strictly_below_t22Alpha :
    (∀ {ctx Γ Δ}, Nonempty (T12AlphaProof ctx Γ Δ) → Nonempty (RelT22AlphaProof ctx Γ Δ)) ∧
    Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
    ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm]) :=
  ⟨fun ⟨π⟩ => ⟨s22Alpha_to_t22Alpha (t12Alpha_to_s22Alpha π)⟩,
   t22_proves_relativized_cpls,
   t12_cannot_prove_relativized_cpls⟩

/-- **Unrelativized KST Collapse Bridge (`t12_eq_t22_sigma1b_implies_cpls_in_pls`):**
If every `T²₂`-provable `Σ₁ᵇ` formula is provable in `T¹₂` (`∀Σ₁ᵇ(T²₂) ⊆ ∀Σ₁ᵇ(T¹₂)`), then
every polynomial-time `CPLS` instance collapses constructively to a pure `PLS` instance
(`OraclePLSInstance 0`). -/
theorem t12_eq_t22_sigma1b_implies_cpls_in_pls :
    (∀ {ctx : Nat} {ψ : BussForm ctx},
      IsSigma1b ψ = true →
      PNP.BoundedArithHierarchyCore.Ti2Proof 2 [] [ψ] →
      PNP.BoundedArithHierarchyCore.Ti2Proof 1 [] [ψ]) →
    ∀ {ctx : Nat} (I : PNP.ColoredPLSAndT22Core.PV1CPLSInstance ctx),
      ∃ P : PNP.BoundedArithHierarchyCore.OraclePLSInstance 0 ctx,
        ∀ (ρ : Fin ctx → Nat) (s : Nat), P.IsLocalOpt ρ s →
          I.IsSolution ρ (PNP.BoundedArithHierarchyCore.evalOPV1_i P.proj (consEnv s ρ)) :=
  PNP.T22WitnessingCPLS.s22_vs_t22_buss_boundary.2.2

/-- **Five-Level Strict Relativized Bounded-Arithmetic Hierarchy
(`five_level_relativized_ba_strict_chain`):**
Unconditionally establishes `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊊ T²₂(α)` with the intermediate
second-level calculus `T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)` (`S²₂(α) ⊢ LogCPLS(α)`):
1. `V⁰(α) ⊊ PV₁(α)` via `PARITY ∈ PV₁(α)` and `PARITY ∉ AC⁰[3]`.
2. `PV₁(α) ⊊ S¹₂(α)` (`∀Σ₁ᵇ(α)`-conservative, strict on `∀Σ₂ᵇ(α)` `MaxRow(α)`).
3. `S¹₂(α) ⊊ T¹₂(α)` (strict on `∀Σ₁ᵇ(α)` `RelIter(α)`).
4. `T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)` with `S²₂(α) ⊢ LogCPLS(α)`.
5. `T¹₂(α) ⊊ T²₂(α)` (strict on `∀Σ₁ᵇ(α)` `CPLS(α)`, `PLS^O ⊊ CPLS^O`). -/
theorem five_level_relativized_ba_strict_chain :
    -- (1) `V⁰(α) ⊊ PV₁(α)` via `PARITY ∉ AC⁰[3]`
    ((∀ (α : Oracle) (x : List Bool),
        evalRelPV1 α parityNatFunc (fun _ => encodeWordParity x) =
          if PNP.AC0ParityLowerBound.parityWord x then 1 else 0) ∧
      (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = PNP.AC0ParityLowerBound.parityWord x))) ∧
    -- (2) `PV₁(α) ⊊ S¹₂(α)` (`∀Σ₁ᵇ(α)`-conservative, strict on `∀Σ₂ᵇ(α)` `MaxRow(α)`)
    ((∀ {ctx Γ Δ}, Nonempty (PV1AlphaSeqProof ctx Γ Δ) → Nonempty (S12AlphaProof ctx Γ Δ)) ∧
      (∀ {ctx} (t : RelPV1Term ctx) (θ : RelBussForm (ctx + 1)),
        IsRelSigma1b θ = true → S12AlphaProof ctx [] [.exB t θ] →
        ∃ w : RelPV1Func ctx, ∀ α ρ,
          evalRelPV1 α w ρ ≤ evalRelTerm α ρ t ∧ RelSat α (consEnv (evalRelPV1 α w ρ) ρ) θ) ∧
      Nonempty (S12AlphaProof 1 [] [maxRowForm]) ∧
      ¬ Nonempty (PV1AlphaSeqProof 1 [] [maxRowForm])) ∧
    -- (3) `S¹₂(α) ⊊ T¹₂(α)` (strict on `∀Σ₁ᵇ(α)` `RelIter(α)`)
    ((∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (T12AlphaProof ctx Γ Δ)) ∧
      Nonempty (T12AlphaProof 1 [] [relIterForm]) ∧
      ¬ Nonempty (S12AlphaProof 1 [] [relIterForm])) ∧
    -- (4) `T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)` and `S²₂(α) ⊢ LogCPLS(α)`
    ((∀ {ctx Γ Δ}, Nonempty (T12AlphaProof ctx Γ Δ) → Nonempty (RelS22AlphaProof ctx Γ Δ)) ∧
      (∀ {ctx Γ Δ}, Nonempty (RelS22AlphaProof ctx Γ Δ) → Nonempty (RelT22AlphaProof ctx Γ Δ)) ∧
      Nonempty (RelS22AlphaProof 1 [] [relLogCplsForm])) ∧
    -- (5) `T¹₂(α) ⊊ T²₂(α)` (strict on `∀Σ₁ᵇ(α)` `CPLS(α)`)
    ((∀ {ctx Γ Δ}, Nonempty (T12AlphaProof ctx Γ Δ) → Nonempty (RelT22AlphaProof ctx Γ Δ)) ∧
      Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
      ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm])) :=
  ⟨v0_strictly_below_pv1_parity,
   pv1Alpha_strictly_below_s12Alpha,
   s12Alpha_strictly_below_t12Alpha,
   ⟨fun ⟨π⟩ => ⟨t12Alpha_to_s22Alpha π⟩,
    fun ⟨π⟩ => ⟨s22Alpha_to_t22Alpha π⟩,
    s22_proves_relativized_logCpls⟩,
   t12Alpha_strictly_below_t22Alpha⟩

end PNP.RelativizedT12VsT22Separation
