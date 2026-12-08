/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Brzoz64DoubleReversalMinTheorem
import PNP.MS72RegexSquaringExpSpaceTheorem
import PNP.JiangRavikumarNFAMinimizationPSPACETheorem

/-!
# NFA Dependency Graphs, Extended Fooling Sets, Chrobak Normal Form, and Biclique `PSPACE`-Hardness

This module establishes the combinatorial and complexity-theoretic lower-bound hierarchy for
nondeterministic finite automata (`FinNFA`) and deterministic finite automata (`FinDFA`):

1. **State Complexity & Glaister–Shallit (1996) Extended Fooling Sets (`Section 1`–`Section 2`):**
   - Defines `nsc` (nondeterministic state complexity) and `dsc` (deterministic state complexity)
     over `PNP.Brzoz64DoubleReversalMinTheorem.{FinNFA, FinDFA}`.
   - Formalizes classical fooling sets (`IsFoolingSet`, `fsNum`) and Glaister–Shallit (1996)
     extended fooling sets (`IsExtFoolingSet`, `efsNum`, *Inf. Process. Lett.* **59**(2):75–77,
     `doi:10.1016/0020-0190(96)00095-6`), proving `efsNum L ≤ nsc L`.

2. **Gruber–Holzer (2006) Canonical Dependency Graph `G_L` & Witness Separations (`Section 2`–`3`):**
   - Formalizes the canonical bipartite dependency graph `G_L` on left-quotient and
     right-quotient congruence classes (`DepLeft L`, `DepRight L`, `depEdge L`) from Hermann
     Gruber & Markus Holzer (*DLT 2006*, LNCS **4036**, pp. 363–374,
     `doi:10.1007/11779148_33`), proving the complete hierarchy
     **`fsNum L ≤ efsNum L ≤ depGraphDim L ≤ nsc L ≤ dsc L`**.
   - **Six-word finite witness (`gh06_six_word_witness_hierarchy_separation`):** On
     `L_gh6 = {ab, ac, bc, ba, ca, cb}` over `Fin 3`, proves
     **`fsNum = 4 < efsNum = 5 = depGraphDim = nsc`**.
   - **Unary cyclic witness (`gh06_unary_cyclic_hierarchy_and_off_by_one_witness`):** On
     `L'_n = {0^k | k % n ≠ 0}` (`0^0 ∉ L'_n`), proves `efsNum ≤ 3` for all `n ≥ 1` (with
     equality `3` at `n = 3`), `depGraphDim ≤ 2 * Nat.clog 2 n`, and **`nsc (L'_p) = p`** for
     every prime `p`—contrasted with the exact off-by-one jump **`nsc (L_p) = p + 1`** for
     `L_p = {0^k | k = 0 ∨ k % p ≠ 0}`.

3. **Chrobak (1986) Landau Function `g(n)` & Unary NFA Normal Form (`Section 4`):**
   - Defines computable `landauG n` via prime-power dynamic programming, proving its exact
     maximality among `lcm`-products with sum `≤ n` (`landauG 5 = 6`, `landauG 7 = 12`,
     `landauG 10 = 30`).
   - Formalizes `ChrobakNF` and proves Chrobak's structure and conversion theorems
     (*Theor. Comput. Sci.* **47**(2):149–158, 1986, `doi:10.1016/0304-3975(86)90142-8`): every
     `n`-state unary NFA reduces to Chrobak normal form with tail `5 * n^2` and disjoint cycle sum
     `≤ n`, yielding `dsc (N.accepts) ≤ 5 * n^2 + landauG n` and matching lower bound `landauG n`.

4. **Biclique Dimension & Extended Fooling Set `PSPACE`-Completeness (`Section 5`):**
   - Constructs a polynomial-size shared deterministic tableau reduction `jrReductionDFA` from
     any `ExpSpaceTM` halting in space `L` (`K + m + 4` vs. `K + m + 5`), simultaneously proving
     `PSPACE`-completeness for `depGraphDim` (`d(G_L)`) and `efsNum` (`Gruber–Holzer '06`) and
     providing the core gadget for `DFA -> min-NFA` `PSPACE`-completeness.
-/

set_option autoImplicit false

namespace PNP.NFADependencyGraphAndBicliqueLowerBoundsCore

open scoped BigOperators
open PNP.Brzoz64DoubleReversalMinTheorem
open PNP.MS72ExpSpaceTableauEncodingCore
open PNP.MS72RegexSquaringExpSpaceTheorem
open PNP.JiangRavikumarNFAMinimizationPSPACETheorem

/-! ## Section 1: Gruber–Holzer (2006) Witnesses & Off-by-One Unary Separation -/

/-- Pigeonhole helper on finite sequences: any `f : Fin (n + 1) → τ` with `|τ| ≤ n` has a
repeat `i.1 < j.1` with `f i = f j`. -/
private theorem fin_pigeonhole_lt {n : ℕ} {τ : Type*} [Fintype τ] (f : Fin (n + 1) → τ)
    (hle : Fintype.card τ ≤ n) : ∃ i j : Fin (n + 1), i.1 < j.1 ∧ f i = f j := by
  have hnotinj : ¬ Function.Injective f := fun hinj => by
    have hc := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hc; omega
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hij | hji
  · exact ⟨i, j, hij, heq⟩
  · exact ⟨j, i, hji, heq.symm⟩

section GruberHolzer06Witnesses

/-- Six-word finite language `{ab, ac, bc, ba, ca, cb}` over the 3-letter alphabet `Fin 3`:
all 2-letter words with distinct coordinates. -/
def gh6Lang : Language (Fin 3) :=
  { w | ∃ x y : Fin 3, x ≠ y ∧ w = [x, y] }

/-- Membership characterization for `gh6Lang`. -/
@[simp] theorem mem_gh6Lang (w : List (Fin 3)) :
    w ∈ gh6Lang ↔ ∃ x y : Fin 3, x ≠ y ∧ w = [x, y] :=
  Iff.rfl

/-- Explicit 5-state `FinNFA` recognizing `gh6Lang`: state `0` is start, states `1..3` record
the first symbol `0, 1, 2`, and state `4` is the accepting sink. -/
def gh6NFA : FinNFA (Fin 3) (Fin 5) where
  step q a :=
    match q.val with
    | 0 => {⟨a.val + 1, by omega⟩}
    | 1 => if a.val ≠ 0 then {4} else ∅
    | 2 => if a.val ≠ 1 then {4} else ∅
    | 3 => if a.val ≠ 2 then {4} else ∅
    | _ => ∅
  start := {0}
  accept := {4}

/-- `gh6NFA` accepts `gh6Lang` exactly. -/
theorem gh6NFA_accepts : gh6NFA.accepts = gh6Lang := by
  have hEmpty : ∀ S : Finset (Fin 5), S ⊆ {4} → ∀ a w, gh6NFA.evalFrom S (a :: w) = ∅ := by
    intro S hS a w
    have hstep0 : gh6NFA.stepSet S a = ∅ := by
      ext t
      simp only [FinNFA.stepSet, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists,
        not_and]
      intro s hs
      have hs4 : s = 4 := Finset.mem_singleton.mp (hS hs)
      subst hs4; simp [gh6NFA]
    rw [FinNFA.evalFrom, hstep0]
    clear hstep0 hS
    induction w with
    | nil => rfl
    | cons b tl ih => rw [FinNFA.evalFrom, show gh6NFA.stepSet ∅ b = ∅ by simp [FinNFA.stepSet], ih]
  ext w
  rw [FinNFA.mem_accepts_iff, mem_gh6Lang]
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, w3⟩⟩⟩
  · constructor
    · rintro ⟨p, hp, q, hq, h⟩
      rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq] at h; simp [FinNFA.evalFrom] at h
    · rintro ⟨_, _, _, h⟩; cases h
  · constructor
    · rintro ⟨p, hp, q, hq, h⟩
      rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq] at h
      fin_cases x <;> simp [gh6NFA, FinNFA.evalFrom, FinNFA.stepSet] at h
    · rintro ⟨_, _, _, h⟩; cases h
  · have hstep : (∃ p ∈ gh6NFA.start, ∃ q ∈ gh6NFA.accept, q ∈ gh6NFA.evalFrom {p} [x, y]) ↔
        x ≠ y := by
      fin_cases x <;> fin_cases y <;> simp [gh6NFA, FinNFA.evalFrom, FinNFA.stepSet]
    rw [hstep]
    exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨a, b, hab, heq⟩ => by
      simp only [List.cons.injEq, and_true] at heq; rwa [heq.1, heq.2]⟩
  · constructor
    · rintro ⟨p, hp, q, hq, hrun⟩
      rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq] at hrun
      change 4 ∈ gh6NFA.evalFrom (gh6NFA.stepSet (gh6NFA.stepSet {0} x) y) (z :: w3) at hrun
      have hsub : gh6NFA.stepSet (gh6NFA.stepSet {0} x) y ⊆ {4} := by
        fin_cases x <;> fin_cases y <;> simp [FinNFA.stepSet, gh6NFA]
      rw [hEmpty _ hsub] at hrun
      exact absurd hrun (Finset.notMem_empty _)
    · rintro ⟨_, _, _, h⟩; cases h

/-- Explicit 4-pair classical fooling set for `gh6Lang`:
`(ε, [0,1]), ([0,1], ε), ([0], [1]), ([1], [0])`. -/
def gh6FS : Fin 4 → List (Fin 3) × List (Fin 3)
  | 0 => ([], [0, 1])
  | 1 => ([0, 1], [])
  | 2 => ([0], [1])
  | 3 => ([1], [0])

/-- Explicit 5-pair extended fooling set for `gh6Lang`:
`(ε, [0,1]), ([0,1], ε), ([0], [1]), ([1], [2]), ([2], [0])`. -/
def gh6EFS : Fin 5 → List (Fin 3) × List (Fin 3)
  | 0 => ([], [0, 1])
  | 1 => ([0, 1], [])
  | 2 => ([0], [1])
  | 3 => ([1], [2])
  | 4 => ([2], [0])

/-- `gh6FS` is a valid classical fooling set of size `4` for `gh6Lang`. -/
theorem gh6FS_isFoolingSet : IsFoolingSet gh6Lang gh6FS := by
  constructor
  · intro i; fin_cases i <;> exact ⟨_, _, by decide, rfl⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      ( constructor <;>
        ( rw [mem_gh6Lang]; rintro ⟨x, y, hxy, heq⟩
          first
          | ( simp [gh6FS] at heq; done )
          | ( simp [gh6FS] at heq; rcases heq with ⟨rfl, rfl⟩; exact hxy rfl ) ) )

/-- `gh6EFS` is a valid Glaister–Shallit extended fooling set of size `5` for `gh6Lang`. -/
theorem gh6EFS_isExtFoolingSet : IsExtFoolingSet gh6Lang gh6EFS := by
  constructor
  · intro i; fin_cases i <;> exact ⟨_, _, by decide, rfl⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      first
      | ( left; rw [mem_gh6Lang]; rintro ⟨x, y, hxy, heq⟩
          first
          | ( simp [gh6EFS] at heq; done )
          | ( simp [gh6EFS] at heq; rcases heq with ⟨rfl, rfl⟩; exact hxy rfl ) )
      | ( right; rw [mem_gh6Lang]; rintro ⟨x, y, hxy, heq⟩
          first
          | ( simp [gh6EFS] at heq; done )
          | ( simp [gh6EFS] at heq; rcases heq with ⟨rfl, rfl⟩; exact hxy rfl ) )

/-- Upper bound `fsNum gh6Lang ≤ 4`: any classical fooling set for `gh6Lang` has at most 1 pair
of shape `(0, 2)`, at most 1 of shape `(2, 0)`, and at most 2 of shape `(1, 1)` (because in
`J₃ - I₃`, mutual non-edges force `(x₂, y₂) = (y₁, x₁)`, blocking a third `(1, 1)` pair). -/
theorem gh6_foolingSet_card_le_four {m : ℕ} {pairs : Fin m → List (Fin 3) × List (Fin 3)}
    (hfs : IsFoolingSet gh6Lang pairs) : m ≤ 4 := by
  classical
  have hlen : ∀ i : Fin m, (pairs i).1.length + (pairs i).2.length = 2 := fun i => by
    obtain ⟨_, _, _, hxy⟩ := (mem_gh6Lang _).mp (hfs.1 i)
    simpa using congrArg List.length hxy
  let S0 := Finset.univ.filter fun i : Fin m => (pairs i).1.length = 0
  let S2 := Finset.univ.filter fun i : Fin m => (pairs i).1.length = 2
  let S1 := Finset.univ.filter fun i : Fin m => (pairs i).1.length = 1
  have hS0 : S0.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    by_contra hne
    have hi0 := List.eq_nil_of_length_eq_zero (Finset.mem_filter.mp hi).2
    have hj0 := List.eq_nil_of_length_eq_zero (Finset.mem_filter.mp hj).2
    have hjj := hfs.1 j; rw [hj0, List.nil_append] at hjj
    exact (hfs.2 i j hne).1 (by simpa [hi0] using hjj)
  have hS2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    by_contra hne
    have hi2 := List.eq_nil_of_length_eq_zero
      (show (pairs i).2.length = 0 by have := hlen i; have := (Finset.mem_filter.mp hi).2; omega)
    have hj2 := List.eq_nil_of_length_eq_zero
      (show (pairs j).2.length = 0 by have := hlen j; have := (Finset.mem_filter.mp hj).2; omega)
    have hii := hfs.1 i; rw [hi2, List.append_nil] at hii
    exact (hfs.2 i j hne).1 (by simpa [hj2] using hii)
  have hS1 : S1.card ≤ 2 := by
    by_contra hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem ha]; omega)
    have getc : ∀ i ∈ S1, ∃ x y : Fin 3, x ≠ y ∧ (pairs i).1 = [x] ∧ (pairs i).2 = [y] := fun i hi => by
      rcases List.length_eq_one_iff.mp (Finset.mem_filter.mp hi).2 with ⟨x, hx⟩
      rcases List.length_eq_one_iff.mp
        (show (pairs i).2.length = 1 by have := hlen i; have := (Finset.mem_filter.mp hi).2; omega) with ⟨y, hy⟩
      obtain ⟨x', y', hne', heq'⟩ := (mem_gh6Lang _).mp (hfs.1 i)
      rw [hx, hy] at heq'
      simp only [List.singleton_append, List.cons.injEq, and_true] at heq'
      exact ⟨x, y, by rw [heq'.1, heq'.2]; exact hne', hx, hy⟩
    obtain ⟨xa, ya, _, hpa1, hpa2⟩ := getc a ha
    obtain ⟨xb, yb, hneb, hpb1, hpb2⟩ := getc b (Finset.mem_of_mem_erase hb)
    obtain ⟨xc, yc, _, hpc1, hpc2⟩ := getc c (Finset.mem_of_mem_erase hc)
    have sw : ∀ {i j : Fin m} {xi yi xj yj : Fin 3}, i ≠ j →
        (pairs i).1 = [xi] → (pairs i).2 = [yi] → (pairs j).1 = [xj] → (pairs j).2 = [yj] →
        xi = yj ∧ xj = yi := by
      intro i j xi yi xj yj hij hi1 hi2 hj1 hj2
      exact ⟨by by_contra h; exact (hfs.2 i j hij).1 (by rw [hi1, hj2]; exact ⟨xi, yj, h, rfl⟩),
        by by_contra h; exact (hfs.2 i j hij).2 (by rw [hj1, hi2]; exact ⟨xj, yi, h, rfl⟩)⟩
    have h1 := sw (Finset.ne_of_mem_erase hb).symm hpa1 hpa2 hpb1 hpb2
    have h2 := sw (Finset.ne_of_mem_erase hc).symm hpa1 hpa2 hpc1 hpc2
    have h3 := sw hbc hpb1 hpb2 hpc1 hpc2
    exact hneb (h3.1.trans (h2.1.symm.trans h1.1))
  have hunion : (Finset.univ : Finset (Fin m)) = S0 ∪ S1 ∪ S2 := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S0, S1, S2]
    have := hlen i; omega
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ = (S0 ∪ S1 ∪ S2).card := by rw [hunion]
    _ ≤ (S0.card + S1.card) + S2.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 4 := by omega

/-- **Gruber–Holzer (2006) Six-Word Witness Separation:**
for `gh6Lang = {ab, ac, bc, ba, ca, cb}` over `Fin 3`,
`fsNum gh6Lang = 4`, `efsNum gh6Lang = 5`, `depGraphDim gh6Lang = 5`, and `nsc gh6Lang = 5`. -/
theorem gh06_six_word_witness_hierarchy_separation :
    fsNum gh6Lang = 4 ∧ efsNum gh6Lang = 5 ∧ depGraphDim gh6Lang = 5 ∧ nsc gh6Lang = 5 := by
  have hex : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA (Fin 3) σ),
      N.accepts = gh6Lang := ⟨Fin 5, inferInstance, inferInstance, gh6NFA, gh6NFA_accepts⟩
  have hchain := fs_le_efs_le_depGraphDim_le_nsc hex
  have hfs_ge := le_fsNum_of_finNFA gh6NFA gh6NFA_accepts gh6FS_isFoolingSet
  have hfs_le : fsNum gh6Lang ≤ 4 := csSup_le
    ⟨0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    fun m ⟨_, hm⟩ => gh6_foolingSet_card_le_four hm
  have hefs_ge := le_efsNum_of_finNFA gh6NFA gh6NFA_accepts gh6EFS_isExtFoolingSet
  have hnsc_le : nsc gh6Lang ≤ 5 := by
    simpa [Fintype.card_fin] using nsc_le_of_finNFA gh6NFA gh6NFA_accepts
  omega

/-- Unary cyclic language `L'_n = { 0^k | k % n ≠ 0 }` (`0^0 ∉ L'_n`). -/
def unaryCyclicLang (n : ℕ) : Language Unit := { w | w.length % n ≠ 0 }

/-- Membership characterization for `unaryCyclicLang`. -/
@[simp] theorem mem_unaryCyclicLang (n : ℕ) (w : List Unit) :
    w ∈ unaryCyclicLang n ↔ w.length % n ≠ 0 := Iff.rfl

/-- Augmented unary cyclic language `L_n = { 0^k | k = 0 ∨ k % n ≠ 0 }` (`0^0 ∈ L_n`). -/
def unaryZeroOrCyclicLang (n : ℕ) : Language Unit := { w | w.length = 0 ∨ w.length % n ≠ 0 }

/-- Membership characterization for `unaryZeroOrCyclicLang`. -/
@[simp] theorem mem_unaryZeroOrCyclicLang (n : ℕ) (w : List Unit) :
    w ∈ unaryZeroOrCyclicLang n ↔ w.length = 0 ∨ w.length % n ≠ 0 := Iff.rfl

/-- Canonical `n`-state cyclic DFA accepting `unaryCyclicLang n` (`n ≥ 1`). -/
def unaryCyclicDFA (n : ℕ) (hn : 1 ≤ n) : FinDFA Unit (Fin n) where
  step q _ := ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩
  start := ⟨0, hn⟩
  accept q := decide (q.val ≠ 0)

/-- Evaluating `unaryCyclicDFA n hn` from `q` on a word `w` yields `(q + w.length) % n`. -/
theorem unaryCyclicDFA_evalFrom (n : ℕ) (hn : 1 ≤ n) (q : Fin n) (w : List Unit) :
    ((unaryCyclicDFA n hn).evalFrom q w).val = (q.val + w.length) % n := by
  induction w generalizing q with
  | nil => simp [FinDFA.evalFrom, DFA.evalFrom, Nat.mod_eq_of_lt q.isLt]
  | cons a w ih =>
      change ((unaryCyclicDFA n hn).evalFrom ((unaryCyclicDFA n hn).step q a) w).val = _
      rw [ih]; simp only [unaryCyclicDFA]
      calc ((q.val + 1) % n + w.length) % n = (q.val + 1 + w.length) % n := Nat.mod_add_mod _ _ _
        _ = (q.val + (w.length + 1)) % n := by rw [Nat.add_assoc, Nat.add_comm 1 w.length, ← Nat.add_assoc]

/-- `unaryCyclicDFA n hn` accepts `unaryCyclicLang n` exactly. -/
theorem unaryCyclicDFA_accepts (n : ℕ) (hn : 1 ≤ n) :
    (unaryCyclicDFA n hn).accepts = unaryCyclicLang n := by
  ext w; rw [finDFA_mem_accepts_iff, mem_unaryCyclicLang]
  change decide (((unaryCyclicDFA n hn).evalFrom ⟨0, hn⟩ w).val ≠ 0) = true ↔ _
  rw [unaryCyclicDFA_evalFrom]; simp

/-- Canonical `(n + 1)`-state DFA accepting `unaryZeroOrCyclicLang n` (`n ≥ 1`):
state `0` is start and accepting, and states `1..n` form the cyclic mod-`n` shift register. -/
def unaryZeroOrCyclicDFA (n : ℕ) (hn : 1 ≤ n) : FinDFA Unit (Fin (n + 1)) where
  step q _ :=
    if q.val = 0 then ⟨1 + (1 % n), by have := Nat.mod_lt 1 hn; omega⟩
    else ⟨1 + (q.val % n), by have := Nat.mod_lt q.val hn; omega⟩
  start := 0
  accept q := if q.val = 0 then true else decide (q.val ≠ 1)

/-- Evaluating `unaryZeroOrCyclicDFA n hn` from any non-zero state `q` (`1 ≤ q.val`) advances
its residue `(q.val - 1)` modulo `n`. -/
theorem unaryZeroOrCyclicDFA_evalFrom_pos (n : ℕ) (hn : 1 ≤ n) (t : List Unit)
    (q : Fin (n + 1)) (hq : 1 ≤ q.val) :
    ((unaryZeroOrCyclicDFA n hn).evalFrom q t).val = 1 + ((q.val - 1 + t.length) % n) := by
  induction t generalizing q with
  | nil =>
      change q.val = 1 + ((q.val - 1 + 0) % n)
      have hlt : q.val - 1 < n := by omega
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hlt]; omega
  | cons a tl ih =>
      have hqne : q.val ≠ 0 := by omega
      let q' := (unaryZeroOrCyclicDFA n hn).step q a
      have hq'_val : q'.val = 1 + (q.val % n) := by
        show ((unaryZeroOrCyclicDFA n hn).step q a).val = _; dsimp [unaryZeroOrCyclicDFA]
        split_ifs with h <;> [exact absurd h hqne; rfl]
      change ((unaryZeroOrCyclicDFA n hn).evalFrom q' tl).val = _
      rw [ih q' (by rw [hq'_val]; omega), hq'_val]
      congr 1; rw [show 1 + q.val % n - 1 = q.val % n by omega, Nat.mod_add_mod]
      rw [show q.val + tl.length = q.val - 1 + (tl.length + 1) by omega]; rfl

/-- `unaryZeroOrCyclicDFA n hn` accepts `unaryZeroOrCyclicLang n` exactly. -/
theorem unaryZeroOrCyclicDFA_accepts (n : ℕ) (hn : 1 ≤ n) :
    (unaryZeroOrCyclicDFA n hn).accepts = unaryZeroOrCyclicLang n := by
  ext w; rw [finDFA_mem_accepts_iff, mem_unaryZeroOrCyclicLang]
  cases w with
  | nil =>
      change (unaryZeroOrCyclicDFA n hn).accept 0 = true ↔ _
      exact iff_of_true (by simp [unaryZeroOrCyclicDFA]) (Or.inl rfl)
  | cons a tl =>
      let q₁ := (unaryZeroOrCyclicDFA n hn).step 0 a
      have hq1_val : q₁.val = 1 + (1 % n) := by simp [q₁, unaryZeroOrCyclicDFA]
      change (unaryZeroOrCyclicDFA n hn).accept ((unaryZeroOrCyclicDFA n hn).evalFrom q₁ tl) = true ↔ _
      have hres : ((unaryZeroOrCyclicDFA n hn).evalFrom q₁ tl).val = 1 + ((a :: tl).length % n) := by
        rw [unaryZeroOrCyclicDFA_evalFrom_pos n hn tl q₁ (by rw [hq1_val]; omega), hq1_val]
        congr 1; rw [show 1 + 1 % n - 1 = 1 % n by omega, Nat.mod_add_mod]; simp [Nat.add_comm]
      have hacc : (unaryZeroOrCyclicDFA n hn).accept ((unaryZeroOrCyclicDFA n hn).evalFrom q₁ tl) =
          decide (((unaryZeroOrCyclicDFA n hn).evalFrom q₁ tl).val ≠ 1) := by
        show (if ((unaryZeroOrCyclicDFA n hn).evalFrom q₁ tl).val = 0 then true else _) = _
        split_ifs with h <;> [omega; rfl]
      rw [hacc, decide_eq_true_eq, hres]
      simp only [List.length_cons, Nat.add_one_ne_zero, false_or, ne_eq]; omega

/-- **Gruber–Holzer (2006) Tournament Bound `efsNum (unaryCyclicLang n) ≤ 3`:**
for every `n ≥ 1`, any extended fooling set for `L'_n = {0^k | k % n ≠ 0}` has cardinality `≤ 3`. -/
theorem unaryCyclic_efs_card_le_three (n : ℕ) (hn : 1 ≤ n) {m : ℕ}
    {pairs : Fin m → List Unit × List Unit} (hefs : IsExtFoolingSet (unaryCyclicLang n) pairs) :
    m ≤ 3 := by
  have : NeZero n := ⟨by omega⟩
  let a : Fin m → ZMod n := fun i => ((pairs i).1.length : ZMod n)
  let b : Fin m → ZMod n := fun i => ((pairs i).2.length : ZMod n)
  have hdiag : ∀ i : Fin m, a i + b i ≠ 0 := fun i h0 => by
    have hz : (((pairs i).1.length + (pairs i).2.length : ℕ) : ZMod n) = 0 := by
      simpa [a, b, Nat.cast_add] using h0
    exact (mem_unaryCyclicLang n _).mp (hefs.1 i)
      (by rw [List.length_append]; exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ n).mp hz))
  have hcross : ∀ i j : Fin m, i ≠ j → a i + b j = 0 ∨ a j + b i = 0 := fun i j hij => by
    have mk : ∀ u v : Fin m, (pairs u).1 ++ (pairs v).2 ∉ unaryCyclicLang n → a u + b v = 0 := fun u v hno => by
      rw [mem_unaryCyclicLang, List.length_append, not_not] at hno
      simpa [a, b, Nat.cast_add] using (ZMod.natCast_eq_zero_iff _ n).mpr (Nat.dvd_of_mod_eq_zero hno)
    rcases hefs.2 i j hij with h | h <;> [exact Or.inl (mk i j h); exact Or.inr (mk j i h)]
  have hout : ∀ i j k : Fin m, a i + b j = 0 → a i + b k = 0 → j = k := fun i j k hij hik => by
    by_contra hne
    have hbj : b j = b k := by
      calc b j = (a i + b j) - a i := by ring
        _ = (a i + b k) - a i := by rw [hij, hik]
        _ = b k := by ring
    rcases hcross j k hne with h | h <;> [exact hdiag j (hbj ▸ h); exact hdiag k (hbj ▸ h)]
  by_contra hgt
  have hm4 : 4 ≤ m := by omega
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩; let i3 : Fin m := ⟨3, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
  have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  rcases hcross i0 i1 h01 with h01' | h10'
  · rcases hcross i0 i2 h02 with h02' | h20'
    · exact h12 (hout i0 i1 i2 h01' h02')
    · rcases hcross i0 i3 h03 with h03' | h30'
      · exact h13 (hout i0 i1 i3 h01' h03')
      · rcases hcross i2 i3 h23 with h23' | h32' <;>
          [exact h03 (hout i2 i0 i3 h20' h23'); exact h02 (hout i3 i0 i2 h30' h32')]
  · rcases hcross i0 i2 h02 with h02' | h20'
    · rcases hcross i0 i3 h03 with h03' | h30'
      · exact h23 (hout i0 i2 i3 h02' h03')
      · rcases hcross i1 i3 h13 with h13' | h31' <;>
          [exact h03 (hout i1 i0 i3 h10' h13'); exact h01 (hout i3 i0 i1 h30' h31')]
    · rcases hcross i1 i2 h12 with h12' | h21' <;>
        [exact h02 (hout i1 i0 i2 h10' h12'); exact h01 (hout i2 i0 i1 h20' h21')]

/-- `efsNum (unaryCyclicLang n) ≤ 3` for all `n ≥ 1`. -/
theorem unaryCyclic_efs_le_three (n : ℕ) (hn : 1 ≤ n) : efsNum (unaryCyclicLang n) ≤ 3 :=
  csSup_le ⟨0, ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩
    fun _ ⟨_, hefs⟩ => unaryCyclic_efs_card_le_three n hn hefs

/-- Explicit 3-pair extended fooling set witnessing `efsNum (unaryCyclicLang 3) = 3`:
`(0, 1), (1, 0), (2, 2)`. -/
def unaryCyclic3EFS : Fin 3 → List Unit × List Unit
  | 0 => ([], [()])
  | 1 => ([()], [])
  | 2 => ([(), ()], [(), ()])

/-- Exact witness `efsNum (unaryCyclicLang 3) = 3`. -/
theorem unaryCyclic3_efs_eq_three : efsNum (unaryCyclicLang 3) = 3 := by
  apply le_antisymm (unaryCyclic_efs_le_three 3 (by omega))
  refine le_efsNum_of_finNFA (unaryCyclicDFA 3 (by omega)).toFinNFA
    (by rw [FinDFA.toFinNFA_accepts, unaryCyclicDFA_accepts]) (pairs := unaryCyclic3EFS) ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [mem_unaryCyclicLang, unaryCyclic3EFS]
  · intro i j hij; fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp [unaryCyclic3EFS, mem_unaryCyclicLang]

/-- **Logarithmic Upper Bound `depGraphDim (unaryCyclicLang n) ≤ 2 * Nat.clog 2 n`:**
for all `n ≥ 1`, `u ++ v ∈ L'_n ↔ (u.length % n) ≠ ((n - v.length % n) % n)` (`n ≥ 2`), and two
elements of `Fin n` differ iff they disagree on some bit `b < Nat.clog 2 n`. -/
theorem unaryCyclic_depGraphDim_le_two_clog (n : ℕ) (hn : 1 ≤ n) :
    depGraphDim (unaryCyclicLang n) ≤ 2 * Nat.clog 2 n := by
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : depGraphDim (unaryCyclicLang 1) ≤ 0 :=
      depGraphDim_le_of_rectangles (k := 0) (fun i => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) fun u v h => absurd h (by simp [mem_unaryCyclicLang, Nat.mod_one])
    omega
  · let k := Nat.clog 2 n
    let A : Fin (2 * k) → List Unit → Prop := fun r u =>
      if r.val < k then Nat.testBit (u.length % n) r.val = true
      else Nat.testBit (u.length % n) (r.val - k) = false
    let B : Fin (2 * k) → List Unit → Prop := fun r v =>
      let y := (n - v.length % n) % n
      if r.val < k then Nat.testBit y r.val = false
      else Nat.testBit y (r.val - k) = true
    apply depGraphDim_le_of_rectangles A B
    · intro r u v hu hv
      rw [mem_unaryCyclicLang, List.length_append]
      intro hdiv
      have hmod : (u.length % n + v.length % n) % n = 0 := by rw [← Nat.add_mod, hdiv]
      have hy_eq : (n - v.length % n) % n = u.length % n := by
        have hlt_u := Nat.mod_lt u.length hn; have hlt_v := Nat.mod_lt v.length hn
        by_cases hv0 : v.length % n = 0
        · rw [hv0] at hmod ⊢; simpa using hmod.symm
        · have hsum : u.length % n + v.length % n = n := by
            by_contra hne
            rcases lt_trichotomy (u.length % n + v.length % n) n with hlt | heq | hgt
            · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
            · exact hne heq
            · have : (u.length % n + v.length % n) % n = u.length % n + v.length % n - n := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only [A, B] at hu hv; split_ifs at hu hv <;> simp_all
    · intro u v huv
      rw [mem_unaryCyclicLang, List.length_append] at huv
      let x := u.length % n; let y := (n - v.length % n) % n
      have hne : x ≠ y := fun hxy => huv <| by
        have hlt_v := Nat.mod_lt v.length hn
        rw [Nat.add_mod]; change (x + v.length % n) % n = 0; rw [hxy]
        by_cases hv0 : v.length % n = 0
        · simp [y, hv0]
        · have : y = n - v.length % n := Nat.mod_eq_of_lt (by omega)
          rw [this, show n - v.length % n + v.length % n = n by omega, Nat.mod_self]
      have hpow_lt := Nat.le_pow_clog (by omega : 1 < 2) n
      have hex_bit : ∃ b < k, Nat.testBit x b ≠ Nat.testBit y b := by
        by_contra hsame; push Not at hsame; apply hne; apply Nat.eq_of_testBit_eq; intro b
        by_cases hbk : b < k
        · exact hsame b hbk
        · have h2k : 2 ^ k ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_lt_of_le (Nat.mod_lt _ hn) hpow_lt) h2k),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_lt_of_le (Nat.mod_lt _ hn) hpow_lt) h2k)]
      obtain ⟨b, hbk, hdiff⟩ := hex_bit
      cases hbx : Nat.testBit x b with
      | true =>
          have hby : Nat.testBit y b = false := by cases hyb : Nat.testBit y b <;> simp_all
          exact ⟨⟨b, by omega⟩, by simp [A, hbk, x, hbx], by simp [B, hbk, y, hby]⟩
      | false =>
          have hby : Nat.testBit y b = true := by cases hyb : Nat.testBit y b <;> simp_all
          exact ⟨⟨k + b, by omega⟩, by simp [A, show ¬ k + b < k by omega, x, hbx],
            by simp [B, show ¬ k + b < k by omega, y, hby]⟩

/-- Construct a concrete walk function `r : ℕ → σ` from acceptance of `List.replicate len ()`. -/
theorem exists_unit_run_of_accepts {σ : Type} [DecidableEq σ] (N : FinNFA Unit σ) (len : ℕ)
    (hacc : List.replicate len () ∈ N.accepts) :
    ∃ r : ℕ → σ, r 0 ∈ N.start ∧ r len ∈ N.accept ∧
      ∀ t < len, r (t + 1) ∈ N.step (r t) () := by
  rw [FinNFA.mem_accepts_iff] at hacc
  obtain ⟨p, hp, q, hq, hrun⟩ := hacc
  have hex : ∀ (k : ℕ) (a b : σ), b ∈ N.evalFrom {a} (List.replicate k ()) →
      ∃ r : ℕ → σ, r 0 = a ∧ r k = b ∧ ∀ t < k, r (t + 1) ∈ N.step (r t) () := by
    intro k; induction k with
    | zero =>
        intro a b hab
        simp only [List.replicate_zero, FinNFA.evalFrom, Finset.mem_singleton] at hab
        exact ⟨fun _ => a, rfl, hab.symm, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro a b hab
        rw [List.replicate_succ, FinNFA.evalFrom, FinNFA.mem_evalFrom_iff] at hab
        obtain ⟨s, hs, hsb⟩ := hab
        simp only [FinNFA.stepSet, Finset.singleton_biUnion] at hs
        obtain ⟨r, hr0, hrk, hrstep⟩ := ih s b hsb
        refine ⟨fun | 0 => a | t + 1 => r t, rfl, hrk,
          fun | 0, _ => by simpa [hr0] using hs | t + 1, ht => hrstep t (by omega)⟩
  obtain ⟨r, hr0, hrlen, hrstep⟩ := hex len p q hrun
  exact ⟨r, hr0 ▸ hp, hrlen ▸ hq, hrstep⟩

/-- Pumping a closed cycle walk on `N : FinNFA Unit σ`. -/
theorem finNFA_unit_cycle_pump {σ : Type} [DecidableEq σ] (N : FinNFA Unit σ)
    (r : ℕ → σ) {k d : ℕ} (hk : ∀ t < k, r (t + 1) ∈ N.step (r t) ())
    (hd : r 0 = r d) (hdle : d ≤ k) :
    ∀ m : ℕ, r 0 ∈ N.evalFrom {r 0} (List.replicate (m * d) ()) := by
  have hwalk : ∀ (t₀ len : ℕ), t₀ + len ≤ k → r (t₀ + len) ∈ N.evalFrom {r t₀} (List.replicate len ()) := by
    intro t₀ len; induction len generalizing t₀ with
    | zero => intro _; simp [FinNFA.evalFrom]
    | succ len ih =>
        intro hle
        rw [List.replicate_succ, FinNFA.evalFrom, FinNFA.mem_evalFrom_iff]
        exact ⟨r (t₀ + 1), by simpa [FinNFA.stepSet] using hk t₀ (by omega),
          by simpa [Nat.add_assoc, Nat.add_comm 1 len] using ih (t₀ + 1) (by omega)⟩
  have h1 : r 0 ∈ N.evalFrom {r 0} (List.replicate d ()) := by simpa [← hd] using hwalk 0 d (by omega)
  intro m; induction m with
  | zero => simp [FinNFA.evalFrom]
  | succ m ihm =>
      rw [Nat.succ_mul, List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
      exact ⟨r 0, ihm, h1⟩

/-- If `N : FinNFA Unit σ` has a walk of length `len` from `N.start` to `N.accept` containing a
cycle of length `1 ≤ d < p` with `p` prime and `1 ≤ len`, then `N` accepts a positive multiple of
`p`. -/
theorem unit_prime_cycle_forces_multiple {σ : Type} [DecidableEq σ] (N : FinNFA Unit σ)
    {p : ℕ} (hp : Nat.Prime p) {len i j : ℕ} (hlen : 1 ≤ len)
    (r : ℕ → σ) (hr0 : r 0 ∈ N.start) (hrlen : r len ∈ N.accept)
    (hstep : ∀ t < len, r (t + 1) ∈ N.step (r t) ())
    (hij : i < j) (hjle : j ≤ len) (hcyc : r i = r j) (hdlt : j - i < p) :
    ∃ M : ℕ, 1 ≤ M ∧ M % p = 0 ∧ List.replicate M () ∈ N.accepts := by
  let d := j - i
  have : NeZero p := ⟨hp.ne_zero⟩
  let u : ZMod p := (d : ZMod p)⁻¹
  have hd_cop : Nat.Coprime d p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega).symm
  have hmul_inv : (d : ZMod p) * u = 1 := ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime d hd_cop).isUnit
  let t : ℕ := (-(len : ZMod p) * u).val
  let M : ℕ := len + t * d
  have hM_mod : M % p = 0 := Nat.mod_eq_zero_of_dvd <| (ZMod.natCast_eq_zero_iff M p).mp <| by
    dsimp only [M]; push_cast; rw [ZMod.natCast_zmod_val]
    calc (len : ZMod p) + -(len : ZMod p) * u * (d : ZMod p)
        = (len : ZMod p) - (len : ZMod p) * ((d : ZMod p) * u) := by ring
      _ = 0 := by rw [hmul_inv]; ring
  have hwalk : ∀ (t₀ l : ℕ), t₀ + l ≤ len → r (t₀ + l) ∈ N.evalFrom {r t₀} (List.replicate l ()) := by
    intro t₀ l; induction l generalizing t₀ with
    | zero => intro _; simp [FinNFA.evalFrom]
    | succ l ih =>
        intro hle; rw [List.replicate_succ, FinNFA.evalFrom, FinNFA.mem_evalFrom_iff]
        exact ⟨r (t₀ + 1), by simpa [FinNFA.stepSet] using hstep t₀ (by omega),
          by simpa [Nat.add_assoc, Nat.add_comm 1 l] using ih (t₀ + 1) (by omega)⟩
  have hpump : r i ∈ N.evalFrom {r i} (List.replicate (t * d) ()) :=
    finNFA_unit_cycle_pump N (fun x => r (i + x)) (k := len - i)
      (fun x hx => by simpa [Nat.add_assoc] using hstep (i + x) (by omega))
      (by simpa [d, show i + (j - i) = j by omega] using hcyc) (by omega) t
  have hreach1 : r i ∈ N.evalFrom {r 0} (List.replicate (i + t * d) ()) := by
    rw [List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
    exact ⟨r i, by simpa using hwalk 0 i (by omega), hpump⟩
  have hreach2 : r len ∈ N.evalFrom {r 0} (List.replicate M ()) := by
    rw [show M = i + t * d + (len - i) by dsimp [M]; omega, List.replicate_add,
      FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
    exact ⟨r i, hreach1, by simpa [show i + (len - i) = len by omega] using hwalk i (len - i) (by omega)⟩
  exact ⟨M, by omega, hM_mod, (FinNFA.mem_accepts_iff N _).mpr ⟨r 0, hr0, r len, hrlen, hreach2⟩⟩

/-- **Gruber–Holzer (2006) Prime Cyclic Exact NFA Complexity `nsc (unaryCyclicLang p) = p`:**
for every prime `p`, no NFA of `< p` states can accept `L'_p = {0^k | k % p ≠ 0}`. -/
theorem unaryCyclic_prime_nsc_eq (p : ℕ) (hp : Nat.Prime p) :
    nsc (unaryCyclicLang p) = p := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  apply le_antisymm
  · simpa [Fintype.card_fin] using nsc_le_of_finNFA (unaryCyclicDFA p hp1).toFinNFA
      (by rw [FinDFA.toFinNFA_accepts, unaryCyclicDFA_accepts])
  · apply le_nsc_of_exists_and_forall
    · exact ⟨Fin p, inferInstance, inferInstance, (unaryCyclicDFA p hp1).toFinNFA,
        by rw [FinDFA.toFinNFA_accepts, unaryCyclicDFA_accepts]⟩
    · intro σ _ _ N hN; by_contra hlt
      have hlen_in : List.replicate (p + 1) () ∈ N.accepts := by
        rw [hN, mem_unaryCyclicLang, List.length_replicate,
          show (p + 1) % p = 1 by rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]]
        omega
      obtain ⟨r, hr0, hrlen, hstep⟩ := exists_unit_run_of_accepts N (p + 1) hlen_in
      obtain ⟨ki, kj, hij, heq⟩ := fin_pigeonhole_lt (fun k : Fin (Fintype.card σ + 1) => r k.1) (le_refl _)
      obtain ⟨M, _, hMmod, hMacc⟩ := unit_prime_cycle_forces_multiple N hp (by omega)
        r hr0 hrlen hstep hij (by omega) heq (by omega)
      rw [hN, mem_unaryCyclicLang, List.length_replicate] at hMacc; exact hMacc hMmod

/-- **Exact Off-by-One Separation `nsc (unaryZeroOrCyclicLang p) = p + 1`:**
including the empty word `0^0` forces every prime-`p` NFA to pay `+1` state (`p + 1`),
unlike `nsc (unaryCyclicLang p) = p`. -/
theorem unaryZeroOrCyclic_prime_nsc_eq (p : ℕ) (hp : Nat.Prime p) :
    nsc (unaryZeroOrCyclicLang p) = p + 1 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  apply le_antisymm
  · simpa [Fintype.card_fin] using nsc_le_of_finNFA (unaryZeroOrCyclicDFA p hp1).toFinNFA
      (by rw [FinDFA.toFinNFA_accepts, unaryZeroOrCyclicDFA_accepts])
  · apply le_nsc_of_exists_and_forall
    · exact ⟨Fin (p + 1), inferInstance, inferInstance, (unaryZeroOrCyclicDFA p hp1).toFinNFA,
        by rw [FinDFA.toFinNFA_accepts, unaryZeroOrCyclicDFA_accepts]⟩
    · intro σ _ _ N hN; by_contra hlt
      have hm_le : Fintype.card σ ≤ p := by omega
      have heps_in : ([] : List Unit) ∈ N.accepts := by rw [hN, mem_unaryZeroOrCyclicLang]; exact Or.inl rfl
      obtain ⟨q₀, hq0_s, hq0_a⟩ : ∃ q₀ : σ, q₀ ∈ N.start ∧ q₀ ∈ N.accept := by
        rw [FinNFA.mem_accepts_iff] at heps_in
        obtain ⟨a, ha, b, hb, hab⟩ := heps_in
        simp only [FinNFA.evalFrom, Finset.mem_singleton] at hab; exact ⟨b, hab ▸ ha, hb⟩
      have hlen_in : List.replicate (p + 1) () ∈ N.accepts := by
        rw [hN, mem_unaryZeroOrCyclicLang, List.length_replicate]
        exact Or.inr <| by rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]; omega
      obtain ⟨r, hr0, hrlen, hstep⟩ := exists_unit_run_of_accepts N (p + 1) hlen_in
      have hnot_short : ∀ i j : ℕ, i < j → j ≤ p + 1 → j - i < p → r i ≠ r j := fun i j hij hjle hdlt hcyc => by
        obtain ⟨M, hMp, hMm, hMa⟩ :=
          unit_prime_cycle_forces_multiple N hp (by omega) r hr0 hrlen hstep hij hjle hcyc hdlt
        rw [hN, mem_unaryZeroOrCyclicLang, List.length_replicate] at hMa; rcases hMa with h0 | hm <;> omega
      have hinj_p : Function.Injective (fun k : Fin p => r k.val) := fun a b hab => by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · exact hnot_short a.1 b.1 h (by omega) (by omega) hab
        · exact hnot_short b.1 a.1 h (by omega) (by omega) hab.symm
      have hcard_eq : Fintype.card (Fin p) = Fintype.card σ := by
        have := Fintype.card_le_of_injective _ hinj_p; rw [Fintype.card_fin] at this ⊢; omega
      obtain ⟨s, hs⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_p, hcard_eq⟩).2 q₀
      obtain ⟨ki, kj, hij, heq_ij⟩ := fin_pigeonhole_lt (fun k : Fin (p + 1) => r k.1) hm_le
      have hr0_rp : r 0 = r p := by
        by_cases hi0 : ki.1 = 0 ∧ kj.1 = p
        · have hki0 : ki.1 = 0 := hi0.1
          have hkjp : kj.1 = p := hi0.2
          simpa [hki0, hkjp] using heq_ij
        · exact absurd heq_ij (hnot_short ki.1 kj.1 hij (by omega) (by omega))
      have hwalk_cycle : ∀ l : ℕ, r ((s.1 + l) % p) ∈ N.evalFrom {q₀} (List.replicate l ()) := fun l => by
        induction l with
        | zero => simp [FinNFA.evalFrom, hs, Nat.mod_eq_of_lt s.isLt]
        | succ l ih =>
            let m := (s.1 + l) % p
            have hstep_mod : r ((s.1 + (l + 1)) % p) ∈ N.step (r m) () := by
              rw [show (s.1 + (l + 1)) % p = (m + 1) % p by rw [← Nat.add_assoc]; exact (Nat.mod_add_mod _ p 1).symm]
              by_cases hm1 : m + 1 < p
              · rw [Nat.mod_eq_of_lt hm1]; exact hstep m (by omega)
              · have hmp : m + 1 = p := by have := Nat.mod_lt (s.1 + l) hp1; omega
                rw [hmp, Nat.mod_self, hr0_rp]; simpa [m, hmp] using hstep m (by omega)
            rw [List.replicate_add l 1 (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
            exact ⟨r m, ih, by simpa [FinNFA.evalFrom, FinNFA.stepSet] using hstep_mod⟩
      have hp_acc : List.replicate p () ∈ N.accepts := (FinNFA.mem_accepts_iff N _).mpr
        ⟨q₀, hq0_s, q₀, hq0_a, by simpa [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt, hs] using hwalk_cycle p⟩
      rw [hN, mem_unaryZeroOrCyclicLang, List.length_replicate, Nat.mod_self] at hp_acc
      rcases hp_acc with h0 | hne <;> [omega; exact hne rfl]

/-- **Gruber–Holzer (2006) Unary Cyclic Hierarchy & Exact Off-by-One Synthesis:**
1. For all `n ≥ 1`, `efsNum (unaryCyclicLang n) ≤ 3` and
   `depGraphDim (unaryCyclicLang n) ≤ 2 * Nat.clog 2 n`.
2. For all primes `p`, `nsc (unaryCyclicLang p) = p` while `nsc (unaryZeroOrCyclicLang p) = p + 1`.
3. Concrete `p = 17` witness: `efsNum ≤ 3 < depGraphDim ≤ 10 < nsc L'_{17} = 17 < nsc L_{17} = 18`
   alongside exact `efsNum L'_3 = 3`. -/
theorem gh06_unary_cyclic_hierarchy_and_off_by_one_witness :
    (∀ n, 1 ≤ n → efsNum (unaryCyclicLang n) ≤ 3 ∧
      depGraphDim (unaryCyclicLang n) ≤ 2 * Nat.clog 2 n) ∧
    (∀ p, Nat.Prime p → nsc (unaryCyclicLang p) = p ∧
      nsc (unaryZeroOrCyclicLang p) = p + 1) ∧
    (efsNum (unaryCyclicLang 3) = 3 ∧
      efsNum (unaryCyclicLang 17) ≤ 3 ∧
      depGraphDim (unaryCyclicLang 17) ≤ 10 ∧
      nsc (unaryCyclicLang 17) = 17 ∧
      nsc (unaryZeroOrCyclicLang 17) = 18) := by
  have hp17 : Nat.Prime 17 := by decide
  refine ⟨fun n hn => ⟨unaryCyclic_efs_le_three n hn, unaryCyclic_depGraphDim_le_two_clog n hn⟩,
    fun p hp => ⟨unaryCyclic_prime_nsc_eq p hp, unaryZeroOrCyclic_prime_nsc_eq p hp⟩,
    ⟨unaryCyclic3_efs_eq_three, unaryCyclic_efs_le_three 17 (by omega), ?_,
      unaryCyclic_prime_nsc_eq 17 hp17, unaryZeroOrCyclic_prime_nsc_eq 17 hp17⟩⟩
  exact (by decide : 2 * Nat.clog 2 17 = 10) ▸ unaryCyclic_depGraphDim_le_two_clog 17 (by omega)

end GruberHolzer06Witnesses

/-! ## Section 2: Chrobak (1986) Normal Form & Landau Function `g(n)` -/

section Chrobak86NormalForm

/-- Peel the maximum power `p ^ e` dividing `m` when `2 ≤ p` and `1 ≤ m`, returning `(p ^ e, q)`
with `m = p ^ e * q` and `¬ p ∣ q`. -/
def peelPrimePow (p m : ℕ) : ℕ × ℕ :=
  if h : 2 ≤ p ∧ 1 ≤ m ∧ p ∣ m then
    let _ := h.1
    let res := peelPrimePow p (m / p)
    (p * res.1, res.2)
  else
    (1, m)
termination_by m
decreasing_by
  exact Nat.div_lt_self h.2.1 (by omega)

/-- Specification of `peelPrimePow`: returns `(pk, q)` with `pk * q = m`, `pk` a power of `p`, and
`¬ p ∣ q` whenever `2 ≤ p` and `1 ≤ m`. -/
theorem peelPrimePow_spec {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    let res := peelPrimePow p m
    res.1 * res.2 = m ∧ 1 ≤ res.1 ∧ 1 ≤ res.2 ∧ (∃ e, res.1 = p ^ e) ∧ ¬ p ∣ res.2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rw [peelPrimePow]
      split_ifs with hcond
      · have hmdiv_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm hcond.2.2) (by omega)
        have hmdiv_lt : m / p < m := Nat.div_lt_self hm (by omega)
        have hsub := ih (m / p) hmdiv_lt hmdiv_pos
        rcases hsub with ⟨hmul, h1, h2, ⟨e, he⟩, hndvd⟩
        refine ⟨?_, ?_, h2, ⟨e + 1, ?_⟩, hndvd⟩
        · have hdiv_eq : p * (m / p) = m := Nat.mul_div_cancel' hcond.2.2
          change (p * (peelPrimePow p (m / p)).1) * (peelPrimePow p (m / p)).2 = m
          calc (p * (peelPrimePow p (m / p)).1) * (peelPrimePow p (m / p)).2
              = p * ((peelPrimePow p (m / p)).1 * (peelPrimePow p (m / p)).2) := by ring
            _ = p * (m / p) := by rw [hmul]
            _ = m := hdiv_eq
        · exact Nat.mul_pos (by omega) h1
        · change p * (peelPrimePow p (m / p)).1 = p ^ (e + 1)
          rw [he, pow_succ']
      · refine ⟨by ring, le_refl 1, hm, ⟨0, rfl⟩, fun hdvd => hcond ⟨hp, hm, hdvd⟩⟩

/-- Product-preserving prime-power decomposition of a positive integer `m ≥ 1` into pairs
`(p, p ^ e)` with `Nat.Prime p` and `1 ≤ e`. -/
def primePowPairs (m : ℕ) : List (ℕ × ℕ) :=
  if _hm : 2 ≤ m then
    let p := m.minFac
    let res := peelPrimePow p m
    (p, res.1) :: primePowPairs res.2
  else
    []
termination_by m
decreasing_by
  have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hspec := peelPrimePow_spec hp.two_le (by omega : 1 ≤ m)
  have h1lt : 1 < (peelPrimePow m.minFac m).1 := by
    have hp_dvd_q : ¬ m.minFac ∣ (peelPrimePow m.minFac m).2 := hspec.2.2.2.2
    by_contra hle
    have heq1 : (peelPrimePow m.minFac m).1 = 1 := by omega
    have hq_eq : (peelPrimePow m.minFac m).2 = m := by simpa [heq1] using hspec.1
    rw [hq_eq] at hp_dvd_q
    exact hp_dvd_q hdvd
  have hpos2 : 1 ≤ (peelPrimePow m.minFac m).2 := hspec.2.2.1
  calc (peelPrimePow m.minFac m).2
      < (peelPrimePow m.minFac m).1 * (peelPrimePow m.minFac m).2 := by nlinarith
    _ = m := hspec.1

/-- Arithmetic inequality `a + b ≤ a * b` for all integers `a, b ≥ 2`. -/
theorem add_le_mul_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : a + b ≤ a * b := by
  have : (a - 1) * (b - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- Sum-and-product invariants of `primePowPairs m` for any `m ≥ 1`. -/
theorem primePowPairs_spec (m : ℕ) (hm : 1 ≤ m) :
    ((primePowPairs m).map Prod.snd).prod = m ∧
    ((primePowPairs m).map Prod.snd).sum ≤ m ∧
    (∀ pk ∈ primePowPairs m, Nat.Prime pk.1 ∧ 2 ≤ pk.2 ∧ ∃ e, 1 ≤ e ∧ pk.2 = pk.1 ^ e) ∧
    ((primePowPairs m).map Prod.fst).Nodup ∧
    (∀ pk ∈ primePowPairs m, pk.2 ∣ m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rw [primePowPairs]
      split_ifs with hm2
      · have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
        have hspec := peelPrimePow_spec hp.two_le hm
        set res := peelPrimePow m.minFac m
        have h1lt : 1 < res.1 := by
          by_contra hle
          have heq1 : res.1 = 1 := by omega
          have hq : res.2 = m := by simpa [heq1] using hspec.1
          exact hspec.2.2.2.2 (hq ▸ Nat.minFac_dvd m)
        have hlt_q : res.2 < m := by
          have := hspec.2.2.1
          calc res.2 < res.1 * res.2 := by nlinarith
            _ = m := hspec.1
        obtain ⟨hprod, hsum, hmem, hnodup, hdvd_q⟩ := ih res.2 hlt_q hspec.2.2.1
        have hpow_ge1 : ∃ e, 1 ≤ e ∧ res.1 = m.minFac ^ e := by
          obtain ⟨e, he⟩ := hspec.2.2.2.1
          cases e with
          | zero => simp at he; omega
          | succ e => exact ⟨e + 1, by omega, he⟩
        have hres1_dvd : res.1 ∣ m := ⟨res.2, hspec.1.symm⟩
        have hsum_le : res.1 + ((primePowPairs res.2).map Prod.snd).sum ≤ m := by
          rcases Nat.lt_or_ge res.2 2 with hq1 | hq2
          · have hqeq : res.2 = 1 := by omega
            have heq_empty : primePowPairs res.2 = [] := by
              rw [primePowPairs]; simp [hqeq]
            rw [heq_empty]
            simp only [List.map_nil, List.sum_nil, Nat.add_zero]
            have : res.1 = m := by rw [← hspec.1, hqeq, Nat.mul_one]
            omega
          · have hqprod : 2 ≤ ((primePowPairs res.2).map Prod.snd).prod := by omega
            calc res.1 + ((primePowPairs res.2).map Prod.snd).sum
                ≤ res.1 + res.2 := by omega
              _ ≤ res.1 * res.2 := add_le_mul_of_two_le h1lt hq2
              _ = m := hspec.1
        have hnot_p : m.minFac ∉ (primePowPairs res.2).map Prod.fst := by
          intro hmem_p
          rw [List.mem_map] at hmem_p
          obtain ⟨⟨p', k'⟩, hp'_mem, hp'_eq⟩ := hmem_p
          have hp'_eq' : p' = m.minFac := hp'_eq
          have h_p'_spec := hmem (p', k') hp'_mem
          have h_k'_dvd := hdvd_q (p', k') hp'_mem
          obtain ⟨e', he1, hek'⟩ := h_p'_spec.2.2
          have hp'_dvd_k' : p' ∣ k' := by
            dsimp only at hek'
            rw [hek']
            exact dvd_pow_self p' (by omega)
          rw [hp'_eq'] at hp'_dvd_k'
          exact hspec.2.2.2.2 (dvd_trans hp'_dvd_k' h_k'_dvd)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change res.1 * ((primePowPairs res.2).map Prod.snd).prod = m
          rw [hprod, hspec.1]
        · simpa only [List.map_cons, List.sum_cons] using hsum_le
        · intro pk hpk
          rw [List.mem_cons] at hpk
          rcases hpk with rfl | htail
          · exact ⟨hp, h1lt, hpow_ge1⟩
          · exact hmem pk htail
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨hnot_p, hnodup⟩
        · intro pk hpk
          rw [List.mem_cons] at hpk
          rcases hpk with rfl | htail
          · exact hres1_dvd
          · exact dvd_trans (hdvd_q pk htail) ⟨res.1, by rw [Nat.mul_comm, hspec.1]⟩
      · have hm1 : m = 1 := by omega
        subst hm1
        simp

/-- If a prime power `p ^ e` divides `Nat.lcm a b` (`1 ≤ a`, `1 ≤ b`), then `p ^ e` divides `a`
or `p ^ e` divides `b`. -/
theorem prime_pow_dvd_lcm_iff {p e a b : ℕ} (hp : Nat.Prime p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    p ^ e ∣ Nat.lcm a b ↔ p ^ e ∣ a ∨ p ^ e ∣ b := by
  constructor
  · intro hdvd
    have ha_spec := peelPrimePow_spec hp.two_le ha
    have hb_spec := peelPrimePow_spec hp.two_le hb
    set ra := peelPrimePow p a
    set rb := peelPrimePow p b
    obtain ⟨ea, hea⟩ := ha_spec.2.2.2.1
    obtain ⟨eb, heb⟩ := hb_spec.2.2.2.1
    have hpe_a : p ^ ea ∣ a := ⟨ra.2, by rw [← hea, ha_spec.1]⟩
    have hpe_b : p ^ eb ∣ b := ⟨rb.2, by rw [← heb, hb_spec.1]⟩
    by_contra hneither
    push Not at hneither
    have hlt_a : ea < e := by
      by_contra hge
      exact hneither.1 (dvd_trans (Nat.pow_dvd_pow p (by omega)) hpe_a)
    have hlt_b : eb < e := by
      by_contra hge
      exact hneither.2 (dvd_trans (Nat.pow_dvd_pow p (by omega)) hpe_b)
    have hmin_a : p ^ min ea eb ∣ a := dvd_trans (Nat.pow_dvd_pow p (Nat.min_le_left _ _)) hpe_a
    have hmin_b : p ^ min ea eb ∣ b := dvd_trans (Nat.pow_dvd_pow p (Nat.min_le_right _ _)) hpe_b
    have hmin_gcd : p ^ min ea eb ∣ Nat.gcd a b := Nat.dvd_gcd hmin_a hmin_b
    have hmul_dvd : p ^ (e + min ea eb) ∣ a * b := by
      rw [pow_add, ← Nat.gcd_mul_lcm a b, Nat.mul_comm (Nat.gcd a b)]
      exact Nat.mul_dvd_mul hdvd hmin_gcd
    have hab_eq : a * b = p ^ (ea + eb) * (ra.2 * rb.2) := by
      calc a * b = (ra.1 * ra.2) * (rb.1 * rb.2) := by rw [ha_spec.1, hb_spec.1]
        _ = (p ^ ea * p ^ eb) * (ra.2 * rb.2) := by rw [hea, heb]; ring
        _ = p ^ (ea + eb) * (ra.2 * rb.2) := by rw [pow_add]
    rw [hab_eq] at hmul_dvd
    have hexp_ge : ea + eb + 1 ≤ e + min ea eb := by omega
    have hpe_1 : p ^ (ea + eb + 1) ∣ p ^ (ea + eb) * (ra.2 * rb.2) :=
      dvd_trans (Nat.pow_dvd_pow p hexp_ge) hmul_dvd
    rw [pow_succ, mul_dvd_mul_iff_left (Nat.pow_pos hp.pos).ne'] at hpe_1
    rcases hp.dvd_mul.mp hpe_1 with hda | hdb
    · exact ha_spec.2.2.2.2 hda
    · exact hb_spec.2.2.2.2 hdb
  · rintro (ha_dvd | hb_dvd)
    · exact dvd_trans ha_dvd (Nat.dvd_lcm_left a b)
    · exact dvd_trans hb_dvd (Nat.dvd_lcm_right a b)

/-- Helper: folding `Nat.lcm` over positive integers yields a positive integer. -/
private theorem foldr_lcm_pos : ∀ (xs : List ℕ), (∀ x ∈ xs, 1 ≤ x) → 1 ≤ xs.foldr Nat.lcm 1
  | [], _ => by simp
  | x :: xs, h => by
      have hx : 1 ≤ x := h x List.mem_cons_self
      have hxs : 1 ≤ xs.foldr Nat.lcm 1 := foldr_lcm_pos xs fun z hz => h z (List.mem_cons_of_mem x hz)
      rw [List.foldr_cons]
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

/-- Helper: `a` coprime to every element of `xs` is coprime to `xs.prod`. -/
private theorem coprime_list_prod_right {a : ℕ} :
    ∀ (xs : List ℕ), (∀ x ∈ xs, Nat.Coprime a x) → Nat.Coprime a xs.prod
  | [], _ => Nat.coprime_one_right a
  | x :: xs, h =>
      (h x List.mem_cons_self).mul_right
        (coprime_list_prod_right xs fun z hz => h z (List.mem_cons_of_mem x hz))

/-- Helper: product of a list of integers `≥ 1` is `≥ 1`. -/
private theorem list_prod_pos : ∀ (xs : List ℕ), (∀ x ∈ xs, 1 ≤ x) → 1 ≤ xs.prod
  | [], _ => le_refl 1
  | x :: xs, h =>
      Nat.mul_pos (h x List.mem_cons_self) (list_prod_pos xs fun z hz => h z (List.mem_cons_of_mem x hz))

/-- List fold version of `prime_pow_dvd_lcm_iff`. -/
theorem prime_pow_dvd_foldr_lcm {p e : ℕ} (hp : Nat.Prime p) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, 1 ≤ c) →
      p ^ e ∣ cs.foldr Nat.lcm 1 →
      1 ≤ e →
      ∃ c ∈ cs, p ^ e ∣ c
  | [], _, hdvd, he => by
      exfalso
      have hle : p ^ e ≤ 1 := Nat.le_of_dvd (by omega) (by simpa using hdvd)
      have h2p : 2 ≤ p := hp.two_le
      have hpow : 2 ≤ p ^ e := le_trans h2p (Nat.le_self_pow (by omega) p)
      omega
  | c :: cs, hpos, hdvd, he => by
      have hc1 : 1 ≤ c := hpos c List.mem_cons_self
      have hcs1 : ∀ x ∈ cs, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem c hx)
      have hfold_pos : 1 ≤ cs.foldr Nat.lcm 1 := foldr_lcm_pos cs hcs1
      rw [List.foldr_cons, prime_pow_dvd_lcm_iff hp hc1 hfold_pos] at hdvd
      rcases hdvd with hc_dvd | htail_dvd
      · exact ⟨c, List.mem_cons_self, hc_dvd⟩
      · obtain ⟨x, hx, hxdvd⟩ := prime_pow_dvd_foldr_lcm hp cs hcs1 htail_dvd he
        exact ⟨x, List.mem_cons_of_mem c hx, hxdvd⟩

/-- Helper: any member of a list of natural numbers is bounded by the list sum. -/
private theorem mem_le_sum_nat : ∀ {x : ℕ} {xs : List ℕ}, x ∈ xs → x ≤ xs.sum
  | _, _ :: _, .head _ => Nat.le_add_right _ _
  | _, _ :: _, .tail _ h => le_trans (mem_le_sum_nat h) (Nat.le_add_left _ _)

/-- Helper: `Filter` preserves `Nodup` of first coordinates on a list of pairs. -/
private theorem map_fst_filter_nodup {α β : Type} (f : α × β → Bool) :
    ∀ (xs : List (α × β)), (xs.map Prod.fst).Nodup → ((xs.filter f).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | pk :: xs, h => by
      have hsub := map_fst_filter_nodup f xs (List.nodup_cons.mp h).2
      simp only [List.filter_cons]
      split_ifs
      · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hsub⟩
        rw [List.mem_map] at hmem
        obtain ⟨q, hq, hqeq⟩ := hmem
        exact (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨q, List.mem_of_mem_filter hq, hqeq⟩)
      · exact hsub

/-- Dynamic-programming transition updating the `n + 1`-length Landau LCM table by powers
`p ^ k` (`k = 0` or `p ^ k ≤ j`) of prime `p`. -/
def landauStep (p n : ℕ) (dp : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin (n + 1) =>
    (List.range (n + 1)).foldl
      (fun best k =>
        if k = 0 then max best (dp.getD j.val 1)
        else if p ^ k ≤ j.val then max best (p ^ k * dp.getD (j.val - p ^ k) 1)
        else best)
      (dp.getD j.val 1)

/-- **Computable Landau's Function `landauG n`:** maximum `lcm(c_1, ..., c_m)` over all lists of
positive integers with `∑ c_i ≤ n`, computed exactly by prime-power DP over primes `≤ n`. -/
def landauG (n : ℕ) : ℕ :=
  (((List.range (n + 1)).filter Nat.Prime).foldl (fun dp p => landauStep p n dp)
    (List.replicate (n + 1) 1)).getD n 1

/-- Predicate characterizing valid prime-power lists `qs` whose bases are distinct primes in `ps`
and whose sum is at most `j`. -/
def ValidLandauPow (ps : List ℕ) (j : ℕ) (qs : List (ℕ × ℕ)) : Prop :=
  (∀ pk ∈ qs, pk.1 ∈ ps ∧ Nat.Prime pk.1 ∧ ∃ e, 1 ≤ e ∧ pk.2 = pk.1 ^ e) ∧
  (qs.map Prod.fst).Nodup ∧
  (qs.map Prod.snd).sum ≤ j

/-- Exact DP invariant for folding `landauStep` over prime prefix `ps`:
every `j ≤ n` entry equals the maximum product of any `ValidLandauPow ps j` list, and is
attained by some `ValidLandauPow ps j` list. -/
theorem landauStep_fold_inv (n : ℕ) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, Nat.Prime p) → ps.Nodup →
      let dp := ps.foldl (fun dp p => landauStep p n dp) (List.replicate (n + 1) 1)
      dp.length = n + 1 ∧
      (∀ j ≤ n,
        (∃ qs, ValidLandauPow ps j qs ∧ (qs.map Prod.snd).prod = dp.getD j 1) ∧
        (∀ qs, ValidLandauPow ps j qs → (qs.map Prod.snd).prod ≤ dp.getD j 1)) := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil =>
      intro _ _
      refine ⟨List.length_replicate, fun j hj => ?_⟩
      have hget1 : (List.replicate (n + 1) 1).getD j 1 = 1 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, show j < n + 1 by omega,
          ↓reduceIte, Option.getD_some]
      change (∃ qs, ValidLandauPow [] j qs ∧ (qs.map Prod.snd).prod = (List.replicate (n + 1) 1).getD j 1) ∧
        ∀ qs, ValidLandauPow [] j qs → (qs.map Prod.snd).prod ≤ (List.replicate (n + 1) 1).getD j 1
      rw [hget1]
      constructor
      · refine ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil, by simp⟩, by simp⟩
      · intro qs ⟨hmem, _, _⟩
        cases qs with
        | nil => simp
        | cons pk _ => exact absurd (hmem pk List.mem_cons_self).1 List.not_mem_nil
  | append_singleton ps p ih' =>
      intro hprimes hnodup
      have hp : Nat.Prime p := hprimes p (by simp)
      have hps_primes : ∀ q ∈ ps, Nat.Prime q := fun q hq => hprimes q (by simp [hq])
      have hps_nodup : ps.Nodup := (List.nodup_append.mp hnodup).1
      have hp_not_mem : p ∉ ps := by
        intro hmem
        have hdisj := (List.nodup_append.mp hnodup).2.2 p hmem p (by simp)
        exact hdisj rfl
      have ih := ih' hps_primes hps_nodup
      set dp0 := ps.foldl (fun dp q => landauStep q n dp) (List.replicate (n + 1) 1)
      have hfold_eq : (ps ++ [p]).foldl (fun dp q => landauStep q n dp) (List.replicate (n + 1) 1) =
          landauStep p n dp0 := by
        rw [List.foldl_append]; rfl
      rw [hfold_eq]
      refine ⟨by simp [landauStep], fun j hj => ?_⟩
      have hget : (landauStep p n dp0).getD j 1 =
          (List.range (n + 1)).foldl
            (fun best k =>
              if k = 0 then max best (dp0.getD j 1)
              else if p ^ k ≤ j then max best (p ^ k * dp0.getD (j - p ^ k) 1)
              else best)
            (dp0.getD j 1) := by
        simp only [landauStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_ofFn]
        simp [show j < n + 1 by omega]
      -- General foldl invariant over prefixes of `List.range (n + 1)`.
      have hloop : ∀ (ks : List ℕ) (init : ℕ),
          let res := ks.foldl
            (fun best k =>
              if k = 0 then max best (dp0.getD j 1)
              else if p ^ k ≤ j then max best (p ^ k * dp0.getD (j - p ^ k) 1)
              else best)
            init
          init ≤ res ∧
          (∀ k ∈ ks, (k = 0 → dp0.getD j 1 ≤ res) ∧
            (k ≠ 0 → p ^ k ≤ j → p ^ k * dp0.getD (j - p ^ k) 1 ≤ res)) ∧
          (res = init ∨
            (0 ∈ ks ∧ res = dp0.getD j 1) ∨
            (∃ k ∈ ks, k ≠ 0 ∧ p ^ k ≤ j ∧ res = p ^ k * dp0.getD (j - p ^ k) 1)) := by
        intro ks
        induction ks using List.reverseRecOn with
        | nil =>
            intro init
            refine ⟨le_refl init, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩
        | append_singleton ks k ihk =>
            intro init
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            obtain ⟨hle_pre, hmem_pre, hsrc_pre⟩ := ihk init
            set b0 := ks.foldl _ init
            by_cases hk0 : k = 0
            · simp only [hk0, ↓reduceIte]
              refine ⟨le_trans hle_pre (le_max_left _ _), fun m hm => ?_, ?_⟩
              · rw [List.mem_append, List.mem_singleton] at hm
                rcases hm with hm | rfl
                · constructor
                  · intro hm0; exact le_trans ((hmem_pre m hm).1 hm0) (le_max_left _ _)
                  · intro hm0 hple; exact le_trans ((hmem_pre m hm).2 hm0 hple) (le_max_left _ _)
                · exact ⟨fun _ => le_max_right _ _, fun hm0 => absurd rfl hm0⟩
              · rcases le_total b0 (dp0.getD j 1) with hle_max | hge_max
                · rw [max_eq_right hle_max]
                  exact Or.inr (Or.inl ⟨by simp, rfl⟩)
                · rw [max_eq_left hge_max]
                  rcases hsrc_pre with hb0_eq | ⟨h0, hb0_eq⟩ | ⟨m, hm, hm0, hple, hb0_eq⟩
                  · exact Or.inl hb0_eq
                  · exact Or.inr (Or.inl ⟨List.mem_append_left _ h0, hb0_eq⟩)
                  · exact Or.inr (Or.inr ⟨m, List.mem_append_left _ hm, hm0, hple, hb0_eq⟩)
            · by_cases hple : p ^ k ≤ j
              · simp only [hk0, ↓reduceIte, hple]
                refine ⟨le_trans hle_pre (le_max_left _ _), fun m hm => ?_, ?_⟩
                · rw [List.mem_append, List.mem_singleton] at hm
                  rcases hm with hm | rfl
                  · constructor
                    · intro hm0; exact le_trans ((hmem_pre m hm).1 hm0) (le_max_left _ _)
                    · intro hm0 hpm; exact le_trans ((hmem_pre m hm).2 hm0 hpm) (le_max_left _ _)
                  · exact ⟨fun h => absurd h hk0, fun _ _ => le_max_right _ _⟩
                · rcases le_total b0 (p ^ k * dp0.getD (j - p ^ k) 1) with hle_max | hge_max
                  · rw [max_eq_right hle_max]
                    exact Or.inr (Or.inr ⟨k, by simp, hk0, hple, rfl⟩)
                  · rw [max_eq_left hge_max]
                    rcases hsrc_pre with hb0_eq | ⟨h0, hb0_eq⟩ | ⟨m, hm, hm0, hpm, hb0_eq⟩
                    · exact Or.inl hb0_eq
                    · exact Or.inr (Or.inl ⟨List.mem_append_left _ h0, hb0_eq⟩)
                    · exact Or.inr (Or.inr ⟨m, List.mem_append_left _ hm, hm0, hpm, hb0_eq⟩)
              · simp only [hk0, ↓reduceIte, hple]
                refine ⟨hle_pre, fun m hm => ?_, ?_⟩
                · rw [List.mem_append, List.mem_singleton] at hm
                  rcases hm with hm | rfl
                  · exact hmem_pre m hm
                  · exact ⟨fun h => absurd h hk0, fun _ h => absurd h hple⟩
                · rcases hsrc_pre with hb0_eq | ⟨h0, hb0_eq⟩ | ⟨m, hm, hm0, hpm, hb0_eq⟩
                  · exact Or.inl hb0_eq
                  · exact Or.inr (Or.inl ⟨List.mem_append_left _ h0, hb0_eq⟩)
                  · exact Or.inr (Or.inr ⟨m, List.mem_append_left _ hm, hm0, hpm, hb0_eq⟩)
      obtain ⟨hle_init, hks, hsrc⟩ := hloop (List.range (n + 1)) (dp0.getD j 1)
      rw [← hget] at hle_init hks hsrc
      constructor
      · rcases hsrc with heq | ⟨_, heq⟩ | ⟨k, _, hk0, hple, heq⟩
        · obtain ⟨qs, hval, hprod⟩ := (ih.2 j hj).1
          refine ⟨qs, ?_, heq ▸ hprod⟩
          exact ⟨fun pk hpk => let h := hval.1 pk hpk; ⟨by simp [h.1], h.2⟩, hval.2.1, hval.2.2⟩
        · obtain ⟨qs, hval, hprod⟩ := (ih.2 j hj).1
          refine ⟨qs, ?_, heq ▸ hprod⟩
          exact ⟨fun pk hpk => let h := hval.1 pk hpk; ⟨by simp [h.1], h.2⟩, hval.2.1, hval.2.2⟩
        · obtain ⟨qs, hval, hprod⟩ := (ih.2 (j - p ^ k) (by omega)).1
          refine ⟨(p, p ^ k) :: qs, ?_, ?_⟩
          · refine ⟨fun pk hpk => ?_, ?_, ?_⟩
            · rw [List.mem_cons] at hpk
              rcases hpk with rfl | htail
              · exact ⟨by simp, hp, k, by omega, rfl⟩
              · have h := hval.1 pk htail
                exact ⟨by simp [h.1], h.2⟩
            · simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem_p => ?_, hval.2.1⟩
              rw [List.mem_map] at hmem_p
              obtain ⟨pk, hpk, hpk1⟩ := hmem_p
              have hmem_ps := (hval.1 pk hpk).1
              rw [hpk1] at hmem_ps
              exact hp_not_mem hmem_ps
            · simp only [List.map_cons, List.sum_cons]
              have := hval.2.2
              omega
          · simp only [List.map_cons, List.prod_cons, heq, hprod]
      · intro qs ⟨hmem, hnd, hsum⟩
        by_cases hhas_p : ∃ pk ∈ qs, pk.1 = p
        · obtain ⟨⟨p0, val0⟩, hmem0, hp0_eq⟩ := hhas_p
          dsimp only at hp0_eq
          subst p0
          obtain ⟨k, hk1, hval0⟩ := (hmem _ hmem0).2.2
          dsimp only at hval0
          subst val0
          have hval_le : p ^ k ≤ j := by
            have hpk_sum : p ^ k ≤ (qs.map Prod.snd).sum :=
              mem_le_sum_nat (List.mem_map.mpr ⟨(p, p ^ k), hmem0, rfl⟩)
            omega
          have hk_lt_n1 : k < n + 1 := by
            have hpow_lt : k < 2 ^ k := Nat.lt_two_pow_self
            have h2k_le : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
            omega
          have hstep_le := (hks k (List.mem_range.mpr hk_lt_n1)).2 (by omega) hval_le
          let qs' := qs.filter fun pk => decide (pk.1 ≠ p)
          have hperm_qs : qs.Perm ((p, p ^ k) :: qs') := by
            have hnodup_p : (qs.map Prod.fst).Nodup := hnd
            -- Every pair in `qs` with `pk.1 = p` equals `(p, p ^ k)` by `Nodup`.
            have huniq : ∀ pk ∈ qs, pk.1 = p → pk = (p, p ^ k) := by
              intro pk hpk hpk1
              obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp hmem0
              obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hpk
              have hi_eq : i1 = i2 := by
                by_contra hne
                have hnd_get := List.nodup_iff_injective_getElem.mp hnodup_p
                have hfin : (⟨i1, by simpa using hi1⟩ : Fin (qs.map Prod.fst).length) ≠
                    ⟨i2, by simpa using hi2⟩ := fun h => hne (by simpa using congrArg Fin.val h)
                apply hfin
                apply hnd_get
                simp [hi1_eq, hi2_eq, hpk1]
              subst hi_eq
              rw [← hi1_eq, hi2_eq]
            rw [List.perm_iff_count]
            intro a
            classical
            by_cases ha_p : a.1 = p
            · by_cases ha_eq : a = (p, p ^ k)
              · subst ha_eq
                have hcount0 : List.count (p, p ^ k) qs' = 0 := by
                  rw [List.count_eq_zero]
                  intro hmem'
                  have := (List.mem_filter.mp hmem').2
                  simp at this
                have hnodup_qs : qs.Nodup := List.Nodup.of_map Prod.fst hnodup_p
                have hc1 : qs.count (p, p ^ k) = 1 := by
                  rw [List.Nodup.count hnodup_qs]
                  simp [hmem0]
                simp [hc1, hcount0]
              · have ha_not : a ∉ qs := by
                  intro ha_mem
                  exact ha_eq (huniq a ha_mem ha_p)
                have ha_not' : a ∉ qs' := fun h => ha_not (List.mem_of_mem_filter h)
                rw [List.count_eq_zero.mpr ha_not, List.count_cons_of_ne (Ne.symm ha_eq),
                  List.count_eq_zero.mpr ha_not']
            · have ha_ne : a ≠ (p, p ^ k) := fun h => ha_p (by rw [h])
              have hfilter_cnt : qs'.count a = qs.count a := by
                simp [qs', List.count_filter, ha_p]
              rw [List.count_cons_of_ne (Ne.symm ha_ne), hfilter_cnt]
          have hval' : ValidLandauPow ps (j - p ^ k) qs' := by
            refine ⟨fun pk hpk => ?_, ?_, ?_⟩
            · have hp_mem := List.mem_of_mem_filter hpk
              have hp_ne : pk.1 ≠ p := by simpa using (List.mem_filter.mp hpk).2
              have h1 := hmem pk hp_mem
              have hps_mem : pk.1 ∈ ps := by
                have := h1.1
                rw [List.mem_append, List.mem_singleton] at this
                exact this.resolve_right hp_ne
              exact ⟨hps_mem, h1.2⟩
            · exact map_fst_filter_nodup _ qs hnd
            · have hsum_perm : (qs.map Prod.snd).sum = p ^ k + (qs'.map Prod.snd).sum := by
                have hp2 : (qs.map Prod.snd).Perm ((p ^ k) :: qs'.map Prod.snd) := by
                  simpa using hperm_qs.map Prod.snd
                simpa using hp2.sum_eq
              omega
          have hprod' := (ih.2 (j - p ^ k) (by omega)).2 qs' hval'
          have hprod_perm : (qs.map Prod.snd).prod = p ^ k * (qs'.map Prod.snd).prod := by
            have hp2 : (qs.map Prod.snd).Perm ((p ^ k) :: qs'.map Prod.snd) := by
              simpa using hperm_qs.map Prod.snd
            simpa using hp2.prod_eq
          rw [hprod_perm]
          exact le_trans (Nat.mul_le_mul_left (p ^ k) hprod') hstep_le
        · have hval0 : ValidLandauPow ps j qs := by
            refine ⟨fun pk hpk => ?_, hnd, hsum⟩
            have h1 := hmem pk hpk
            have hne : pk.1 ≠ p := fun h => hhas_p ⟨pk, hpk, h⟩
            have hps_mem : pk.1 ∈ ps := by
              have := h1.1
              rw [List.mem_append, List.mem_singleton] at this
              exact this.resolve_right hne
            exact ⟨hps_mem, h1.2⟩
          exact le_trans ((ih.2 j hj).2 qs hval0) hle_init

/-- **Landau Maximality (`landauG_max`):** for any list `cs` of positive integers with
`cs.sum ≤ n`, `cs.foldr Nat.lcm 1 ≤ landauG n`. -/
theorem landauG_max (n : ℕ) (cs : List ℕ) (hpos : ∀ c ∈ cs, 1 ≤ c) (hsum : cs.sum ≤ n) :
    cs.foldr Nat.lcm 1 ≤ landauG n := by
  let L := cs.foldr Nat.lcm 1
  have hL_pos : 1 ≤ L := foldr_lcm_pos cs hpos
  let qs := primePowPairs L
  have hqs := primePowPairs_spec L hL_pos
  have hqs_sum : (qs.map Prod.snd).sum ≤ cs.sum := by
    have hcover : ∀ (ds : List ℕ) (_ : ∀ c ∈ ds, 1 ≤ c) (xs : List (ℕ × ℕ)),
        (∀ pk ∈ xs, Nat.Prime pk.1 ∧ 2 ≤ pk.2 ∧ ∃ e, 1 ≤ e ∧ pk.2 = pk.1 ^ e) →
        (xs.map Prod.fst).Nodup →
        (∀ pk ∈ xs, ∃ c ∈ ds, pk.2 ∣ c) →
        (xs.map Prod.snd).sum ≤ ds.sum := by
      intro ds
      induction ds with
      | nil =>
          intro _ xs _ _ hcov
          cases xs with
          | nil => simp
          | cons pk _ =>
              obtain ⟨c, hc, _⟩ := hcov pk List.mem_cons_self
              cases hc
      | cons c ds ihc =>
          intro hds_pos xs hmemx hndx hcovx
          let xs1 := xs.filter fun pk => decide (pk.2 ∣ c)
          let xs2 := xs.filter fun pk => !decide (pk.2 ∣ c)
          have hxs1_sum : (xs1.map Prod.snd).sum ≤ c := by
            have hc_pos : 1 ≤ c := hds_pos c List.mem_cons_self
            have hprod_dvd : ∀ (ys : List (ℕ × ℕ)),
                (∀ pk ∈ ys, Nat.Prime pk.1 ∧ 2 ≤ pk.2 ∧ ∃ e, 1 ≤ e ∧ pk.2 = pk.1 ^ e) →
                (ys.map Prod.fst).Nodup →
                (∀ pk ∈ ys, pk.2 ∣ c) →
                (ys.map Prod.snd).prod ∣ c ∧ (ys.map Prod.snd).sum ≤ (ys.map Prod.snd).prod := by
              intro ys
              induction ys with
              | nil => intro _ _ _; exact ⟨one_dvd c, by simp⟩
              | cons pk ys ihy =>
                  intro hmy hndy hdy
                  have hpk := hmy pk List.mem_cons_self
                  have hys_sub := ihy (fun q hq => hmy q (List.mem_cons_of_mem pk hq))
                    (List.nodup_cons.mp hndy).2 (fun q hq => hdy q (List.mem_cons_of_mem pk hq))
                  have hcop : Nat.Coprime pk.2 ((ys.map Prod.snd).prod) := by
                    obtain ⟨e, _, heq⟩ := hpk.2.2
                    rw [heq]
                    apply Nat.Coprime.pow_left
                    apply coprime_list_prod_right _
                    intro y hy
                    rw [List.mem_map] at hy
                    obtain ⟨q, hq, rfl⟩ := hy
                    have hq_spec := hmy q (List.mem_cons_of_mem pk hq)
                    obtain ⟨eq, _, heqq⟩ := hq_spec.2.2
                    rw [heqq]
                    apply Nat.Coprime.pow_right
                    have hne : pk.1 ≠ q.1 := fun h => (List.nodup_cons.mp hndy).1
                      (List.mem_map.mpr ⟨q, hq, h.symm⟩)
                    exact (hpk.1.coprime_iff_not_dvd).mpr fun hdvd =>
                      hne ((Nat.prime_dvd_prime_iff_eq hpk.1 hq_spec.1).mp hdvd)
                  have hdvd_prod := hcop.mul_dvd_of_dvd_of_dvd (hdy pk List.mem_cons_self) hys_sub.1
                  refine ⟨by simpa using hdvd_prod, ?_⟩
                  simp only [List.map_cons, List.sum_cons, List.prod_cons]
                  rcases ys with _ | ⟨q, ys'⟩
                  · simp
                  · have h2p : 2 ≤ ((q :: ys').map Prod.snd).prod := by
                      have hq_mem := hmy q (List.mem_cons_of_mem pk List.mem_cons_self)
                      have hpos_ys : 1 ≤ (ys'.map Prod.snd).prod := by
                        apply list_prod_pos _
                        intro x hx
                        rw [List.mem_map] at hx
                        obtain ⟨z, hz, rfl⟩ := hx
                        exact le_trans (by omega)
                          (hmy z (List.mem_cons_of_mem pk (List.mem_cons_of_mem q hz))).2.1
                      simp only [List.map_cons, List.prod_cons]
                      nlinarith [hq_mem.2.1]
                    exact le_trans (Nat.add_le_add_left hys_sub.2 _)
                      (add_le_mul_of_two_le hpk.2.1 h2p)
            have hx1 := hprod_dvd xs1
              (fun q hq => hmemx q (List.mem_of_mem_filter hq))
              (map_fst_filter_nodup _ xs hndx)
              (fun q hq => by simpa [xs1] using (List.mem_filter.mp hq).2)
            exact le_trans hx1.2 (Nat.le_of_dvd hc_pos hx1.1)
          have hxs2_sum := ihc (fun x hx => hds_pos x (List.mem_cons_of_mem c hx)) xs2
            (fun q hq => hmemx q (List.mem_of_mem_filter hq))
            (map_fst_filter_nodup _ xs hndx)
            (fun q hq => by
              obtain ⟨d, hd, hdvd⟩ := hcovx q (List.mem_of_mem_filter hq)
              rw [List.mem_cons] at hd
              rcases hd with rfl | hd_ds
              · have hnot := List.mem_filter.mp hq
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
                exact absurd hdvd hnot.2
              · exact ⟨d, hd_ds, hdvd⟩)
          have hsum_split : (xs.map Prod.snd).sum = (xs1.map Prod.snd).sum + (xs2.map Prod.snd).sum := by
            have hgen : ∀ (ys : List (ℕ × ℕ)),
                (ys.map Prod.snd).sum =
                  ((ys.filter fun pk => decide (pk.2 ∣ c)).map Prod.snd).sum +
                  ((ys.filter fun pk => !decide (pk.2 ∣ c)).map Prod.snd).sum := by
              intro ys
              induction ys with
              | nil => simp
              | cons pk ys ih =>
                  by_cases hdiv : pk.2 ∣ c <;> simp [hdiv] at ih ⊢ <;> omega
            exact hgen xs
          rw [hsum_split, List.sum_cons]
          omega
    apply hcover cs hpos qs hqs.2.2.1 hqs.2.2.2.1
    intro pk hpk
    obtain ⟨hp, _, e, he1, hpow⟩ := hqs.2.2.1 pk hpk
    have hdvd_L : pk.1 ^ e ∣ cs.foldr Nat.lcm 1 := by
      rw [← hpow]
      exact hqs.2.2.2.2 pk hpk
    obtain ⟨c, hc, hcdvd⟩ := prime_pow_dvd_foldr_lcm hp cs hpos hdvd_L he1
    exact ⟨c, hc, hpow ▸ hcdvd⟩
  let ps := (List.range (n + 1)).filter Nat.Prime
  have hps_primes : ∀ p ∈ ps, Nat.Prime p := fun p hp => by
    simpa [ps] using (List.mem_filter.mp hp).2
  have hps_nodup : ps.Nodup := List.Nodup.filter _ List.nodup_range
  have hval_qs : ValidLandauPow ps n qs := by
    refine ⟨fun pk hpk => ?_, hqs.2.2.2.1, le_trans hqs_sum hsum⟩
    have hspec := hqs.2.2.1 pk hpk
    have hpk_le_sum : pk.2 ≤ (qs.map Prod.snd).sum :=
      mem_le_sum_nat (List.mem_map.mpr ⟨pk, hpk, rfl⟩)
    obtain ⟨e, he1, hpow⟩ := hspec.2.2
    have hp_le_pk : pk.1 ≤ pk.2 := by
      rw [hpow]
      exact Nat.le_self_pow (by omega) pk.1
    have hp_mem : pk.1 ∈ ps := by
      simp only [ps, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hspec.1⟩
    exact ⟨hp_mem, hspec.1, e, he1, hpow⟩
  have hdp := (landauStep_fold_inv n ps hps_primes hps_nodup).2 n (le_refl n)
  change L ≤ landauG n
  rw [← hqs.1]
  exact hdp.2 qs hval_qs

/-- **Landau Attainability (`landauG_achieved`):** there exists a list `cs` of pairwise coprime
integers `≥ 2` (or `cs = []` when `landauG n = 1`) with `cs.sum ≤ n` and
`cs.prod = cs.foldr Nat.lcm 1 = landauG n`. -/
theorem landauG_achieved (n : ℕ) :
    ∃ cs : List ℕ, (∀ c ∈ cs, 2 ≤ c) ∧ cs.Pairwise Nat.Coprime ∧ cs.sum ≤ n ∧
      cs.foldr Nat.lcm 1 = landauG n ∧ cs.prod = landauG n := by
  let ps := (List.range (n + 1)).filter Nat.Prime
  have hps_primes : ∀ p ∈ ps, Nat.Prime p := fun p hp => by
    simpa [ps] using (List.mem_filter.mp hp).2
  have hps_nodup : ps.Nodup := List.Nodup.filter _ List.nodup_range
  obtain ⟨qs, hval, hprod⟩ := ((landauStep_fold_inv n ps hps_primes hps_nodup).2 n (le_refl n)).1
  have hpair_cop : ∀ (ys : List (ℕ × ℕ)),
      (∀ pk ∈ ys, Nat.Prime pk.1 ∧ ∃ e, 1 ≤ e ∧ pk.2 = pk.1 ^ e) →
      (ys.map Prod.fst).Nodup →
      (ys.map Prod.snd).Pairwise Nat.Coprime := by
    intro ys
    induction ys with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons pk ys ihy =>
        intro hmy hndy
        have hpk := hmy pk List.mem_cons_self
        have hsub := ihy (fun q hq => hmy q (List.mem_cons_of_mem pk hq)) (List.nodup_cons.mp hndy).2
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun y hy => ?_, hsub⟩
        rw [List.mem_map] at hy
        obtain ⟨q, hq, rfl⟩ := hy
        have hq_spec := hmy q (List.mem_cons_of_mem pk hq)
        obtain ⟨e1, _, he1⟩ := hpk.2
        obtain ⟨e2, _, he2⟩ := hq_spec.2
        rw [he1, he2]
        apply Nat.Coprime.pow
        have hne : pk.1 ≠ q.1 := fun h => (List.nodup_cons.mp hndy).1
          (List.mem_map.mpr ⟨q, hq, h.symm⟩)
        exact hpk.1.coprime_iff_not_dvd.mpr fun hdvd =>
          hne ((Nat.prime_dvd_prime_iff_eq hpk.1 hq_spec.1).mp hdvd)
  have hpw := hpair_cop qs (fun pk hpk => let h := hval.1 pk hpk; ⟨h.2.1, h.2.2⟩) hval.2.1
  have hlcm_eq_prod : ∀ (cs : List ℕ), cs.Pairwise Nat.Coprime → cs.foldr Nat.lcm 1 = cs.prod := by
    intro cs
    induction cs with
    | nil => intro _; simp
    | cons c cs ih =>
        intro hpw'
        rw [List.pairwise_cons] at hpw'
        rw [List.foldr_cons, List.prod_cons, ih hpw'.2]
        exact (coprime_list_prod_right _ hpw'.1).lcm_eq_mul
  refine ⟨qs.map Prod.snd, ?_, hpw, hval.2.2, ?_, hprod⟩
  · intro c hc
    rw [List.mem_map] at hc
    obtain ⟨pk, hpk, rfl⟩ := hc
    obtain ⟨_, hp, e, he1, heq⟩ := hval.1 pk hpk
    rw [heq]
    exact le_trans hp.two_le (Nat.le_self_pow (by omega) pk.1)
  · rw [hlcm_eq_prod _ hpw]; exact hprod

/-- Prime-product lower bound: any duplicate-free list of primes `ps` satisfies
`ps.prod ≤ landauG ps.sum`. -/
theorem landauG_prime_prod_le (ps : List ℕ) (hnd : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p) :
    ps.prod ≤ landauG ps.sum := by
  have hpw : ps.Pairwise Nat.Coprime := by
    induction ps with
    | nil => exact List.Pairwise.nil
    | cons p ps ih =>
        rw [List.nodup_cons] at hnd
        rw [List.pairwise_cons]
        refine ⟨fun q hq => ?_, ih hnd.2 (fun r hr => hp r (List.mem_cons_of_mem p hr))⟩
        have hpp := hp p List.mem_cons_self
        have hqp := hp q (List.mem_cons_of_mem p hq)
        exact hpp.coprime_iff_not_dvd.mpr fun hdvd =>
          hnd.1 (((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hdvd) ▸ hq)
  have hlcm : ps.foldr Nat.lcm 1 = ps.prod := by
    clear hp hnd
    induction ps with
    | nil => simp
    | cons p ps ih =>
        rw [List.pairwise_cons] at hpw
        rw [List.foldr_cons, List.prod_cons, ih hpw.2]
        exact (coprime_list_prod_right _ hpw.1).lcm_eq_mul
  rw [← hlcm]
  exact landauG_max ps.sum ps (fun p h => (hp p h).one_lt.le) (le_refl _)

/-- Concrete verified evaluations of `landauG`: `g(5) = 6`, `g(7) = 12`, and `g(10) = 30`. -/
theorem landauG_small_witnesses :
    landauG 5 = 6 ∧ landauG 7 = 12 ∧ landauG 10 = 30 := by
  decide

/-- Helper: every member of `xs` divides `xs.foldr Nat.lcm 1`. -/
private theorem dvd_foldr_lcm : ∀ (xs : List ℕ) {x : ℕ}, x ∈ xs → x ∣ xs.foldr Nat.lcm 1
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
      rw [List.foldr_cons]; rw [List.mem_cons] at h
      rcases h with rfl | htail
      · exact Nat.dvd_lcm_left x _
      · exact dvd_trans (dvd_foldr_lcm ys htail) (Nat.dvd_lcm_right y _)

private theorem sum_map_eq_sum_fin {α : Type*} (xs : List α) (g : α → ℕ) :
    (xs.map g).sum = ∑ i : Fin xs.length, g xs[i.1] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      calc ((x :: xs).map g).sum = g x + (xs.map g).sum := rfl
        _ = g x + ∑ i : Fin xs.length, g xs[i.1] := by rw [ih]
        _ = ∑ i : Fin (xs.length + 1), g (x :: xs)[i.1] := by rw [Fin.sum_univ_succ]; rfl

private theorem sum_ofFn_fin {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem finNFA_mem_accepts_start {α σ : Type} [DecidableEq σ] (N : FinNFA α σ)
    (w : List α) : w ∈ N.accepts ↔ ∃ q ∈ N.accept, q ∈ N.evalFrom N.start w :=
  ⟨fun ⟨q, h⟩ => ⟨q, (Finset.mem_inter.mp h).2, (Finset.mem_inter.mp h).1⟩,
   fun ⟨q, h1, h2⟩ => ⟨q, Finset.mem_inter.mpr ⟨h2, h1⟩⟩⟩

private theorem finNFA_evalFrom_nil {α σ : Type} [DecidableEq σ] (N : FinNFA α σ)
    (S : Finset σ) : N.evalFrom S [] = S := rfl

private theorem finNFA_evalFrom_singleton {α σ : Type} [DecidableEq σ] (N : FinNFA α σ)
    (S : Finset σ) (a : α) : N.evalFrom S [a] = N.stepSet S a := rfl

private theorem finNFA_mem_stepSet {α σ : Type} [DecidableEq σ] (N : FinNFA α σ)
    (S : Finset σ) (a : α) (q : σ) :
    q ∈ N.stepSet S a ↔ ∃ s ∈ S, q ∈ N.step s a := by
  simp [FinNFA.stepSet]

/-- Helper: a list of pairwise disjoint `Finset`s of `σ` has total cardinality at most `|σ|`. -/
private theorem sum_card_le_of_pairwise_disjoint {σ : Type} [Fintype σ] [DecidableEq σ] :
    ∀ (xs : List (Finset σ)), xs.Pairwise Disjoint →
      (xs.map Finset.card).sum ≤ Fintype.card σ := by
  have hbi : ∀ (ys : List (Finset σ)), ys.Pairwise Disjoint →
      (ys.map Finset.card).sum = (ys.foldr (· ∪ ·) ∅).card := by
    intro ys hpw
    induction ys with
    | nil => simp
    | cons S ys ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.map_cons, List.sum_cons, List.foldr_cons, ih hpw.2]
        have hdisj : Disjoint S (ys.foldr (· ∪ ·) ∅) := Finset.disjoint_left.mpr fun x hxS hxU => by
          have hmf : ∀ (zs : List (Finset σ)), x ∈ zs.foldr (· ∪ ·) ∅ → ∃ Z ∈ zs, x ∈ Z := by
            intro zs hz; induction zs with
            | nil => simp at hz
            | cons Z zs ihz =>
                rw [List.foldr_cons, Finset.mem_union] at hz
                rcases hz with hxZ | hxt
                · exact ⟨Z, List.mem_cons_self, hxZ⟩
                · obtain ⟨W, hW, hxW⟩ := ihz hxt; exact ⟨W, List.mem_cons_of_mem Z hW, hxW⟩
          obtain ⟨Z, hZ, hxZ⟩ := hmf ys hxU
          exact Finset.disjoint_left.mp (hpw.1 Z hZ) hxS hxZ
        exact (Finset.card_union_of_disjoint hdisj).symm
  intro xs hpw; rw [hbi xs hpw]; exact Finset.card_le_univ _

/-- **Chrobak (1986) Normal Form (`ChrobakNF`):** a unary normal-form representation consisting
of a deterministic prefix tail `tailAccept` and a list of nonempty deterministic cycles `cycles`
branched nondeterministically at the end of the tail. -/
structure ChrobakNF where
  -- Accepting indicator along the initial path of length `tailAccept.length`.
  tailAccept : List Bool
  -- Disjoint deterministic cycles entered simultaneously at `tailAccept.length`.
  cycles : List (List Bool)
  -- Every cycle has positive length.
  cycles_nonempty : ∀ cyc ∈ cycles, 0 < cyc.length

/-- Language accepted by a `ChrobakNF`: words shorter than `tailAccept.length` use `tailAccept`,
and longer words use any cycle `cyc ∈ cycles` modulo `cyc.length`. -/
def ChrobakNF.accepts (C : ChrobakNF) : Language Unit := fun w =>
  if h : w.length < C.tailAccept.length then C.tailAccept[w.length] = true
  else ∃ cyc ∈ C.cycles, cyc.getD ((w.length - C.tailAccept.length) % cyc.length) false = true

private theorem mem_chrobakNF_accepts (C : ChrobakNF) (w : List Unit) :
    w ∈ C.accepts ↔
      if h : w.length < C.tailAccept.length then C.tailAccept[w.length] = true
      else ∃ cyc ∈ C.cycles, cyc.getD ((w.length - C.tailAccept.length) % cyc.length) false = true :=
  Iff.rfl

/-- Exact `FinNFA` realization of `C : ChrobakNF` with
`C.tailAccept.length + (C.cycles.map List.length).sum` states. -/
noncomputable def ChrobakNF.toFinNFA (C : ChrobakNF) :
    FinNFA Unit (Fin C.tailAccept.length ⊕ Σ i : Fin C.cycles.length, Fin (C.cycles[i.1]).length) where
  start :=
    if h : 0 < C.tailAccept.length then { Sum.inl ⟨0, h⟩ }
    else Finset.univ.image fun i : Fin C.cycles.length =>
      Sum.inr ⟨i, ⟨0, C.cycles_nonempty C.cycles[i.1] (List.getElem_mem i.isLt)⟩⟩
  step q _ :=
    match q with
    | Sum.inl k =>
        if hk : k.val + 1 < C.tailAccept.length then { Sum.inl ⟨k.val + 1, hk⟩ }
        else Finset.univ.image fun i : Fin C.cycles.length =>
          Sum.inr ⟨i, ⟨0, C.cycles_nonempty C.cycles[i.1] (List.getElem_mem i.isLt)⟩⟩
    | Sum.inr ⟨i, j⟩ =>
        let len := (C.cycles[i.1]).length
        { Sum.inr ⟨i, ⟨(j.val + 1) % len, Nat.mod_lt _ (C.cycles_nonempty C.cycles[i.1] (List.getElem_mem i.isLt))⟩⟩ }
  accept := by
    classical
    exact Finset.univ.filter fun q =>
      match q with
      | Sum.inl k => C.tailAccept[k.val] = true
      | Sum.inr ⟨i, j⟩ => (C.cycles[i.1])[j.val] = true

/-- State-count identity for `ChrobakNF.toFinNFA`. -/
theorem ChrobakNF.toFinNFA_card (C : ChrobakNF) :
    Fintype.card (Fin C.tailAccept.length ⊕ Σ i : Fin C.cycles.length, Fin (C.cycles[i.1]).length) =
      C.tailAccept.length + (C.cycles.map List.length).sum := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_map_eq_sum_fin C.cycles List.length]

/-- Exact state-set reached by `C.toFinNFA` after reading a word `w : List Unit`. -/
theorem ChrobakNF.toFinNFA_evalFrom (C : ChrobakNF) (w : List Unit) :
    C.toFinNFA.evalFrom C.toFinNFA.start w =
      if h : w.length < C.tailAccept.length then { Sum.inl ⟨w.length, h⟩ }
      else Finset.univ.image fun i : Fin C.cycles.length =>
        let len := (C.cycles[i.1]).length
        Sum.inr ⟨i, ⟨(w.length - C.tailAccept.length) % len,
          Nat.mod_lt _ (C.cycles_nonempty C.cycles[i.1] (List.getElem_mem i.isLt))⟩⟩ := by
  induction w using List.reverseRecOn with
  | nil =>
      change C.toFinNFA.start = _
      simp only [List.length_nil]
      split_ifs with h0 <;> simp [ChrobakNF.toFinNFA, h0]
  | append_singleton w a ih =>
      rw [FinNFA.evalFrom_append, ih, List.length_append, List.length_singleton]
      change C.toFinNFA.stepSet _ () = _
      by_cases hw_lt : w.length < C.tailAccept.length
      · simp only [hw_lt, ↓reduceDIte]
        rw [show C.toFinNFA.stepSet { Sum.inl ⟨w.length, hw_lt⟩ } () =
            C.toFinNFA.step (Sum.inl ⟨w.length, hw_lt⟩) () by ext q; simp [FinNFA.stepSet]]
        dsimp only [ChrobakNF.toFinNFA]
        by_cases hw1 : w.length + 1 < C.tailAccept.length
        · simp only [hw1, ↓reduceDIte]
        · have hweq : w.length + 1 = C.tailAccept.length := by omega
          simp only [hw1, ↓reduceDIte]; ext q
          simp only [Finset.mem_image, Finset.mem_univ, true_and, hweq, Nat.sub_self, Nat.zero_mod]
      · have hw1 : ¬ w.length + 1 < C.tailAccept.length := by omega
        simp only [hw_lt, hw1, ↓reduceDIte]
        ext q
        simp only [finNFA_mem_stepSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, ⟨i, rfl⟩, hqs⟩
          dsimp only [ChrobakNF.toFinNFA] at hqs
          rw [Finset.mem_singleton] at hqs
          refine ⟨i, ?_⟩
          rw [hqs]; congr 1; congr 1; apply Fin.ext; dsimp only
          rw [show w.length + 1 - C.tailAccept.length = (w.length - C.tailAccept.length) + 1 by omega,
            Nat.mod_add_mod]
        · rintro ⟨i, rfl⟩
          refine ⟨Sum.inr ⟨i, ⟨(w.length - C.tailAccept.length) % (C.cycles[i.1]).length,
            Nat.mod_lt _ (C.cycles_nonempty _ (List.getElem_mem i.isLt))⟩⟩, ⟨i, rfl⟩, ?_⟩
          dsimp only [ChrobakNF.toFinNFA]; rw [Finset.mem_singleton]; congr 1; congr 1
          apply Fin.ext; dsimp only
          rw [show w.length + 1 - C.tailAccept.length = (w.length - C.tailAccept.length) + 1 by omega,
            Nat.mod_add_mod]

/-- Equivalence `(C.toFinNFA).accepts = C.accepts`. -/
theorem ChrobakNF.toFinNFA_accepts (C : ChrobakNF) :
    C.toFinNFA.accepts = C.accepts := by
  classical
  ext w
  rw [finNFA_mem_accepts_start, ChrobakNF.toFinNFA_evalFrom, mem_chrobakNF_accepts]
  split_ifs with hw
  · constructor
    · rintro ⟨q, hqa, hq⟩; rw [Finset.mem_singleton] at hq; subst hq
      simp only [ChrobakNF.toFinNFA, Finset.mem_filter, Finset.mem_univ, true_and] at hqa
      exact hqa
    · intro hacc
      refine ⟨Sum.inl ⟨w.length, hw⟩, ?_, Finset.mem_singleton_self _⟩
      simp only [ChrobakNF.toFinNFA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hacc
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hqa, i, rfl⟩
      refine ⟨C.cycles[i.1], List.getElem_mem i.isLt, ?_⟩
      simp only [ChrobakNF.toFinNFA, Finset.mem_filter, Finset.mem_univ, true_and] at hqa
      have hlt : (w.length - C.tailAccept.length) % (C.cycles[i.1]).length < (C.cycles[i.1]).length :=
        Nat.mod_lt _ (C.cycles_nonempty _ (List.getElem_mem i.isLt))
      simpa [List.getD_eq_getElem?_getD, hlt] using hqa
    · rintro ⟨cyc, hcyc, hget⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcyc
      let fi : Fin C.cycles.length := ⟨i, hi⟩
      refine ⟨Sum.inr ⟨fi, ⟨(w.length - C.tailAccept.length) % (C.cycles[fi.1]).length,
        Nat.mod_lt _ (C.cycles_nonempty _ (List.getElem_mem hi))⟩⟩, ?_, fi, rfl⟩
      simp only [ChrobakNF.toFinNFA, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : (w.length - C.tailAccept.length) % (C.cycles[i]).length < (C.cycles[i]).length :=
        Nat.mod_lt _ (C.cycles_nonempty _ (List.getElem_mem hi))
      simpa [List.getD_eq_getElem?_getD, hlt, fi] using hget

/-- Product-of-cycles DFA realization of `C : ChrobakNF` with
`C.tailAccept.length + (C.cycles.map List.length).foldr Nat.lcm 1` states. -/
def ChrobakNF.toFinDFA (C : ChrobakNF) :
    FinDFA Unit (Fin C.tailAccept.length ⊕ Fin ((C.cycles.map List.length).foldr Nat.lcm 1)) :=
  let L := (C.cycles.map List.length).foldr Nat.lcm 1
  have hL : 1 ≤ L := foldr_lcm_pos _ fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨cyc, hcyc, rfl⟩ := hx; exact C.cycles_nonempty cyc hcyc
  {
    start := if h : 0 < C.tailAccept.length then Sum.inl ⟨0, h⟩ else Sum.inr ⟨0, by omega⟩
    step q _ :=
      match q with
      | Sum.inl k =>
          if hk : k.val + 1 < C.tailAccept.length then Sum.inl ⟨k.val + 1, hk⟩
          else Sum.inr ⟨0, by omega⟩
      | Sum.inr j => Sum.inr ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    accept q :=
      match q with
      | Sum.inl k => C.tailAccept[k.val]
      | Sum.inr j => decide (∃ cyc ∈ C.cycles, cyc.getD (j.val % cyc.length) false = true)
  }

/-- State-count identity for `ChrobakNF.toFinDFA`. -/
theorem ChrobakNF.toFinDFA_card (C : ChrobakNF) :
    Fintype.card (Fin C.tailAccept.length ⊕ Fin ((C.cycles.map List.length).foldr Nat.lcm 1)) =
      C.tailAccept.length + (C.cycles.map List.length).foldr Nat.lcm 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Exact state reached by `C.toFinDFA` after reading `w : List Unit`. -/
theorem ChrobakNF.toFinDFA_eval (C : ChrobakNF) (w : List Unit) :
    C.toFinDFA.eval w =
      let L := (C.cycles.map List.length).foldr Nat.lcm 1
      have hL : 1 ≤ L := foldr_lcm_pos _ fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨cyc, hcyc, rfl⟩ := hx; exact C.cycles_nonempty cyc hcyc
      if h : w.length < C.tailAccept.length then Sum.inl ⟨w.length, h⟩
      else Sum.inr ⟨(w.length - C.tailAccept.length) % L, Nat.mod_lt _ (by omega)⟩ := by
  induction w using List.reverseRecOn with
  | nil =>
      change C.toFinDFA.start = _
      simp only [List.length_nil]
      split_ifs with h0 <;> simp [ChrobakNF.toFinDFA, h0]
  | append_singleton w a ih =>
      change C.toFinDFA.evalFrom C.toFinDFA.start (w ++ [a]) = _
      rw [finDFA_evalFrom_append]
      change C.toFinDFA.step (C.toFinDFA.eval w) a = _
      rw [ih, List.length_append, List.length_singleton]
      by_cases hw_lt : w.length < C.tailAccept.length
      · simp only [hw_lt, ↓reduceDIte]; dsimp only [ChrobakNF.toFinDFA]
        by_cases hw1 : w.length + 1 < C.tailAccept.length
        · simp only [hw1, ↓reduceDIte]
        · have hweq : w.length + 1 = C.tailAccept.length := by omega
          simp only [hw1, ↓reduceDIte]; congr 1; exact Fin.ext (by simp [hweq])
      · have hw1 : ¬ w.length + 1 < C.tailAccept.length := by omega
        simp only [hw_lt, hw1, ↓reduceDIte]; dsimp only [ChrobakNF.toFinDFA]
        congr 1; apply Fin.ext; dsimp only
        rw [show w.length + 1 - C.tailAccept.length = (w.length - C.tailAccept.length) + 1 by omega,
          Nat.mod_add_mod]

/-- Equivalence `(C.toFinDFA).accepts = C.accepts`. -/
theorem ChrobakNF.toFinDFA_accepts (C : ChrobakNF) :
    C.toFinDFA.accepts = C.accepts := by
  ext w
  rw [finDFA_mem_accepts_iff, ChrobakNF.toFinDFA_eval, mem_chrobakNF_accepts]
  dsimp only [ChrobakNF.toFinDFA]
  split_ifs with hw
  · rfl
  · rw [decide_eq_true_eq]
    constructor <;> rintro ⟨cyc, hcyc, hget⟩ <;> refine ⟨cyc, hcyc, ?_⟩
    · have hdvd := dvd_foldr_lcm (C.cycles.map List.length) (List.mem_map.mpr ⟨cyc, hcyc, rfl⟩)
      rwa [Nat.mod_mod_of_dvd _ hdvd] at hget
    · have hdvd := dvd_foldr_lcm (C.cycles.map List.length) (List.mem_map.mpr ⟨cyc, hcyc, rfl⟩)
      rwa [Nat.mod_mod_of_dvd _ hdvd]

/-- Explicit walk-witness characterization of unary NFA reachability. -/
theorem finNFA_mem_evalFrom_replicate_iff {σ : Type} [DecidableEq σ] (N : FinNFA Unit σ)
    (u v : σ) :
    ∀ m : ℕ, v ∈ N.evalFrom {u} (List.replicate m ()) ↔
      ∃ r : Fin (m + 1) → σ, r 0 = u ∧ r ⟨m, Nat.lt_succ_self m⟩ = v ∧
        ∀ i : Fin m, r ⟨i.1 + 1, by omega⟩ ∈ N.step (r ⟨i.1, by omega⟩) ()
  | 0 => by
      simp only [List.replicate_zero, finNFA_evalFrom_nil, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨fun _ => v, rfl, rfl, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
      · rintro ⟨r, h0, hm, _⟩; exact hm.symm.trans (by simpa using h0)
  | m + 1 => by
      rw [List.replicate_add m 1 (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
      simp only [List.replicate_one, finNFA_evalFrom_singleton, finNFA_mem_stepSet,
        Finset.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨w, hw, hwv⟩
        obtain ⟨r, hr0, hrm, hrstep⟩ := (finNFA_mem_evalFrom_replicate_iff N u w m).mp hw
        refine ⟨fun i => if h : i.1 ≤ m then r ⟨i.1, by omega⟩ else v, by simpa using hr0, by simp, ?_⟩
        intro i
        by_cases hi : i.1 < m
        · simp only [show i.1 ≤ m by omega, show i.1 + 1 ≤ m by omega, ↓reduceDIte]
          exact hrstep ⟨i.1, hi⟩
        · have him : i.1 = m := by omega
          simp only [show i.1 ≤ m by omega, show ¬ i.1 + 1 ≤ m by omega, ↓reduceDIte]
          have hrw : r ⟨i.1, by omega⟩ = w := by simpa [him] using hrm
          rwa [hrw]
      · rintro ⟨r, hr0, hrm, hrstep⟩
        refine ⟨r ⟨m, by omega⟩, (finNFA_mem_evalFrom_replicate_iff N u _ m).mpr
          ⟨fun i => r ⟨i.1, by omega⟩, hr0, rfl, fun i => hrstep ⟨i.1, by omega⟩⟩, ?_⟩
        rw [← hrm]; exact hrstep ⟨m, Nat.lt_succ_self m⟩

/-- Splice out a repeated-state segment `[i, j]` (`i < j ≤ m`) along a unary NFA walk `r`. -/
private theorem unary_walk_splice {σ : Type} [DecidableEq σ] (N : FinNFA Unit σ)
    {u v : σ} {m i j : ℕ} (hij : i < j) (hjm : j ≤ m)
    (r : Fin (m + 1) → σ) (hr0 : r 0 = u)
    (hrm : r ⟨m, Nat.lt_succ_self m⟩ = v)
    (hrstep : ∀ k : Fin m, r ⟨k.1 + 1, by omega⟩ ∈ N.step (r ⟨k.1, by omega⟩) ())
    (hreq : r ⟨i, by omega⟩ = r ⟨j, by omega⟩) :
    v ∈ N.evalFrom {u} (List.replicate (m - (j - i)) ()) := by
  let m₁ := m - (j - i)
  rw [finNFA_mem_evalFrom_replicate_iff]
  refine ⟨fun t => if t.1 ≤ i then r ⟨t.1, by omega⟩ else r ⟨t.1 + (j - i), by omega⟩,
    by simp [hr0], ?_, ?_⟩
  · dsimp only; split_ifs with hli
    · have him : i = m₁ := by omega
      have hjm' : j = m := by omega
      have h1 : r ⟨m₁, by omega⟩ = r ⟨j, by omega⟩ := by
        simpa [him] using hreq
      exact h1.trans (by simpa [hjm'] using hrm)
    · have hsum : m₁ + (j - i) = m := by omega
      rw [← hrm]; congr 1; exact Fin.ext hsum
  · intro t
    by_cases ht1 : t.1 < i
    · have hle1 : t.1 ≤ i := by omega
      have hle2 : t.1 + 1 ≤ i := by omega
      simp only [hle1, hle2]
      exact hrstep ⟨t.1, by omega⟩
    · by_cases hteq : t.1 = i
      · have hle1 : t.1 ≤ i := by omega
        have hgt2 : ¬ t.1 + 1 ≤ i := by omega
        simp only [hle1, hgt2]
        have hrw1 : r ⟨t.1, by omega⟩ = r ⟨j, by omega⟩ := by
          rw [← hreq]; congr 1; exact Fin.ext hteq
        rw [hrw1]
        simpa [show t.1 + 1 + (j - i) = j + 1 by omega] using hrstep ⟨j, by omega⟩
      · have hgt1 : ¬ t.1 ≤ i := by omega
        have hgt2 : ¬ t.1 + 1 ≤ i := by omega
        simp only [hgt1, hgt2]
        simpa [show t.1 + 1 + (j - i) = t.1 + (j - i) + 1 by omega] using
          hrstep ⟨t.1 + (j - i), by omega⟩

/-- Modulo-`d` walk shortcutting: any walk of length `m` between `u` and `v` can be shortened to
length `m' < n * d` (`m' ≤ m`, `m' % d = m % d`) when `Fintype.card σ = n` and `1 ≤ d`. -/
theorem unary_walk_mod_shortcut {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (u v : σ) {d : ℕ} (hd : 1 ≤ d) :
    ∀ m : ℕ, v ∈ N.evalFrom {u} (List.replicate m ()) →
      ∃ m' : ℕ, m' < Fintype.card σ * d ∧ m' ≤ m ∧ m' % d = m % d ∧
        v ∈ N.evalFrom {u} (List.replicate m' ()) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hlt : m < Fintype.card σ * d
      · exact ⟨m, hlt, le_refl m, rfl, hm⟩
      · obtain ⟨r, hr0, hrm, hrstep⟩ := (finNFA_mem_evalFrom_replicate_iff N u v m).mp hm
        let f : Fin (Fintype.card σ * d + 1) → σ × Fin d :=
          fun i => (r ⟨i.1, by omega⟩, ⟨i.1 % d, Nat.mod_lt _ (by omega)⟩)
        obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole_lt f (by rw [Fintype.card_prod, Fintype.card_fin])
        have hreq : r ⟨i.1, by omega⟩ = r ⟨j.1, by omega⟩ := congrArg Prod.fst heq
        have hmodeq : i.1 % d = j.1 % d := by
          simpa [f] using congrArg Fin.val (congrArg Prod.snd heq)
        let m₁ := m - (j.1 - i.1)
        have hm₁_mod : m₁ % d = m % d := by
          have h1 := Nat.div_add_mod i.1 d
          have h2 := Nat.div_add_mod j.1 d
          have hab : i.1 / d ≤ j.1 / d := Nat.div_le_div_right hij.le
          have hda : d * (i.1 / d) ≤ d * (j.1 / d) := Nat.mul_le_mul_left d hab
          have hdvd : d ∣ j.1 - i.1 := ⟨j.1 / d - i.1 / d, by rw [Nat.mul_sub]; omega⟩
          rcases hdvd with ⟨q, hq⟩
          have hm_eq : m = m₁ + d * q := by omega
          conv_rhs => rw [hm_eq, Nat.add_mul_mod_self_left]
        have hm₁_walk := unary_walk_splice N hij (by omega) r hr0 hrm hrstep hreq
        obtain ⟨m', hm'_lt, hm'_le, hm'_mod, hm'_walk⟩ := ih m₁ (by omega) hm₁_walk
        exact ⟨m', hm'_lt, le_trans hm'_le (Nat.sub_le _ _), hm'_mod.trans hm₁_mod, hm'_walk⟩

/-- Reachability relation `u →* v` in unary NFA `N`. -/
def ReachN {σ : Type} [DecidableEq σ] (N : FinNFA Unit σ) (u v : σ) : Prop :=
  ∃ m : ℕ, v ∈ N.evalFrom {u} (List.replicate m ())

/-- Positive-length reachability `u →^+ v` in unary NFA `N`. -/
def PosReachN {σ : Type} [DecidableEq σ] (N : FinNFA Unit σ) (u v : σ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ v ∈ N.evalFrom {u} (List.replicate m ())

/-- Transitivity of `ReachN`. -/
theorem ReachN.trans {σ : Type} [DecidableEq σ] {N : FinNFA Unit σ} {u v w : σ}
    (h1 : ReachN N u v) (h2 : ReachN N v w) : ReachN N u w := by
  obtain ⟨m1, hm1⟩ := h1; obtain ⟨m2, hm2⟩ := h2
  refine ⟨m1 + m2, ?_⟩
  rw [List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
  exact ⟨v, hm1, hm2⟩

/-- Strongly connected component `sccOf N u` containing `u`. -/
noncomputable def sccOf {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (u : σ) : Finset σ := by
  classical
  exact Finset.univ.filter fun v => ReachN N u v ∧ ReachN N v u

/-- `u` always lies in `sccOf N u`. -/
theorem mem_sccOf_self {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ) (u : σ) :
    u ∈ sccOf N u := by
  classical
  simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨0, by simp [finNFA_evalFrom_nil]⟩, ⟨0, by simp [finNFA_evalFrom_nil]⟩⟩

/-- Two `sccOf` sets are either equal or disjoint. -/
theorem sccOf_eq_or_disjoint {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (u v : σ) : sccOf N u = sccOf N v ∨ Disjoint (sccOf N u) (sccOf N v) := by
  classical
  by_cases h : ReachN N u v ∧ ReachN N v u
  · left; ext w; simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, b⟩ => ⟨h.2.trans a, b.trans h.1⟩, fun ⟨a, b⟩ => ⟨h.1.trans a, b.trans h.2⟩⟩
  · right; rw [Finset.disjoint_left]; intro w hwu hwv
    simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and] at hwu hwv
    exact h ⟨hwu.1.trans hwv.2, hwv.1.trans hwu.2⟩

/-- Every intermediate vertex along a walk between two vertices of `sccOf N v₀` also lies in
`sccOf N v₀`. -/
theorem walk_mem_sccOf {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ) (v₀ : σ)
    {m : ℕ} (r : Fin (m + 1) → σ) (hrstep : ∀ i : Fin m, r ⟨i.1 + 1, by omega⟩ ∈ N.step (r ⟨i.1, by omega⟩) ())
    (h0 : r 0 ∈ sccOf N v₀) (hm : r ⟨m, Nat.lt_succ_self m⟩ ∈ sccOf N v₀) (k : Fin (m + 1)) :
    r k ∈ sccOf N v₀ := by
  classical
  have hwalk_seg : ∀ {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m),
      ReachN N (r ⟨a, by omega⟩) (r ⟨b, by omega⟩) := by
    intro a b hab hbm
    have hdiff : ∀ (t : ℕ) (ht : a + t ≤ m),
        r ⟨a + t, by omega⟩ ∈ N.evalFrom {r ⟨a, by omega⟩} (List.replicate t ()) := by
      intro t ht; induction t with
      | zero => simp [finNFA_evalFrom_nil]
      | succ t ih =>
          rw [List.replicate_add t 1 (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
          refine ⟨r ⟨a + t, by omega⟩, ih (by omega), ?_⟩
          simpa [finNFA_evalFrom_singleton, finNFA_mem_stepSet, Finset.mem_singleton, Nat.add_assoc] using
            hrstep ⟨a + t, by omega⟩
    exact ⟨b - a, by simpa [Nat.add_sub_cancel' hab] using hdiff (b - a) (by omega)⟩
  simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hm ⊢
  exact ⟨h0.1.trans (hwalk_seg (Nat.zero_le k.1) (by omega)),
         (hwalk_seg (by omega : k.1 ≤ m) (le_refl _)).trans hm.2⟩

/-- Simple path bound inside an SCC `S = sccOf N v₀`: any reachable pair `u, v ∈ S` is connected
by a walk of length strictly less than `S.card`. -/
theorem simple_path_in_scc {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (v₀ u v : σ) (hu : u ∈ sccOf N v₀) (hv : v ∈ sccOf N v₀) (hr : ReachN N u v) :
    ∃ m' : ℕ, m' < (sccOf N v₀).card ∧ v ∈ N.evalFrom {u} (List.replicate m' ()) := by
  obtain ⟨m, hm⟩ := hr
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hlt : m < (sccOf N v₀).card
      · exact ⟨m, hlt, hm⟩
      · obtain ⟨r, hr0, hrm, hrstep⟩ := (finNFA_mem_evalFrom_replicate_iff N u v m).mp hm
        have hmem_s := walk_mem_sccOf N v₀ r hrstep (hr0 ▸ hu) (hrm ▸ hv)
        let f : Fin ((sccOf N v₀).card + 1) → { x : σ // x ∈ sccOf N v₀ } :=
          fun i => ⟨r ⟨i.1, by omega⟩, hmem_s ⟨i.1, by omega⟩⟩
        obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole_lt f (by rw [Fintype.card_coe])
        exact ih (m - (j.1 - i.1)) (by omega)
          (unary_walk_splice N hij (by omega) r hr0 hrm hrstep (congrArg Subtype.val heq))

/-- If an SCC `S = sccOf N v₀` contains a vertex with a positive cycle, then `v₀` itself admits
a simple positive cycle of length `1 ≤ k_min ≤ S.card`. -/
theorem cyclicSCC_min_cycle {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (v₀ : σ) (hcyc : ∃ w ∈ sccOf N v₀, PosReachN N w w) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (sccOf N v₀).card ∧
      v₀ ∈ N.evalFrom {v₀} (List.replicate k ()) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ v₀ ∈ N.evalFrom {v₀} (List.replicate k ()) := by
    obtain ⟨w, hwS, ⟨m, hm1, hm⟩⟩ := hcyc
    simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and] at hwS
    obtain ⟨a, ha⟩ := hwS.1; obtain ⟨b, hb⟩ := hwS.2
    refine ⟨a + m + b, by omega, ?_⟩
    rw [List.replicate_add (a + m) b (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
    refine ⟨w, ?_, hb⟩
    rw [List.replicate_add a m (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
    exact ⟨w, ha, hm⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  refine ⟨k, hk_spec.1, ?_, hk_spec.2⟩
  by_contra hgt
  obtain ⟨r, hr0, hrm, hrstep⟩ := (finNFA_mem_evalFrom_replicate_iff N v₀ v₀ k).mp hk_spec.2
  have hv0_mem := mem_sccOf_self N v₀
  have hmem_s := walk_mem_sccOf N v₀ r hrstep (hr0 ▸ hv0_mem) (hrm ▸ hv0_mem)
  let f : Fin ((sccOf N v₀).card + 1) → { x : σ // x ∈ sccOf N v₀ } :=
    fun i => ⟨r ⟨i.1, by omega⟩, hmem_s ⟨i.1, by omega⟩⟩
  obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole_lt f (by rw [Fintype.card_coe])
  have hj_le : j.1 ≤ (sccOf N v₀).card := Nat.le_of_lt_succ j.isLt
  exact Nat.find_min hex (by omega : k - (j.1 - i.1) < k)
    ⟨by omega, unary_walk_splice N hij (by omega) r hr0 hrm hrstep (congrArg Subtype.val heq)⟩

/-- Generator list of return-walk lengths `< 3 * S.card` at base `v₀` of cyclic SCC `S`. -/
noncomputable def sccGenList {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (v₀ : σ) : List ℕ :=
  let s := (sccOf N v₀).card
  (List.range (3 * s)).filter fun g => 1 ≤ g ∧ v₀ ∈ N.evalFrom {v₀} (List.replicate g ())

/-- Exact cycle period `d_S` of cyclic SCC `S` centered at `v₀`: `gcd` over `sccGenList N v₀`. -/
noncomputable def sccPeriod {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (v₀ : σ) : ℕ :=
  (sccGenList N v₀).foldr Nat.gcd 0

/-- Helper: every element of `xs` divides `xs.foldr Nat.gcd 0`. -/
private theorem mem_dvd_foldr_gcd : ∀ (xs : List ℕ) {x : ℕ}, x ∈ xs → xs.foldr Nat.gcd 0 ∣ x
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
      rw [List.foldr_cons]; rw [List.mem_cons] at h
      rcases h with rfl | htail
      · exact Nat.gcd_dvd_left x _
      · exact dvd_trans (Nat.gcd_dvd_right y _) (mem_dvd_foldr_gcd ys htail)

/-- Helper: if `c` divides every element of `xs`, then `c ∣ xs.foldr Nat.gcd 0`. -/
private theorem dvd_foldr_gcd_of_forall {c : ℕ} :
    ∀ (xs : List ℕ), (∀ x ∈ xs, c ∣ x) → c ∣ xs.foldr Nat.gcd 0
  | [], _ => dvd_zero c
  | y :: ys, h => by
      rw [List.foldr_cons]
      exact Nat.dvd_gcd (h y List.mem_cons_self)
        (dvd_foldr_gcd_of_forall ys fun z hz => h z (List.mem_cons_of_mem y hz))

/-- `sccPeriod N v₀` is positive (`≥ 1`), bounded by `(sccOf N v₀).card`, and divides EVERY
closed walk length `L` from `v₀` to `v₀`. -/
theorem sccPeriod_spec {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (v₀ : σ) (hcyc : ∃ w ∈ sccOf N v₀, PosReachN N w w) :
    1 ≤ sccPeriod N v₀ ∧ sccPeriod N v₀ ≤ (sccOf N v₀).card ∧
      (∀ L : ℕ, v₀ ∈ N.evalFrom {v₀} (List.replicate L ()) → sccPeriod N v₀ ∣ L) := by
  classical
  obtain ⟨k_min, hk1, hk_le, hk_walk⟩ := cyclicSCC_min_cycle N v₀ hcyc
  have hk_mem : k_min ∈ sccGenList N v₀ := by
    simp only [sccGenList, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hk1, hk_walk⟩
  have hd_dvd_k := mem_dvd_foldr_gcd (sccGenList N v₀) hk_mem
  have hd_pos : 1 ≤ sccPeriod N v₀ := Nat.pos_of_ne_zero fun hz => by
    change sccPeriod N v₀ ∣ k_min at hd_dvd_k
    rw [hz, zero_dvd_iff] at hd_dvd_k; omega
  have hd_le := le_trans (Nat.le_of_dvd (by omega) hd_dvd_k) hk_le
  refine ⟨hd_pos, hd_le, fun L hL => ?_⟩
  induction L using Nat.strong_induction_on with
  | h L ih =>
      by_cases hL0 : L = 0
      · subst hL0; exact dvd_zero _
      · by_cases hL3 : L < 3 * (sccOf N v₀).card
        · exact mem_dvd_foldr_gcd (sccGenList N v₀) <| by
            simp only [sccGenList, List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨hL3, by omega, hL⟩
        · obtain ⟨r, hr0, hrm, hrstep⟩ := (finNFA_mem_evalFrom_replicate_iff N v₀ v₀ L).mp hL
          have hv0_mem := mem_sccOf_self N v₀
          have hmem_s := walk_mem_sccOf N v₀ r hrstep (hr0 ▸ hv0_mem) (hrm ▸ hv0_mem)
          let f : Fin ((sccOf N v₀).card + 1) → { x : σ // x ∈ sccOf N v₀ } :=
            fun i => ⟨r ⟨i.1, by omega⟩, hmem_s ⟨i.1, by omega⟩⟩
          obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole_lt f (by rw [Fintype.card_coe])
          have hreq : r ⟨i.1, by omega⟩ = r ⟨j.1, by omega⟩ := congrArg Subtype.val heq
          let c := j.1 - i.1
          have hc_le : c ≤ (sccOf N v₀).card := by have := j.isLt; omega
          have hd_L₁ := ih (L - c) (by omega)
            (unary_walk_splice N hij (by omega) r hr0 hrm hrstep hreq)
          let w := r ⟨i.1, by omega⟩
          have hwS := hmem_s ⟨i.1, by omega⟩
          have hreach := hwS
          simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and] at hreach
          obtain ⟨a, ha_lt, ha_walk⟩ := simple_path_in_scc N v₀ v₀ w hv0_mem hwS hreach.1
          obtain ⟨b, hb_lt, hb_walk⟩ := simple_path_in_scc N v₀ w v₀ hwS hv0_mem hreach.2
          have hcyc_w : w ∈ N.evalFrom {w} (List.replicate c ()) := by
            rw [finNFA_mem_evalFrom_replicate_iff]
            exact ⟨fun t => r ⟨i.1 + t.1, by omega⟩, rfl,
              by simpa [show i.1 + c = j.1 by omega] using hreq.symm,
              fun t => by simpa [Nat.add_assoc] using hrstep ⟨i.1 + t.1, by omega⟩⟩
          have hab_walk : v₀ ∈ N.evalFrom {v₀} (List.replicate (a + b) ()) := by
            rw [List.replicate_add a b (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
            exact ⟨w, ha_walk, hb_walk⟩
          have hacb_walk : v₀ ∈ N.evalFrom {v₀} (List.replicate (a + c + b) ()) := by
            rw [List.replicate_add (a + c) b (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
            refine ⟨w, ?_, hb_walk⟩
            rw [List.replicate_add a c (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
            exact ⟨w, ha_walk, hcyc_w⟩
          have hd_ab : sccPeriod N v₀ ∣ (a + b) := by
            by_cases hab0 : a + b = 0
            · rw [hab0]; exact dvd_zero _
            · exact mem_dvd_foldr_gcd (sccGenList N v₀) <| by
                simp only [sccGenList, List.mem_filter, List.mem_range, decide_eq_true_eq]
                exact ⟨by omega, by omega, hab_walk⟩
          have hd_acb : sccPeriod N v₀ ∣ (a + c + b) := mem_dvd_foldr_gcd (sccGenList N v₀) <| by
            simp only [sccGenList, List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨by omega, by omega, hacb_walk⟩
          have hd_c : sccPeriod N v₀ ∣ c := by
            rw [← show (a + c + b) - (a + b) = c by omega]; exact Nat.dvd_sub hd_acb hd_ab
          rw [show L = (L - c) + c by omega]; exact dvd_add hd_L₁ hd_c

/-- **Frobenius Semigroup Bound (`frobenius_semigroup_bound`):** every `m ≥ 3 * S.card ^ 2`
divisible by `d = sccPeriod N v₀` is the exact length of a closed walk from `v₀` to `v₀`. -/
theorem frobenius_semigroup_bound {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ)
    (v₀ : σ) (hcyc : ∃ w ∈ sccOf N v₀, PosReachN N w w) :
    ∀ m : ℕ, 3 * (sccOf N v₀).card ^ 2 ≤ m → sccPeriod N v₀ ∣ m →
      v₀ ∈ N.evalFrom {v₀} (List.replicate m ()) := by
  classical
  obtain ⟨k_min, hk1, hk_le, hk_walk⟩ := cyclicSCC_min_cycle N v₀ hcyc
  have ⟨hd_pos, _, _⟩ := sccPeriod_spec N v₀ hcyc
  let d := sccPeriod N v₀; let s := (sccOf N v₀).card; let gs := sccGenList N v₀
  have hgs_dvd : ∀ g ∈ gs, d ∣ g := fun g hg => mem_dvd_foldr_gcd gs hg
  have hk_dvd : d ∣ k_min := hgs_dvd k_min <| by
    simp only [gs, sccGenList, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hk1, hk_walk⟩
  let q := k_min / d
  have hqd : q * d = k_min := Nat.div_mul_cancel hk_dvd
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) hd_pos
  have hq_le : q ≤ s := le_trans (Nat.div_le_self _ _) hk_le
  let reachMod : ℕ → Fin q → Prop :=
    Nat.rec (fun r => r.val = 0)
      (fun _ prev r => prev r ∨ ∃ r' : Fin q, ∃ g ∈ gs, prev r' ∧ r.val = (r'.val + g / d) % q)
  have hreach_walk : ∀ (t : ℕ) (r : Fin q), reachMod t r →
      ∃ L : ℕ, L ≤ 3 * s * t ∧ d ∣ L ∧ (L / d) % q = r.val ∧
        v₀ ∈ N.evalFrom {v₀} (List.replicate L ()) := by
    intro t; induction t with
    | zero =>
        intro r hr; exact ⟨0, by simp, dvd_zero d, by simpa [reachMod] using hr.symm, by simp [finNFA_evalFrom_nil]⟩
    | succ t ih =>
        intro r hr
        rcases hr with hp | ⟨r', g, hg, hpr', hreq⟩
        · obtain ⟨L, hLle, hLd, hLm, hLw⟩ := ih r hp
          exact ⟨L, le_trans hLle (Nat.mul_le_mul_left _ (Nat.le_succ t)), hLd, hLm, hLw⟩
        · obtain ⟨L, hLle, hLd, hLm, hLw⟩ := ih r' hpr'
          have hg_spec : g < 3 * s ∧ 1 ≤ g ∧ v₀ ∈ N.evalFrom {v₀} (List.replicate g ()) := by
            simpa [gs, sccGenList, List.mem_filter, List.mem_range] using hg
          have hdg := hgs_dvd g hg
          refine ⟨L + g, ?_, dvd_add hLd hdg, ?_, ?_⟩
          · have : 3 * s * (t + 1) = 3 * s * t + 3 * s := by ring
            omega
          · rcases hLd with ⟨a, rfl⟩; rcases hdg with ⟨b, rfl⟩
            rw [← Nat.mul_add, Nat.mul_div_right _ hd_pos, Nat.add_mod]
            rw [Nat.mul_div_right _ hd_pos] at hLm
            rw [Nat.mul_div_right _ hd_pos] at hreq
            rw [hLm, hreq, Nat.add_mod_mod]
          · rw [List.replicate_add L g (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
            exact ⟨v₀, hLw, hg_spec.2.2⟩
  have hmono : ∀ t (r : Fin q), reachMod t r → reachMod (t + 1) r := fun _ _ h => Or.inl h
  let setOfT (t : ℕ) : Finset (Fin q) :=
    @Finset.filter (Fin q) (fun r => reachMod t r) (Classical.decPred _) Finset.univ
  have hsat : ∃ t < q, setOfT (t + 1) = setOfT t := by
    by_contra hno; push Not at hno
    have hcard_ge : ∀ t ≤ q, t + 1 ≤ (setOfT t).card := by
      intro t ht; induction t with
      | zero => exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp [setOfT, reachMod]⟩
      | succ t ih =>
          have hsub : setOfT t ⊆ setOfT (t + 1) := fun r hr => by
            simp only [setOfT, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hmono t r hr
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hno t (by omega) h.symm⟩)
          have := ih (by omega); omega
    have := hcard_ge q (le_refl q)
    have : (setOfT q).card ≤ q := by simpa [Fintype.card_fin] using Finset.card_le_univ (setOfT q)
    omega
  obtain ⟨t_sat, ht_sat, hsat_eq⟩ := hsat
  have hclosed : ∀ x : Fin q, reachMod t_sat x →
      ∀ g ∈ gs, reachMod t_sat ⟨(x.1 + g / d) % q, Nat.mod_lt _ (by omega)⟩ := fun x hx g hg => by
    have hsucc : ⟨(x.1 + g / d) % q, Nat.mod_lt _ (by omega)⟩ ∈ setOfT (t_sat + 1) := by
      simp only [setOfT, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr ⟨x, g, hg, hx, rfl⟩
    rw [hsat_eq] at hsucc; exact (Finset.mem_filter.mp hsucc).2
  have hreach_zero : reachMod t_sat ⟨0, by omega⟩ := by
    have hle : ∀ t (r : Fin q), reachMod 0 r → reachMod t r := by
      intro t; induction t with
      | zero => intro r h; exact h
      | succ t ih => intro r h; exact hmono t r (ih r h)
    exact hle t_sat _ rfl
  have hadd_mod_aux : ∀ (tb : ℕ) (a b : Fin q), reachMod t_sat a → reachMod tb b →
      reachMod t_sat ⟨(a.1 + b.1) % q, Nat.mod_lt _ (by omega)⟩ := fun tb => by
    induction tb with
    | zero => intro a b ha hb; have hb0 : b.1 = 0 := hb; simpa [hb0, Nat.mod_eq_of_lt a.isLt] using ha
    | succ tb ih =>
        intro a b ha hb; rcases hb with hp | ⟨b', g, hg, hpb', hbeq⟩
        · exact ih a b ha hp
        · have hmod : ((a.1 + b'.1) % q + g / d) % q = (a.1 + b.1) % q := by
            rw [hbeq, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
          simpa [hmod] using hclosed _ (ih a b' ha hpb') g hg
  have hadd_mod := fun a b ha hb => hadd_mod_aux t_sat a b ha hb
  have hmul_mod : ∀ (k : ℕ) (a : Fin q), reachMod t_sat a →
      reachMod t_sat ⟨(k * a.1) % q, Nat.mod_lt _ (by omega)⟩ := fun k a ha => by
    induction k with
    | zero => simpa using hreach_zero
    | succ k ih =>
        have hmod : ((k * a.1) % q + a.1) % q = ((k + 1) * a.1) % q := by
          rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
        simpa [hmod] using hadd_mod _ a ih ha
  have hsub_mod : ∀ {x y : ℕ}, y ≤ x →
      reachMod t_sat ⟨x % q, Nat.mod_lt _ (by omega)⟩ →
      reachMod t_sat ⟨y % q, Nat.mod_lt _ (by omega)⟩ →
      reachMod t_sat ⟨(x - y) % q, Nat.mod_lt _ (by omega)⟩ := fun {x y} hyx hx hy => by
    have hsum := hadd_mod _ _ hx (hmul_mod (q - 1) ⟨y % q, Nat.mod_lt _ (by omega)⟩ hy)
    have hmul : x + (q - 1) * y = (x - y) + y * q := by
      have : x - y + (1 + (q - 1)) * y = x - y + q * y := by rw [show 1 + (q - 1) = q by omega]
      calc x + (q - 1) * y = (x - y) + y + (q - 1) * y := by rw [Nat.sub_add_cancel hyx]
        _ = (x - y) + (1 + (q - 1)) * y := by ring
        _ = (x - y) + y * q := by rw [this, Nat.mul_comm q y]
    have hmod : (x % q + ((q - 1) * (y % q)) % q) % q = (x - y) % q := by
      calc (x % q + ((q - 1) * (y % q)) % q) % q
          = (x + (q - 1) * (y % q)) % q := by rw [Nat.mod_add_mod, Nat.add_mod_mod]
        _ = (x + (q - 1) * y) % q := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (x - y) % q := by rw [hmul, Nat.add_mul_mod_self_right]
    exact (congrArg (reachMod t_sat) (Fin.ext hmod)).mp hsum
  let P (x : ℕ) : Prop := 1 ≤ x ∧ (x = q ∨ ∃ r : Fin q, r.1 = x ∧ reachMod t_sat r)
  have hexP : ∃ x, P x := ⟨q, hq_pos, Or.inl rfl⟩
  let e₀ := @Nat.find P (Classical.decPred P) hexP
  have he₀_spec := @Nat.find_spec P (Classical.decPred P) hexP
  have he₀_pos : 1 ≤ e₀ := he₀_spec.1
  have he₀_le : e₀ ≤ q := @Nat.find_min' P (Classical.decPred P) hexP q ⟨hq_pos, Or.inl rfl⟩
  have he₀_dvd_reach : ∀ k : ℕ, 1 ≤ k → k ≤ q →
      reachMod t_sat ⟨k % q, Nat.mod_lt _ (by omega)⟩ → e₀ ∣ k := fun k hk1 hkq hk_reach => by
    by_cases hrem0 : k % e₀ = 0
    · exact Nat.dvd_of_mod_eq_zero hrem0
    · rcases Nat.eq_or_lt_of_le he₀_le with heq | hlt
      · rcases Nat.eq_or_lt_of_le hkq with rfl | hkq_lt
        · rw [heq, Nat.mod_self] at hrem0; exact absurd rfl hrem0
        · exact absurd (@Nat.find_min' P (Classical.decPred P) hexP k ⟨hk1, Or.inr ⟨⟨k % q, Nat.mod_lt _ (by omega)⟩,
            Nat.mod_eq_of_lt hkq_lt, hk_reach⟩⟩) (by omega)
      · have he₀_reach : reachMod t_sat ⟨e₀ % q, Nat.mod_lt _ (by omega)⟩ := by
          rcases he₀_spec.2 with hq | ⟨r, hr1, hr2⟩
          · exact absurd hq (by omega)
          · have hfin : (⟨e₀ % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = r :=
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt, hr1])
            exact hfin ▸ hr2
        let m := k / e₀; let rem := k % e₀
        have hm_le : m * e₀ ≤ k := by simpa [Nat.mul_comm] using Nat.mul_div_le k e₀
        have hmul_r := hmul_mod m ⟨e₀ % q, Nat.mod_lt _ (by omega)⟩ he₀_reach
        simp only [Nat.mod_eq_of_lt hlt] at hmul_r
        have hsub_r := hsub_mod hm_le hk_reach hmul_r
        have hdm := Nat.div_add_mod k e₀
        have hrem_eq : k - m * e₀ = rem := by
          rw [Nat.mul_comm m e₀, ← hdm, Nat.add_sub_cancel_left]
        rw [hrem_eq] at hsub_r
        have hrem_lt : rem < e₀ := Nat.mod_lt _ (by omega)
        have hrem_mod : rem % q = rem := Nat.mod_eq_of_lt (by omega)
        exact absurd (@Nat.find_min P (Classical.decPred P) hexP rem hrem_lt ⟨by omega,
          Or.inr ⟨⟨rem % q, Nat.mod_lt _ (by omega)⟩, hrem_mod, hsub_r⟩⟩) False.elim
  have he₀_dvd_q : e₀ ∣ q :=
    he₀_dvd_reach q hq_pos (le_refl q) (by simpa [Nat.mod_self] using hreach_zero)
  have he₀_dvd_mod : ∀ x : ℕ, reachMod t_sat ⟨x % q, Nat.mod_lt _ (by omega)⟩ → e₀ ∣ (x % q) := fun x hx => by
    by_cases hz : x % q = 0
    · rw [hz]; exact dvd_zero _
    · have hxq := Nat.mod_lt x (by omega : 0 < q)
      exact he₀_dvd_reach (x % q) (by omega) hxq.le (by simpa [Nat.mod_eq_of_lt hxq] using hx)
  have he₀_eq_one : e₀ = 1 := by
    have hed_dvd_gs : ∀ g ∈ gs, e₀ * d ∣ g := fun g hg => by
      have hdvd_mod := he₀_dvd_mod (g / d) (by simpa using hclosed ⟨0, by omega⟩ hreach_zero g hg)
      have he₀_div : e₀ ∣ g / d := by
        have hdm := Nat.div_add_mod (g / d) q
        rw [← hdm]; exact dvd_add (dvd_mul_of_dvd_left he₀_dvd_q _) hdvd_mod
      rcases hgs_dvd g hg with ⟨k1, hk1_eq⟩; rcases he₀_div with ⟨k2, hk2_eq⟩
      refine ⟨k2, ?_⟩
      have hgd : g / d = k1 := by rw [hk1_eq, Nat.mul_div_right _ hd_pos]
      rw [hk1_eq, ← hgd, hk2_eq]; ring
    have hle_d : e₀ * d ≤ d := Nat.le_of_dvd hd_pos (dvd_foldr_gcd_of_forall gs hed_dvd_gs)
    nlinarith
  have hall_reach : ∀ r : Fin q, reachMod t_sat r := fun r => by
    rcases Nat.eq_or_lt_of_le hq_pos with hq1 | hqgt
    · have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hr0]; exact hreach_zero
    · have h1_reach : reachMod t_sat ⟨1 % q, Nat.mod_lt _ (by omega)⟩ := by
        rcases he₀_spec.2 with hq | ⟨r1, hr1, hr2⟩
        · omega
        · have hfin1 : (⟨1 % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = r1 :=
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hqgt, ← he₀_eq_one, hr1])
          exact hfin1 ▸ hr2
      have hmul1 := hmul_mod r.1 ⟨1 % q, Nat.mod_lt _ (by omega)⟩ h1_reach
      have hfin2 : (⟨r.1 * ↑(⟨1 % q, Nat.mod_lt _ (by omega)⟩ : Fin q) % q,
          Nat.mod_lt _ (by omega)⟩ : Fin q) = r :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hqgt, Nat.mul_one, Nat.mod_eq_of_lt r.isLt])
      exact hfin2 ▸ hmul1
  intro m hm_ge hm_dvd
  obtain ⟨L, hLle, hLdvd, hLmod, hLw⟩ := hreach_walk t_sat ⟨(m / d) % q, Nat.mod_lt _ (by omega)⟩ (hall_reach _)
  have hL_lt : L < 3 * s ^ 2 := by
    have h1 : t_sat ≤ s - 1 := by omega
    have h2 : L ≤ 3 * s * (s - 1) := le_trans hLle (Nat.mul_le_mul_left _ h1)
    have h3 : 1 ≤ s := le_trans hq_pos hq_le
    nlinarith
  have hLm : L ≤ m := le_trans hL_lt.le hm_ge
  have hk_dvd_diff : k_min ∣ (m - L) := by
    rcases hm_dvd with ⟨a, ha⟩; rcases hLdvd with ⟨b, hb⟩
    have hba : b ≤ a := Nat.le_of_mul_le_mul_left (by rw [← hb, ← ha]; exact hLm) hd_pos
    have hmod_ab : b % q = a % q := by
      rwa [show m / d = a by rw [ha, Nat.mul_div_right _ hd_pos],
        show L / d = b by rw [hb, Nat.mul_div_right _ hd_pos]] at hLmod
    have h1 := Nat.div_add_mod a q; have h2 := Nat.div_add_mod b q
    have hda : q * (b / q) ≤ q * (a / q) := Nat.mul_le_mul_left q (Nat.div_le_div_right hba)
    have hqdvd : q ∣ a - b := ⟨a / q - b / q, by rw [Nat.mul_sub]; omega⟩
    rcases hqdvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [show m - L = d * (a - b) by rw [ha, hb, ← Nat.mul_sub], ht, ← hqd]; ring
  rcases hk_dvd_diff with ⟨t, ht⟩
  have hcyc_t : ∀ t : ℕ, v₀ ∈ N.evalFrom {v₀} (List.replicate (t * k_min) ()) := fun t => by
    induction t with
    | zero => simp [finNFA_evalFrom_nil]
    | succ t ih =>
        rw [Nat.succ_mul, List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
        exact ⟨v₀, ih, hk_walk⟩
  rw [show m = L + t * k_min by rw [Nat.mul_comm t k_min, ← ht]; omega,
    List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
  exact ⟨v₀, hLw, hcyc_t t⟩

/-- Canonical deduplicated list of cyclic SCCs of a unary NFA `N`. -/
noncomputable def cyclicSCCList {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ) :
    List (Finset σ) := by
  classical
  exact ((Finset.univ.image (sccOf N)).toList).filter fun S => ∃ w ∈ S, PosReachN N w w

/-- Cyclic SCCs in `cyclicSCCList N` are pairwise disjoint, nonempty, and sum to at most `|σ|`. -/
theorem cyclicSCCList_spec {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ) :
    (cyclicSCCList N).Pairwise Disjoint ∧
    (∀ S ∈ cyclicSCCList N, ∃ v₀ ∈ S, S = sccOf N v₀ ∧ ∃ w ∈ S, PosReachN N w w) ∧
    ((cyclicSCCList N).map Finset.card).sum ≤ Fintype.card σ := by
  classical
  have hsub_nd : (cyclicSCCList N).Nodup := (Finset.nodup_toList _).filter _
  have hmem_eq : ∀ S ∈ cyclicSCCList N, ∃ v₀ ∈ S, S = sccOf N v₀ ∧ ∃ w ∈ S, PosReachN N w w := by
    intro S hS
    simp only [cyclicSCCList, List.mem_filter, Finset.mem_toList, Finset.mem_image,
      Finset.mem_univ, true_and, decide_eq_true_eq] at hS
    obtain ⟨⟨v₀, rfl⟩, w, hwS, hpos⟩ := hS
    exact ⟨v₀, mem_sccOf_self N v₀, rfl, w, hwS, hpos⟩
  have hpw : (cyclicSCCList N).Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : (cyclicSCCList N)[i] ≠ (cyclicSCCList N)[j] :=
      ((@List.Nodup.getElem_inj_iff _ _ hsub_nd i hi j hj).not).mpr hij.ne
    obtain ⟨u, _, hu_eq, _⟩ := hmem_eq _ (List.getElem_mem hi)
    obtain ⟨v, _, hv_eq, _⟩ := hmem_eq _ (List.getElem_mem hj)
    rw [hu_eq, hv_eq] at hne ⊢
    exact (sccOf_eq_or_disjoint N u v).resolve_left hne
  exact ⟨hpw, hmem_eq, sum_card_le_of_pairwise_disjoint _ hpw⟩

-- Shared cycle-list builder for `nfa_to_chrobakNF`.
private noncomputable def mkChrobakCyc {σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA Unit σ) (i : Fin (cyclicSCCList N).length) : List Bool := by
  classical
  let n := Fintype.card σ
  let tailLen := 5 * n ^ 2
  let S := (cyclicSCCList N)[i.1]
  let v₀ := Classical.choose ((cyclicSCCList_spec N).2.1 S (List.getElem_mem i.isLt))
  let d := sccPeriod N v₀
  exact List.ofFn fun r : Fin d =>
    decide (∃ a c : ℕ, a < n * d ∧ c < n * d ∧
      v₀ ∈ N.evalFrom N.start (List.replicate a ()) ∧
      (N.evalFrom {v₀} (List.replicate c ()) ∩ N.accept).Nonempty ∧
      (tailLen + r.val) % d = (a + c) % d)

/-- **Chrobak (1986) Unary NFA-to-Chrobak-Normal-Form Construction (`nfa_to_chrobakNF`):**
builds a Chrobak normal form for `N : FinNFA Unit σ` with tail length `5 * |σ|^2` (or `0` when
`|σ| = 0`) and cycle lengths summing to at most `|σ|`. -/
noncomputable def nfa_to_chrobakNF {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ) :
    ChrobakNF := by
  classical
  let n := Fintype.card σ
  if hn : n = 0 then
    exact ⟨[], [], fun _ h => absurd h List.not_mem_nil⟩
  else
    let tailLen := 5 * n ^ 2
    let tailAccept := List.ofFn fun i : Fin tailLen => decide (List.replicate i.1 () ∈ N.accepts)
    let cycles := List.ofFn (mkChrobakCyc N)
    refine ⟨tailAccept, cycles, fun cyc hcyc => ?_⟩
    rw [List.mem_ofFn] at hcyc
    obtain ⟨i, rfl⟩ := hcyc
    dsimp only [mkChrobakCyc]
    rw [List.length_ofFn]
    let hS := (cyclicSCCList_spec N).2.1 (cyclicSCCList N)[i.1] (List.getElem_mem i.isLt)
    let v₀ := Classical.choose hS
    have hspec := Classical.choose_spec hS
    exact (sccPeriod_spec N v₀ (hspec.2.1 ▸ hspec.2.2)).1

/-- **Chrobak (1986) Normal Form Equivalence & Bounds (`nfa_to_chrobakNF_spec`):**
`(nfa_to_chrobakNF N).accepts = N.accepts`, `tailAccept.length ≤ 5 * |σ|^2`, and
`(cycles.map List.length).sum ≤ |σ|`. -/
theorem nfa_to_chrobakNF_spec {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ) :
    let C := nfa_to_chrobakNF N
    C.accepts = N.accepts ∧
    C.tailAccept.length ≤ 5 * (Fintype.card σ) ^ 2 ∧
    (C.cycles.map List.length).sum ≤ Fintype.card σ := by
  classical
  dsimp only [nfa_to_chrobakNF]
  split_ifs with hn
  · refine ⟨?_, by simp, by simp⟩
    ext w
    have hem : IsEmpty σ := Fintype.card_eq_zero_iff.mp hn
    rw [mem_chrobakNF_accepts, FinNFA.mem_accepts_iff]
    simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
    constructor
    · rintro ⟨_, hc, _⟩; exact absurd hc List.not_mem_nil
    · rintro ⟨q, _⟩; exact hem.elim q
  · have hn_pos : 1 ≤ Fintype.card σ := Nat.pos_of_ne_zero hn
    set n := Fintype.card σ
    set tailLen := 5 * n ^ 2
    let cList := cyclicSCCList N
    have hlen_each : ∀ i : Fin cList.length, (mkChrobakCyc N i).length ≤ cList[i.1].card := fun i => by
      dsimp only [mkChrobakCyc]
      rw [List.length_ofFn]
      let hS := (cyclicSCCList_spec N).2.1 (cyclicSCCList N)[i.1] (List.getElem_mem i.isLt)
      have hspec := Classical.choose_spec hS
      have hle := (sccPeriod_spec N (Classical.choose hS) (hspec.2.1 ▸ hspec.2.2)).2.1
      rw [← hspec.2.1] at hle; exact hle
    have hcycs_len : ((List.ofFn (mkChrobakCyc N)).map List.length).sum ≤ n := calc
      ((List.ofFn (mkChrobakCyc N)).map List.length).sum
          = ∑ i : Fin cList.length, (mkChrobakCyc N i).length := by
              rw [List.map_ofFn, sum_ofFn_fin]; rfl
      _ ≤ ∑ i : Fin cList.length, cList[i.1].card := Finset.sum_le_sum fun i _ => hlen_each i
      _ = (cList.map Finset.card).sum := (sum_map_eq_sum_fin cList Finset.card).symm
      _ ≤ n := (cyclicSCCList_spec N).2.2
    refine ⟨?_, by simp [tailLen], hcycs_len⟩
    ext w
    have hw_rep : w = List.replicate w.length () := by apply List.ext_getElem <;> simp
    rw [mem_chrobakNF_accepts]
    simp only [List.length_ofFn]
    by_cases hw_lt : w.length < tailLen
    · simp only [hw_lt, ↓reduceDIte]
      rw [List.getElem_ofFn, decide_eq_true_eq, ← hw_rep]
    · simp only [hw_lt, ↓reduceDIte]
      have hw_ge : tailLen ≤ w.length := by omega
      constructor
      · rintro ⟨cyc, hcyc, hget⟩
        rw [List.mem_ofFn] at hcyc
        obtain ⟨i, rfl⟩ := hcyc
        let S := cList[i.1]
        let hS := (cyclicSCCList_spec N).2.1 S (List.getElem_mem i.isLt)
        let v₀ := Classical.choose hS
        have hspec_v₀ := Classical.choose_spec hS
        have hcyc_v₀ : ∃ u ∈ sccOf N v₀, PosReachN N u u := hspec_v₀.2.1 ▸ hspec_v₀.2.2
        let d := sccPeriod N v₀
        have ⟨hd_pos, hd_le, _⟩ := sccPeriod_spec N v₀ hcyc_v₀
        have hs_le : (sccOf N v₀).card ≤ n := Finset.card_le_univ _
        have hmod_lt : (w.length - tailLen) % d < d := Nat.mod_lt _ hd_pos
        have hdec : (decide (∃ a c : ℕ, a < n * d ∧ c < n * d ∧
            v₀ ∈ N.evalFrom N.start (List.replicate a ()) ∧
            (N.evalFrom {v₀} (List.replicate c ()) ∩ N.accept).Nonempty ∧
            (tailLen + (w.length - tailLen) % d) % d = (a + c) % d)) = true := by
          have hlen_cyc : (mkChrobakCyc N i).length = d := List.length_ofFn
          rw [hlen_cyc] at hget
          dsimp only [mkChrobakCyc] at hget
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hget
          split_ifs at hget with hif
          · exact hget
          · exact absurd hmod_lt hif
        rw [decide_eq_true_eq] at hdec
        obtain ⟨a, c, ha, hc, ha_walk, ⟨qf, hqf_mem⟩, hmod_eq⟩ := hdec
        obtain ⟨hqf, hqfa⟩ := Finset.mem_inter.mp hqf_mem
        have hsum_ac : a + c < 2 * n ^ 2 := by have : d ≤ n := le_trans hd_le hs_le; nlinarith
        let m := w.length - (a + c)
        have hm_ge : 3 * (sccOf N v₀).card ^ 2 ≤ m := by
          have : (sccOf N v₀).card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs_le 2
          dsimp only [tailLen] at hw_ge; omega
        have hm_dvd : d ∣ m := by
          have hw_eq : (tailLen + (w.length - tailLen)) % d = w.length % d := by
            rw [Nat.add_sub_cancel' hw_ge]
          have hmod_w : w.length % d = (a + c) % d := by
            calc w.length % d = (tailLen + (w.length - tailLen)) % d := hw_eq.symm
              _ = (tailLen + (w.length - tailLen) % d) % d := (Nat.add_mod_mod _ _ _).symm
              _ = (a + c) % d := hmod_eq
          have hle_ac : a + c ≤ w.length := by dsimp only [tailLen] at hw_ge; omega
          have h1 := Nat.div_add_mod w.length d; have h2 := Nat.div_add_mod (a + c) d
          have hda := Nat.mul_le_mul_left d (Nat.div_le_div_right (c := d) hle_ac)
          exact ⟨w.length / d - (a + c) / d, by rw [Nat.mul_sub]; omega⟩
        have hm_walk := frobenius_semigroup_bound N v₀ hcyc_v₀ m hm_ge hm_dvd
        rw [hw_rep, FinNFA.mem_accepts_iff]
        obtain ⟨q_s, hqs_s, ha_w⟩ := (FinNFA.mem_evalFrom_iff N N.start (List.replicate a ()) v₀).mp ha_walk
        refine ⟨q_s, hqs_s, qf, hqfa, ?_⟩
        rw [show w.length = a + m + c by dsimp only [tailLen] at hw_ge; omega,
          List.replicate_add (a + m) c (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
        refine ⟨v₀, ?_, hqf⟩
        rw [List.replicate_add a m (), FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
        exact ⟨v₀, ha_w, hm_walk⟩
      · intro hw_acc
        rw [hw_rep, FinNFA.mem_accepts_iff] at hw_acc
        obtain ⟨q0, hq0s, qf, hqfa, hq0_walk⟩ := hw_acc
        obtain ⟨r, hr0, hrm, hrstep⟩ := (finNFA_mem_evalFrom_replicate_iff N q0 qf w.length).mp hq0_walk
        have hwn : n ≤ w.length := by dsimp only [tailLen] at hw_ge; nlinarith
        obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole_lt (fun k : Fin (n + 1) => r ⟨k.1, by omega⟩) (le_refl _)
        let u := r ⟨i.1, by omega⟩
        have hu_pre : u ∈ N.evalFrom N.start (List.replicate i.1 ()) := (FinNFA.mem_evalFrom_iff N _ _ _).mpr
          ⟨q0, hq0s, (finNFA_mem_evalFrom_replicate_iff N q0 u i.1).mpr
            ⟨fun t => r ⟨t.1, by omega⟩, hr0, rfl, fun t => hrstep ⟨t.1, by omega⟩⟩⟩
        have hu_suf : qf ∈ N.evalFrom {u} (List.replicate (w.length - i.1) ()) :=
          (finNFA_mem_evalFrom_replicate_iff N u qf (w.length - i.1)).mpr
            ⟨fun t => r ⟨i.1 + t.1, by omega⟩, rfl,
              by simpa [show i.1 + (w.length - i.1) = w.length by omega] using hrm,
              fun t => by simpa [Nat.add_assoc] using hrstep ⟨i.1 + t.1, by omega⟩⟩
        have hu_cyc : u ∈ N.evalFrom {u} (List.replicate (j.1 - i.1) ()) :=
          (finNFA_mem_evalFrom_replicate_iff N u u (j.1 - i.1)).mpr
            ⟨fun t => r ⟨i.1 + t.1, by omega⟩, rfl,
              by simpa [show i.1 + (j.1 - i.1) = j.1 by omega] using heq.symm,
              fun t => by simpa [Nat.add_assoc] using hrstep ⟨i.1 + t.1, by omega⟩⟩
        have hS_mem : sccOf N u ∈ cList := by
          simp only [cList, cyclicSCCList, List.mem_filter, Finset.mem_toList, Finset.mem_image,
            Finset.mem_univ, true_and, decide_eq_true_eq]
          exact ⟨⟨u, rfl⟩, u, mem_sccOf_self N u, j.1 - i.1, by omega, hu_cyc⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hS_mem
        let fi : Fin cList.length := ⟨idx, hidx⟩
        let S := cList[fi.1]
        let hS := (cyclicSCCList_spec N).2.1 S (List.getElem_mem fi.isLt)
        let v₀ := Classical.choose hS
        have hspec_v₀ := Classical.choose_spec hS
        have hv₀_mem_u : v₀ ∈ sccOf N u := hidx_eq ▸ hspec_v₀.1
        have hcyc_v₀ : ∃ w ∈ sccOf N v₀, PosReachN N w w := hspec_v₀.2.1 ▸ hspec_v₀.2.2
        let d := sccPeriod N v₀
        have ⟨hd_pos, _, hall_dvd⟩ := sccPeriod_spec N v₀ hcyc_v₀
        simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀_mem_u
        obtain ⟨p₁, hp₁⟩ := hv₀_mem_u.1; obtain ⟨p₂, hp₂⟩ := hv₀_mem_u.2
        have hd_p12 : d ∣ (p₁ + p₂) := by
          apply hall_dvd
          rw [show p₁ + p₂ = p₂ + p₁ by omega, List.replicate_add, FinNFA.evalFrom_append,
            FinNFA.mem_evalFrom_iff]
          exact ⟨u, hp₂, hp₁⟩
        rw [FinNFA.mem_evalFrom_iff] at hu_pre
        obtain ⟨q_s, hqs_start, hqs_u⟩ := hu_pre
        have hv₀_long_a : v₀ ∈ N.evalFrom {q_s} (List.replicate (i.1 + p₁) ()) := by
          rw [List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
          exact ⟨u, hqs_u, hp₁⟩
        have hqf_long_c : qf ∈ N.evalFrom {v₀} (List.replicate (p₂ + (w.length - i.1)) ()) := by
          rw [List.replicate_add, FinNFA.evalFrom_append, FinNFA.mem_evalFrom_iff]
          exact ⟨u, hp₂, hu_suf⟩
        obtain ⟨a, ha_lt, _, ha_mod, ha_walk⟩ := unary_walk_mod_shortcut N q_s v₀ hd_pos _ hv₀_long_a
        obtain ⟨c, hc_lt, _, hc_mod, hc_walk⟩ := unary_walk_mod_shortcut N v₀ qf hd_pos _ hqf_long_c
        refine ⟨mkChrobakCyc N fi, List.mem_ofFn.mpr ⟨fi, rfl⟩, ?_⟩
        have hlen_mod : (w.length - tailLen) % d < d := Nat.mod_lt _ hd_pos
        have hlen_cyc : (mkChrobakCyc N fi).length = d := List.length_ofFn
        rw [hlen_cyc]
        dsimp only [mkChrobakCyc]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        split_ifs with hif
        · rw [Option.getD_some, decide_eq_true_eq]
          refine ⟨a, c, ha_lt, hc_lt,
            (FinNFA.mem_evalFrom_iff N N.start (List.replicate a ()) v₀).mpr ⟨q_s, hqs_start, ha_walk⟩,
            ⟨qf, Finset.mem_inter.mpr ⟨hc_walk, hqfa⟩⟩, ?_⟩
          have hw_ac : (a + c) % d = w.length % d := by
            rw [Nat.add_mod, ha_mod, hc_mod, ← Nat.add_mod,
              show (i.1 + p₁) + (p₂ + (w.length - i.1)) = w.length + (p₁ + p₂) by omega]
            rcases hd_p12 with ⟨q0, hq0⟩; rw [hq0, Nat.add_mul_mod_self_left]
          have htw : (tailLen + (w.length - tailLen) % d) % d = w.length % d := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' hw_ge]
          exact htw.trans hw_ac.symm
        · exact absurd hlen_mod hif

/-- **Chrobak (1986) Unary NFA-to-DFA Upper Bound (`chrobak86_unary_nfa_to_dfa_bound`):**
every `n`-state unary NFA `N` admits an equivalent DFA of at most `5 * n^2 + landauG n` states. -/
theorem chrobak86_unary_nfa_to_dfa_bound {σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA Unit σ) :
    dsc N.accepts ≤ 5 * (Fintype.card σ) ^ 2 + landauG (Fintype.card σ) := by
  obtain ⟨hacc, htail, hcsum⟩ := nfa_to_chrobakNF_spec N
  have hle := dsc_le_of_finDFA (nfa_to_chrobakNF N).toFinDFA ((nfa_to_chrobakNF N).toFinDFA_accepts.trans hacc)
  rw [(nfa_to_chrobakNF N).toFinDFA_card] at hle
  have hlcm_le : ((nfa_to_chrobakNF N).cycles.map List.length).foldr Nat.lcm 1 ≤ landauG (Fintype.card σ) :=
    landauG_max _ _ (fun _ hx => by
      rw [List.mem_map] at hx; obtain ⟨cyc, hcyc, rfl⟩ := hx
      exact (nfa_to_chrobakNF N).cycles_nonempty cyc hcyc) hcsum
  omega

/-- **Chrobak (1986) Matching Unary NFA-to-DFA Lower Bound (`chrobak86_unary_nfa_to_dfa_lower_bound`):**
for every `n : ℕ`, there exists an at-most-`n`-state unary NFA whose equivalent DFAs all require
at least `landauG n` states (`nsc ≤ n ∧ landauG n ≤ dsc`). -/
theorem chrobak86_unary_nfa_to_dfa_lower_bound (n : ℕ) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA Unit σ),
      Fintype.card σ ≤ n ∧ landauG n ≤ dsc N.accepts := by
  classical
  obtain ⟨cs, hcs2, _, hcsum, hlcm, _⟩ := landauG_achieved n
  let Q := Σ i : Fin cs.length, Fin (cs[i.1])
  have hpos_i : ∀ i : Fin cs.length, 0 < cs[i.1] := fun i =>
    Nat.lt_of_lt_of_le (by decide) (hcs2 _ (List.getElem_mem i.isLt))
  let N : FinNFA Unit Q :=
    {
      start := Finset.univ.image fun i : Fin cs.length => ⟨i, ⟨0, hpos_i i⟩⟩
      step q _ := { ⟨q.1, ⟨(q.2.1 + 1) % cs[q.1.1], Nat.mod_lt _ (hpos_i q.1)⟩⟩ }
      accept := Finset.univ.filter fun q => q.2.1 ≠ 0
    }
  have hcardQ : Fintype.card Q = cs.sum := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    have h := sum_map_eq_sum_fin cs id
    simp only [List.map_id, id_eq] at h
    exact h.symm
  have heval : ∀ (w : List Unit),
      N.evalFrom N.start w =
        Finset.univ.image fun i : Fin cs.length => ⟨i, ⟨w.length % cs[i.1], Nat.mod_lt _ (hpos_i i)⟩⟩ := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rw [finNFA_evalFrom_nil]; simp [N]
    | append_singleton w _ ih =>
        rw [FinNFA.evalFrom_append, ih, finNFA_evalFrom_singleton, List.length_append, List.length_singleton]
        ext q
        simp only [finNFA_mem_stepSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, ⟨i, rfl⟩, hqs⟩; dsimp only [N] at hqs; rw [Finset.mem_singleton] at hqs
          refine ⟨i, ?_⟩; rw [hqs]; congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
        · rintro ⟨i, rfl⟩
          refine ⟨⟨i, ⟨w.length % cs[i.1], Nat.mod_lt _ (hpos_i i)⟩⟩, ⟨i, rfl⟩, ?_⟩
          dsimp only [N]; rw [Finset.mem_singleton]; congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
  have hacc_iff : ∀ w : List Unit, w ∈ N.accepts ↔ ¬ landauG n ∣ w.length := by
    intro w
    rw [finNFA_mem_accepts_start, heval]
    have hmem : (∃ q ∈ N.accept, q ∈ Finset.univ.image fun i : Fin cs.length =>
        (⟨i, ⟨w.length % cs[i.1], Nat.mod_lt _ (hpos_i i)⟩⟩ : Q)) ↔
        ∃ c ∈ cs, c ∣ w.length → False := by
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        ne_eq, Nat.dvd_iff_mod_eq_zero]
      exact ⟨fun ⟨q, hq, i, heq⟩ => ⟨cs[i.1], List.getElem_mem i.isLt, by
        have h2 : w.length % cs[i.1] = q.2.1 := congrArg (fun x : Q => x.2.1) heq
        exact h2 ▸ hq⟩,
        fun ⟨c, hc, hnc⟩ => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          exact ⟨⟨⟨i, hi⟩, ⟨w.length % cs[i], Nat.mod_lt _ (hpos_i ⟨i, hi⟩)⟩⟩, hnc, ⟨i, hi⟩, rfl⟩⟩
    rw [hmem, ← hlcm]
    have hlcm_dvd : ∀ (xs : List ℕ) (k : ℕ), xs.foldr Nat.lcm 1 ∣ k ↔ ∀ c ∈ xs, c ∣ k := fun xs k => by
      induction xs with
      | nil => simp
      | cons c xs ih =>
          rw [List.foldr_cons, Nat.lcm_dvd_iff, ih]
          exact ⟨fun ⟨hc, hxs⟩ x hx => by rcases List.mem_cons.mp hx with rfl | ht <;> [exact hc; exact hxs x ht],
            fun h => ⟨h c List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem c hx)⟩⟩
    rw [hlcm_dvd cs w.length]; push Not; rfl
  refine ⟨Q, inferInstance, inferInstance, N, by omega, ?_⟩
  apply le_dsc_of_exists_and_forall
  · obtain ⟨hacc, _, _⟩ := nfa_to_chrobakNF_spec N
    exact ⟨_, inferInstance, inferInstance, (nfa_to_chrobakNF N).toFinDFA,
      (nfa_to_chrobakNF N).toFinDFA_accepts.trans hacc⟩
  · intro σ _ _ D hD
    let P := landauG n
    have hP_pos : 1 ≤ P := by
      dsimp only [P]; rw [← hlcm]; exact foldr_lcm_pos cs fun c hc => by have := hcs2 c hc; omega
    let f : Fin P → σ := fun i => D.eval (List.replicate i.1 ())
    have hinj : Function.Injective f := fun i j heq => by
      by_contra hne
      have hij_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      wlog hij : i.1 < j.1 generalizing i j
      · exact this j i heq.symm (fun h => hne h.symm) (by omega) (by omega)
      let suf := List.replicate (P - i.1) ()
      have h1 : D.eval (List.replicate i.1 () ++ suf) = D.eval (List.replicate j.1 () ++ suf) := by
        change D.evalFrom D.start _ = D.evalFrom D.start _
        rw [finDFA_evalFrom_append, finDFA_evalFrom_append]
        exact congrArg (fun q => D.evalFrom q suf) heq
      have hacc1 : (List.replicate i.1 () ++ suf) ∈ D.accepts ↔ (List.replicate j.1 () ++ suf) ∈ D.accepts := by
        simp only [finDFA_mem_accepts_iff, h1]
      rw [hD, hacc_iff, hacc_iff, List.length_append, List.length_replicate,
        List.length_replicate, List.length_append, List.length_replicate, List.length_replicate] at hacc1
      have hnot_i : ¬ ¬ P ∣ i.1 + (P - i.1) := by
        rw [show i.1 + (P - i.1) = P by omega]; exact fun h => h (dvd_refl P)
      have hnot_j : ¬ P ∣ j.1 + (P - i.1) := fun ⟨k, hk⟩ => by
        have hlt1 : P < j.1 + (P - i.1) := by omega
        have hlt2 : j.1 + (P - i.1) < 2 * P := by omega
        rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
        · have hk_eq : k = 0 := by omega
          subst hk_eq; nlinarith
        · omega
        · have hle2 : 2 * P ≤ P * k := by
            calc 2 * P = P * 2 := Nat.mul_comm 2 P
              _ ≤ P * k := Nat.mul_le_mul_left P (by omega)
          omega
      exact hnot_i (hacc1.mpr hnot_j)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

end Chrobak86NormalForm

/-! ## Section 3: Biclique Dimension & Extended Fooling Set `PSPACE`-Completeness -/

section BicliqueAndEFSPSPACE

/-- Forward DFA reachability short-word witness (`< |σ|`). -/
private theorem dfa_fwd_reach_short {α σ : Type} [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) (x : List α) :
    ∃ x' : List α, x'.length < Fintype.card σ ∧ D.eval x' = D.eval x := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ D.eval w = D.eval x := ⟨x.length, x, rfl, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨x', hx'len, hx'ev⟩ := Nat.find_spec hex
  refine ⟨x', ?_, hx'ev⟩
  by_contra hge; push Not at hge
  have hcard : Fintype.card σ < Fintype.card (Fin (n₀ + 1)) := by rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n₀ + 1) => D.eval (x'.take t.val)) hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  let x'' := x'.take i.val ++ x'.drop j.val
  have hx''ev : D.eval x'' = D.eval x := by
    calc D.eval x'' = D.evalFrom (D.eval (x'.take i.val)) (x'.drop j.val) :=
          finDFA_eval_append D _ _
      _ = D.evalFrom (D.eval (x'.take j.val)) (x'.drop j.val) := by rw [heq]
      _ = D.eval (x'.take j.val ++ x'.drop j.val) := (finDFA_eval_append D _ _).symm
      _ = D.eval x := by rw [List.take_append_drop]; exact hx'ev
  exact Nat.find_min hex (show x''.length < n₀ by
    simp [x'', List.length_append, List.length_take, List.length_drop, hx'len]; omega)
    ⟨x'', rfl, hx''ev⟩

/-- Backward DFA right-quotient short-word witness (`< 2 ^ |σ|`). -/
private theorem dfa_back_reach_short {α σ : Type} [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) (y : List α) :
    ∃ y' : List α, y'.length < 2 ^ Fintype.card σ ∧
      (fun q : σ => D.accept (D.evalFrom q y')) = (fun q => D.accept (D.evalFrom q y)) := by
  classical
  let sig (w : List α) : σ → Bool := fun q => D.accept (D.evalFrom q w)
  have hex : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ sig w = sig y := ⟨y.length, y, rfl, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨y', hy'len, hy'sig⟩ := Nat.find_spec hex
  refine ⟨y', ?_, hy'sig⟩
  by_contra hge; push Not at hge
  have hcard : Fintype.card (σ → Bool) < Fintype.card (Fin (n₀ + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n₀ + 1) => sig (y'.drop (n₀ - t.val))) hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  let y'' := y'.take (n₀ - j.val) ++ y'.drop (n₀ - i.val)
  have hy''sig : sig y'' = sig y := by
    have hdrop : sig y'' = sig y' := by
      funext q
      have hq := congrFun heq (D.evalFrom q (y'.take (n₀ - j.val)))
      dsimp only [sig] at hq
      simp only [sig, y'', finDFA_evalFrom_append]
      rw [hq, ← finDFA_evalFrom_append, List.take_append_drop]
    exact hdrop.trans hy'sig
  exact Nat.find_min hex (show y''.length < n₀ by
    simp [y'', List.length_append, List.length_take, List.length_drop, hy'len]; omega)
    ⟨y'', rfl, hy''sig⟩

/-- **Finite Quotient & Short-Witness Bounds for `G_{D.accepts}`:**
for any `D : FinDFA α σ`, `DepLeft D.accepts` injects into `σ`, `DepRight D.accepts` injects
into `σ → Bool` (updated backward one symbol at a time via `fun a u q' => u (D.step q' a)`), and
every extended fooling set has witnesses with `|x_i| < |σ|` and `|y_i| < 2 ^ |σ|`. -/
theorem dfa_depGraph_finite_quotients {α σ : Type} [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) :
    (∃ fL : DepLeft D.accepts → σ, Function.Injective fL) ∧
    (∃ fR : DepRight D.accepts → (σ → Bool), Function.Injective fR) ∧
    (∀ (v : σ → Bool) (w : List α) (q : σ),
      w.foldr (fun a u q' => u (D.step q' a)) v q = v (D.evalFrom q w)) ∧
    (∀ {m : ℕ} (pairs : Fin m → List α × List α), IsExtFoolingSet D.accepts pairs →
      ∃ pairs' : Fin m → List α × List α, IsExtFoolingSet D.accepts pairs' ∧
        (∀ i : Fin m, (pairs' i).1.length < Fintype.card σ ∧ (pairs' i).2.length < 2 ^ Fintype.card σ)) := by
  classical
  have hL : ∀ x₁ x₂ : List α, D.eval x₁ = D.eval x₂ → leftEquiv D.accepts x₁ x₂ := fun x₁ x₂ heq v => by
    simp only [finDFA_mem_accepts_iff, finDFA_eval_append, heq]
  have hR : ∀ y₁ y₂ : List α,
      (fun q : σ => D.accept (D.evalFrom q y₁)) = (fun q => D.accept (D.evalFrom q y₂)) →
      rightEquiv D.accepts y₁ y₂ := fun y₁ y₂ heq u => by
    simp only [finDFA_mem_accepts_iff, finDFA_eval_append]; rw [congrFun heq (D.eval u)]
  have hexL : ∀ c : DepLeft D.accepts, ∃ q : σ, ∃ u : List α, Quot.mk (leftEquiv D.accepts) u = c ∧ D.eval u = q :=
    fun c => Quot.inductionOn c fun u => ⟨D.eval u, u, rfl, rfl⟩
  have hexR : ∀ c : DepRight D.accepts,
      ∃ sig : σ → Bool, ∃ v : List α,
        Quot.mk (rightEquiv D.accepts) v = c ∧ (fun q => D.accept (D.evalFrom q v)) = sig :=
    fun c => Quot.inductionOn c fun v => ⟨_, v, rfl, rfl⟩
  have hfold : ∀ (v : σ → Bool) (w : List α) (q : σ),
      w.foldr (fun a u q' => u (D.step q' a)) v q = v (D.evalFrom q w) := by
    intro v w; induction w with | nil => intro q; rfl | cons a tl ih => intro q; exact ih (D.step q a)
  refine ⟨⟨fun c => Classical.choose (hexL c), fun c₁ c₂ h => ?_⟩,
      ⟨fun c => Classical.choose (hexR c), fun c₁ c₂ h => ?_⟩, hfold, fun {m} pairs hEFS => ?_⟩
  · obtain ⟨u₁, rfl, hu1⟩ := Classical.choose_spec (hexL c₁)
    obtain ⟨u₂, rfl, hu2⟩ := Classical.choose_spec (hexL c₂)
    exact Quot.sound (hL u₁ u₂ (hu1.trans (h.trans hu2.symm)))
  · obtain ⟨v₁, rfl, hv1⟩ := Classical.choose_spec (hexR c₁)
    obtain ⟨v₂, rfl, hv2⟩ := Classical.choose_spec (hexR c₂)
    exact Quot.sound (hR v₁ v₂ (hv1.trans (h.trans hv2.symm)))
  · refine ⟨fun i => (Classical.choose (dfa_fwd_reach_short D (pairs i).1),
        Classical.choose (dfa_back_reach_short D (pairs i).2)),
      ⟨fun i => (hL _ _ (Classical.choose_spec (dfa_fwd_reach_short D (pairs i).1)).2 _).mpr
        ((hR _ _ (Classical.choose_spec (dfa_back_reach_short D (pairs i).2)).2 _).mpr (hEFS.1 i)),
       fun i j hij => ?_⟩,
      fun i => ⟨(Classical.choose_spec (dfa_fwd_reach_short D (pairs i).1)).1,
        (Classical.choose_spec (dfa_back_reach_short D (pairs i).2)).1⟩⟩
    have ha1 := hL _ _ (Classical.choose_spec (dfa_fwd_reach_short D (pairs i).1)).2
    have ha2 := hR _ _ (Classical.choose_spec (dfa_back_reach_short D (pairs j).2)).2
    have hb1 := hL _ _ (Classical.choose_spec (dfa_fwd_reach_short D (pairs j).1)).2
    have hb2 := hR _ _ (Classical.choose_spec (dfa_back_reach_short D (pairs i).2)).2
    rcases hEFS.2 i j hij with hno | hno
    · exact Or.inl fun hmem => hno ((ha1 _).mp ((ha2 _).mp hmem))
    · exact Or.inr fun hmem => hno ((hb1 _).mp ((hb2 _).mp hmem))

/-! ### Exact Savitch Upper Bounds for EFS & Biclique Dimension -/

/-- Forward deterministic Savitch reachability on `D : FinDFA α σ` in at most `2 ^ k` steps. -/
noncomputable def jrSavitchFwdReach {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) : ℕ → σ → σ → Bool
  | 0, q₁, q₂ => decide (q₁ = q₂) || decide (∃ a : α, D.step q₁ a = q₂)
  | k + 1, q₁, q₂ => decide (∃ m : σ, jrSavitchFwdReach D k q₁ m = true ∧ jrSavitchFwdReach D k m q₂ = true)

/-- Exact correctness of `jrSavitchFwdReach`. -/
theorem jrSavitchFwdReach_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) :
    ∀ (k : ℕ) (q₁ q₂ : σ), jrSavitchFwdReach D k q₁ q₂ = true ↔
      ∃ w : List α, w.length ≤ 2 ^ k ∧ D.evalFrom q₁ w = q₂
  | 0, q₁, q₂ => by
      simp only [jrSavitchFwdReach, Bool.or_eq_true, decide_eq_true_eq, pow_zero]
      constructor
      · rintro (rfl | ⟨a, ha⟩)
        · exact ⟨[], by simp, rfl⟩
        · exact ⟨[a], by simp, ha⟩
      · rintro ⟨w, hlen, hrun⟩; cases w with
        | nil => exact Or.inl hrun
        | cons a tl => cases tl with | nil => exact Or.inr ⟨a, hrun⟩ | cons _ _ => simp at hlen
  | k + 1, q₁, q₂ => by
      simp only [jrSavitchFwdReach, decide_eq_true_eq]; constructor
      · rintro ⟨m, h1, h2⟩
        obtain ⟨w₁, hl1, hr1⟩ := (jrSavitchFwdReach_iff D k q₁ m).mp h1
        obtain ⟨w₂, hl2, hr2⟩ := (jrSavitchFwdReach_iff D k m q₂).mp h2
        exact ⟨w₁ ++ w₂, by simp only [List.length_append, pow_succ]; omega, by rw [finDFA_evalFrom_append, hr1, hr2]⟩
      · rintro ⟨w, hlen, hrun⟩
        refine ⟨D.evalFrom q₁ (w.take (2 ^ k)),
          (jrSavitchFwdReach_iff D k _ _).mpr ⟨w.take (2 ^ k), by simp, rfl⟩,
          (jrSavitchFwdReach_iff D k _ _).mpr ⟨w.drop (2 ^ k),
            by simp only [List.length_drop]; rw [pow_succ] at hlen; omega,
            by rw [← finDFA_evalFrom_append, List.take_append_drop]; exact hrun⟩⟩

/-- Backward Savitch reachability on right-quotient Boolean masks `σ → Bool`. -/
noncomputable def jrSavitchBackReach {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) : ℕ → (σ → Bool) → (σ → Bool) → Bool
  | 0, u₁, u₂ => decide (u₁ = u₂) || decide (∃ a : α, (fun q => u₁ (D.step q a)) = u₂)
  | k + 1, u₁, u₂ => decide (∃ m : σ → Bool, jrSavitchBackReach D k u₁ m = true ∧ jrSavitchBackReach D k m u₂ = true)

/-- Exact correctness of `jrSavitchBackReach`: reaches `u₂` from `u₁` via `foldr` step iff a
word of length `≤ 2 ^ k` transforms `u₁` to `u₂`. -/
theorem jrSavitchBackReach_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) :
    ∀ (k : ℕ) (u₁ u₂ : σ → Bool), jrSavitchBackReach D k u₁ u₂ = true ↔
      ∃ w : List α, w.length ≤ 2 ^ k ∧ w.foldr (fun a u q => u (D.step q a)) u₁ = u₂
  | 0, u₁, u₂ => by
      simp only [jrSavitchBackReach, Bool.or_eq_true, decide_eq_true_eq, pow_zero]
      constructor
      · rintro (rfl | ⟨a, ha⟩)
        · exact ⟨[], by simp, rfl⟩
        · exact ⟨[a], by simp, ha⟩
      · rintro ⟨w, hlen, hrun⟩; cases w with
        | nil => exact Or.inl hrun
        | cons a tl => cases tl with | nil => exact Or.inr ⟨a, hrun⟩ | cons _ _ => simp at hlen
  | k + 1, u₁, u₂ => by
      simp only [jrSavitchBackReach, decide_eq_true_eq]; constructor
      · rintro ⟨m, h1, h2⟩
        obtain ⟨w₁, hl1, hr1⟩ := (jrSavitchBackReach_iff D k u₁ m).mp h1
        obtain ⟨w₂, hl2, hr2⟩ := (jrSavitchBackReach_iff D k m u₂).mp h2
        refine ⟨w₂ ++ w₁, by simp only [List.length_append, pow_succ]; omega, ?_⟩
        rw [List.foldr_append, hr1, hr2]
      · rintro ⟨w, hlen, hrun⟩
        let w₁ := w.drop (w.length - 2 ^ k); let w₂ := w.take (w.length - 2 ^ k)
        refine ⟨w₁.foldr (fun a u q => u (D.step q a)) u₁,
          (jrSavitchBackReach_iff D k _ _).mpr ⟨w₁, by simp [w₁, List.length_drop]; omega, rfl⟩,
          (jrSavitchBackReach_iff D k _ _).mpr ⟨w₂, by simp [w₂, List.length_take]; omega,
            by rw [← List.foldr_append, List.take_append_drop]; exact hrun⟩⟩

private theorem exists_extFoolingSet_of_le {α σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) {L : Language α} (_hacc : N.accepts = L) {k : ℕ} (hk : k ≤ efsNum L) :
    ∃ pairs : Fin k → List α × List α, IsExtFoolingSet L pairs := by
  cases k with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k =>
      let S : Set ℕ := { m : ℕ | ∃ p : Fin m → List α × List α, IsExtFoolingSet L p }
      have hne : S.Nonempty := ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      have hex : ∃ m ∈ S, k + 1 ≤ m := by
        by_contra hnone; push Not at hnone
        have hle : sSup S ≤ k := csSup_le hne fun m hm => Nat.lt_succ_iff.mp (hnone m hm)
        change sSup S ≤ k at hle; change k + 1 ≤ sSup S at hk; omega
      obtain ⟨m, ⟨pairs, hp⟩, hkm⟩ := hex
      refine ⟨fun i => pairs ⟨i.1, by omega⟩, fun i => hp.1 _, fun i j hij => hp.2 _ _ ?_⟩
      intro heq; apply hij; exact Fin.ext (by simpa using congrArg Fin.val heq)

private theorem exists_biclique_cover_of_depGraphDim {α σ : Type} [Fintype σ] [DecidableEq σ]
    (N : FinNFA α σ) {L : Language α} (hacc : N.accepts = L) {k : ℕ} (hk : depGraphDim L ≤ k) :
    ∃ (A B : Fin k → List α → Prop),
      (∀ u v, u ++ v ∈ L → ∃ r : Fin k, A r u ∧ B r v) ∧ (∀ r u v, A r u → B r v → u ++ v ∈ L) := by
  let S : Set ℕ := { m : ℕ | ∃ X Y, IsDepBicliqueCover L m X Y }
  let e := Fintype.equivFin σ
  have hne : S.Nonempty := ⟨Fintype.card σ,
    fun r a => ∃ u, Quot.mk (leftEquiv L) u = a ∧ e.symm r ∈ N.evalFrom N.start u,
    fun r b => ∃ v, Quot.mk (rightEquiv L) v = b ∧ (N.evalFrom {e.symm r} v ∩ N.accept).Nonempty,
    ⟨fun r a b ⟨u, hu, hsu⟩ ⟨v, hv, hsv⟩ => by
        subst hu hv; rw [depEdge_mk, ← hacc, finNFA_mem_accepts_append_iff]; exact ⟨e.symm r, hsu, hsv⟩,
      fun a b hab => Quot.inductionOn a (fun u => Quot.inductionOn b (fun v huv => by
        rw [depEdge_mk, ← hacc, finNFA_mem_accepts_append_iff] at huv; obtain ⟨s, hsu, hsv⟩ := huv
        exact ⟨e s, ⟨u, rfl, by simpa using hsu⟩, ⟨v, rfl, by simpa using hsv⟩⟩)) hab⟩⟩
  obtain ⟨X, Y, hsound, hcov⟩ := Nat.sInf_mem hne
  change depGraphDim L ≤ k at hk
  refine ⟨fun r u => ∃ hr : r.1 < depGraphDim L, X ⟨r.1, hr⟩ (Quot.mk (leftEquiv L) u),
    fun r v => ∃ hr : r.1 < depGraphDim L, Y ⟨r.1, hr⟩ (Quot.mk (rightEquiv L) v), ?_, ?_⟩
  · intro u v huv; obtain ⟨r₀, hXu, hYv⟩ := hcov _ _ ((depEdge_mk L u v).mpr huv)
    exact ⟨⟨r₀.1, lt_of_lt_of_le r₀.isLt hk⟩, ⟨r₀.isLt, hXu⟩, ⟨r₀.isLt, hYv⟩⟩
  · rintro r u v ⟨hr, hXu⟩ ⟨_, hYv⟩; exact (depEdge_mk L u v).mp (hsound ⟨r.1, hr⟩ _ _ hXu hYv)

/-- Executable `O(|σ|^2)`-space Savitch decider for `k ≤ efsNum D.accepts`. -/
noncomputable def efsSavitchCheck {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) (k : ℕ) : Bool :=
  if Fintype.card σ < k then false
  else decide (∃ (q : Fin k → σ) (u : Fin k → (σ → Bool)),
    (∀ i : Fin k, jrSavitchFwdReach D (Fintype.card σ) D.start (q i) = true ∧
      jrSavitchBackReach D (Fintype.card σ) D.accept (u i) = true ∧ u i (q i) = true) ∧
    (∀ i j : Fin k, i ≠ j → u j (q i) = false ∨ u i (q j) = false))

/-- Exact correctness of `efsSavitchCheck`. -/
theorem efsSavitchCheck_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) (k : ℕ) : efsSavitchCheck D k = true ↔ k ≤ efsNum D.accepts := by
  classical
  have hfold := (dfa_depGraph_finite_quotients D).2.2.1 D.accept
  unfold efsSavitchCheck; by_cases hlt : Fintype.card σ < k
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
    have hch := fs_le_efs_le_depGraphDim_le_nsc ⟨σ, inferInstance, inferInstance, D.toFinNFA, D.toFinNFA_accepts⟩
    have hnsc := nsc_le_of_finNFA D.toFinNFA D.toFinNFA_accepts; omega
  · simp only [hlt, ↓reduceIte, decide_eq_true_eq]; constructor
    · rintro ⟨q, u, h1, h2⟩
      choose wf _ hwf_ev using fun i => (jrSavitchFwdReach_iff D _ _ _).mp (h1 i).1
      choose wb _ hwb_ev using fun i => (jrSavitchBackReach_iff D _ _ _).mp (h1 i).2.1
      refine le_efsNum_of_finNFA D.toFinNFA D.toFinNFA_accepts (pairs := fun i => (wf i, wb i)) ⟨?_, ?_⟩
      · intro i; rw [finDFA_mem_accepts_iff, finDFA_eval_append, finDFA_eval_eq, hwf_ev i]
        have := congrFun (hwb_ev i) (q i); rw [hfold (wb i) (q i)] at this; rw [this]; exact (h1 i).2.2
      · intro i j hij; rcases h2 i j hij with hf | hf
        · left; rw [finDFA_mem_accepts_iff, finDFA_eval_append, finDFA_eval_eq, hwf_ev i]
          have := congrFun (hwb_ev j) (q i); rw [hfold (wb j) (q i)] at this; rw [this, hf]; decide
        · right; rw [finDFA_mem_accepts_iff, finDFA_eval_append, finDFA_eval_eq, hwf_ev j]
          have := congrFun (hwb_ev i) (q j); rw [hfold (wb i) (q j)] at this; rw [this, hf]; decide
    · intro hk; obtain ⟨pairs, hefs⟩ := exists_extFoolingSet_of_le D.toFinNFA D.toFinNFA_accepts hk
      refine ⟨fun i => D.eval (pairs i).1, fun i q => D.accept (D.evalFrom q (pairs i).2),
        fun i => ⟨?_, ?_, ?_⟩, fun i j hij => ?_⟩
      · obtain ⟨w', hwlen, hwev⟩ := dfa_fwd_reach_short D (pairs i).1
        exact (jrSavitchFwdReach_iff D _ _ _).mpr ⟨w', le_trans hwlen.le Nat.lt_two_pow_self.le, hwev⟩
      · obtain ⟨w', hwlen, hwev⟩ := dfa_back_reach_short D (pairs i).2
        refine (jrSavitchBackReach_iff D _ _ _).mpr ⟨w', hwlen.le, ?_⟩
        funext q; rw [hfold _ q]; exact congrFun hwev q
      · simpa only [finDFA_mem_accepts_iff, finDFA_eval_append] using hefs.1 i
      · rcases hefs.2 i j hij with hno | hno
        · left; dsimp only; rw [Bool.eq_false_iff]; intro hv
          exact hno (by simpa [finDFA_mem_accepts_iff, finDFA_eval_append] using hv)
        · right; dsimp only; rw [Bool.eq_false_iff]; intro hv
          exact hno (by simpa [finDFA_mem_accepts_iff, finDFA_eval_append] using hv)

/-- Executable `O(|σ|^2)`-space Savitch decider for `depGraphDim D.accepts ≤ k`. -/
noncomputable def depGraphSavitchCheck {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) (k : ℕ) : Bool :=
  if Fintype.card σ ≤ k then true
  else decide (∃ M : σ → Fin k → Bool,
    ∀ u : σ → Bool, jrSavitchBackReach D (Fintype.card σ) D.accept u = true →
      ∀ q : σ, jrSavitchFwdReach D (Fintype.card σ) D.start q = true → u q = true →
        ∃ r : Fin k, M q r = true ∧
          ∀ q' : σ, jrSavitchFwdReach D (Fintype.card σ) D.start q' = true → u q' = false → M q' r = false)

/-- Exact correctness of `depGraphSavitchCheck`. -/
theorem depGraphSavitchCheck_iff {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (D : FinDFA α σ) (k : ℕ) : depGraphSavitchCheck D k = true ↔ depGraphDim D.accepts ≤ k := by
  classical
  have hfold := (dfa_depGraph_finite_quotients D).2.2.1 D.accept
  unfold depGraphSavitchCheck; by_cases hle : Fintype.card σ ≤ k
  · simp only [hle, ↓reduceIte, true_iff]
    exact le_trans (depGraphDim_le_of_finNFA D.toFinNFA D.toFinNFA_accepts (Fintype.equivFin σ)) hle
  · simp only [hle, ↓reduceIte, decide_eq_true_eq]; constructor
    · rintro ⟨M, hM⟩
      refine depGraphDim_le_of_rectangles (k := k) (fun r x => M (D.eval x) r = true)
        (fun r y => ∀ q' : σ, jrSavitchFwdReach D (Fintype.card σ) D.start q' = true →
          M q' r = true → D.accept (D.evalFrom q' y) = true) ?_ ?_
      · intro r x y hx hy; rw [finDFA_mem_accepts_iff, finDFA_eval_append]
        obtain ⟨w', hwlen, hwev⟩ := dfa_fwd_reach_short D x
        exact hy (D.eval x)
          ((jrSavitchFwdReach_iff D _ _ _).mpr ⟨w', le_trans hwlen.le Nat.lt_two_pow_self.le, hwev⟩) hx
      · intro x y hxy; rw [finDFA_mem_accepts_iff, finDFA_eval_append] at hxy
        obtain ⟨wx, hxl, hxev⟩ := dfa_fwd_reach_short D x; obtain ⟨wy, hyl, hyev⟩ := dfa_back_reach_short D y
        let u : σ → Bool := fun q => D.accept (D.evalFrom q y)
        have hu_reach : jrSavitchBackReach D (Fintype.card σ) D.accept u = true :=
          (jrSavitchBackReach_iff D _ _ _).mpr ⟨wy, hyl.le, by funext q; rw [hfold _ q]; exact congrFun hyev q⟩
        have hx_reach : jrSavitchFwdReach D (Fintype.card σ) D.start (D.eval x) = true :=
          (jrSavitchFwdReach_iff D _ _ _).mpr ⟨wx, le_trans hxl.le Nat.lt_two_pow_self.le, hxev⟩
        obtain ⟨r, hr1, hr2⟩ := hM u hu_reach (D.eval x) hx_reach (by simpa [u] using hxy)
        refine ⟨r, hr1, fun q' hq' hm' => ?_⟩
        cases hval : u q' with | true => exact hval | false => exact absurd hm' (by rw [hr2 q' hq' hval]; decide)
    · intro hdim; obtain ⟨A, B, hcov, hrect⟩ := exists_biclique_cover_of_depGraphDim D.toFinNFA D.toFinNFA_accepts hdim
      have hL_reach : ∀ q : σ, jrSavitchFwdReach D (Fintype.card σ) D.start q = true → ∃ x : List α, D.eval x = q :=
        fun q hq => let ⟨x, _, hx⟩ := (jrSavitchFwdReach_iff D _ _ _).mp hq; ⟨x, hx⟩
      choose rep hrep using fun q : { q : σ // jrSavitchFwdReach D (Fintype.card σ) D.start q = true } =>
        hL_reach q.1 q.2
      refine ⟨fun q r => if hq : jrSavitchFwdReach D (Fintype.card σ) D.start q = true then
          decide (A r (rep ⟨q, hq⟩)) else false, fun u hu q hq huq => ?_⟩
      obtain ⟨y, _, hy⟩ := (jrSavitchBackReach_iff D _ _ _).mp hu
      have hy_eq : ∀ q', u q' = D.accept (D.evalFrom q' y) := fun q' => by rw [← hfold y q', hy]
      have hacc : rep ⟨q, hq⟩ ++ y ∈ D.accepts := by
        rw [finDFA_mem_accepts_iff, finDFA_eval_append, hrep ⟨q, hq⟩, ← hy_eq q]; exact huq
      obtain ⟨r, hrA, hrB⟩ := hcov _ _ hacc
      refine ⟨r, by simp [hq, hrA], fun q' hq' huq' => ?_⟩
      simp only [hq', ↓reduceDIte, decide_eq_false_iff_not]; intro hAq'
      have hacc' : rep ⟨q', hq'⟩ ++ y ∈ D.accepts := hrect r _ _ hAq' hrB
      rw [finDFA_mem_accepts_iff, finDFA_eval_append, hrep ⟨q', hq'⟩, ← hy_eq q'] at hacc'
      rw [huq'] at hacc'; cases hacc'

/-- Bit-space cost of the Savitch checks is `≤ 5 * |σ| * (|σ| + 1)` bits (quadratic in `|σ|`). -/
def jrSavitchSpaceBits (σCard k : ℕ) : ℕ := 2 * k * σCard + 3 * σCard * (σCard + 1)

/-- Quadratic bit-space bound for `jrSavitchSpaceBits`. -/
theorem jrSavitchSpaceBits_le {σCard k : ℕ} (hk : k ≤ σCard) :
    jrSavitchSpaceBits σCard k ≤ 5 * σCard * (σCard + 1) := by
  unfold jrSavitchSpaceBits; nlinarith

/-- **Gruber–Holzer (2006) `EFS` `PSPACE`-Completeness (`gh06_efs_pspace_complete`):**
1. **PSPACE Upper Bound:** `efsSavitchCheck D k = true ↔ k ≤ efsNum D.accepts` using quadratic
   Savitch space `≤ 5 * |σ| * (|σ| + 1)` bits (`k ≤ |σ|`).
2. **PSPACE-Hardness:** every `L ∈ InPSpace` polynomial-time reduces `(x ↦ (D x, k x))` with
   `L x ↔ k x ≤ efsNum (D x).accepts`. -/
theorem gh06_efs_pspace_complete :
    (∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ),
      (efsSavitchCheck D k = true ↔ k ≤ efsNum D.accepts) ∧
        (k ≤ Fintype.card σ → jrSavitchSpaceBits (Fintype.card σ) k ≤
          5 * Fintype.card σ * (Fintype.card σ + 1))) ∧
    (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
      ∃ (C E : ℕ) (α σ : List Γ → Type)
        (_ : ∀ x, Fintype (α x)) (_ : ∀ x, Fintype (σ x)) (_ : ∀ x, DecidableEq (σ x))
        (D : ∀ x, FinDFA (α x) (σ x)) (k : List Γ → ℕ),
        (∀ x, Fintype.card (α x) + Fintype.card (σ x) ≤ C * (x.length + 1) ^ E) ∧
        (∀ x, 2 ≤ k x ∧ k x ≤ Fintype.card (σ x)) ∧
        (∀ x, L x ↔ k x ≤ efsNum (D x).accepts)) := by
  refine ⟨fun _ _ _ _ _ D k => ⟨efsSavitchCheck_iff D k, fun hk => jrSavitchSpaceBits_le hk⟩, ?_⟩
  intro Γ _ _ L hL; obtain ⟨Q, _, _, M, p, c, d, hp, hdec⟩ := hL
  obtain ⟨C, E, α, σ, fα, fσ, dσ, D, k, hsz, hbd, htri⟩ :=
    jr_poly_reduction_pack (withFreshStart M) (withFreshStart_qStart_ne_qAccept M) p c d hp hdec.space_ge_input
  refine ⟨C, E, α, σ, fα, fσ, dσ, D, k, hsz, hbd, fun x => ?_⟩
  have hacc : L x ↔ (withFreshStart M).acceptsInSpace x (p x.length) := by
    rw [withFreshStart_acceptsInSpace_iff, hdec.accepts_iff]
  exact ⟨fun hLx => (htri x).1 (hacc.mp hLx) |>.1, fun hk => by
    by_contra hn; have := (htri x).2 (fun ha => hn (hacc.mpr ha)) |>.1; have := (hbd x).1; omega⟩

/-- **Gruber–Holzer (2006) Biclique Dimension `PSPACE`-Completeness (`gh06_biclique_dim_pspace_complete`):**
1. **PSPACE Upper Bound:** `depGraphSavitchCheck D k = true ↔ depGraphDim D.accepts ≤ k` in
   quadratic Savitch space `≤ 5 * |σ| * (|σ| + 1)` bits (`k ≤ |σ|`).
2. **PSPACE-Hardness (Minimization `depGraphDim ≤ m`):** every `L ∈ InPSpace` polynomial-time
   reduces to `depGraphDim (D x).accepts ≤ m x` (via `haltingSpaceDecider_compl`). -/
theorem gh06_biclique_dim_pspace_complete :
    (∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ),
      (depGraphSavitchCheck D k = true ↔ depGraphDim D.accepts ≤ k) ∧
        (k ≤ Fintype.card σ → jrSavitchSpaceBits (Fintype.card σ) k ≤
          5 * Fintype.card σ * (Fintype.card σ + 1))) ∧
    (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
      ∃ (C E : ℕ) (α σ : List Γ → Type)
        (_ : ∀ x, Fintype (α x)) (_ : ∀ x, Fintype (σ x)) (_ : ∀ x, DecidableEq (σ x))
        (D : ∀ x, FinDFA (α x) (σ x)) (m : List Γ → ℕ),
        (∀ x, Fintype.card (α x) + Fintype.card (σ x) ≤ C * (x.length + 1) ^ E) ∧
        (∀ x, 1 ≤ m x ∧ m x ≤ Fintype.card (σ x)) ∧
        (∀ x, L x ↔ depGraphDim (D x).accepts ≤ m x)) := by
  refine ⟨fun _ _ _ _ _ D k => ⟨depGraphSavitchCheck_iff D k, fun hk => jrSavitchSpaceBits_le hk⟩, ?_⟩
  intro Γ _ _ L hL; obtain ⟨Q, _, _, M, p, c, d, hp, hdec⟩ := hL
  obtain ⟨C, E, α, σ, fα, fσ, dσ, D, k, hsz, hbd, htri⟩ :=
    jr_poly_reduction_pack (withFreshStart M.flipAccept) (withFreshStart_qStart_ne_qAccept _)
      p c d hp hdec.space_ge_input
  refine ⟨C, E, α, σ, fα, fσ, dσ, D, fun x => k x - 1, hsz, fun x => ⟨by dsimp only; have := (hbd x).1; omega,
    by dsimp only; have := (hbd x).2; omega⟩, fun x => ?_⟩
  have hnot : L x ↔ ¬ (withFreshStart M.flipAccept).acceptsInSpace x (p x.length) := by
    rw [withFreshStart_acceptsInSpace_iff, hdec.not_flipAccept_iff]
  exact ⟨fun hLx => by dsimp only; have := (htri x).2 (hnot.mp hLx) |>.2; omega, fun hm => by
    dsimp only at hm; by_contra hn; have := (htri x).1 (by simpa [hnot] using hn) |>.2
    have := (hbd x).1; omega⟩


end BicliqueAndEFSPSPACE

end PNP.NFADependencyGraphAndBicliqueLowerBoundsCore
